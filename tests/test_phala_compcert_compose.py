import base64
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest


ROOT = pathlib.Path(__file__).resolve().parents[1]
BUILDER = ROOT / "attestation" / "phala" / "build_compose.py"


class PhalaCompCertComposeTest(unittest.TestCase):
    def test_manifest_paths_and_compose_dollar_escaping(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            deployment = pathlib.Path(temporary)
            artifacts = deployment / "shared-artifacts"
            artifacts.mkdir()

            binary = b"small deterministic x86 fixture"
            (artifacts / "fixture").write_bytes(binary)
            stamp = {
                "target": "x86_64-linux",
                "file": "ELF 64-bit LSB executable, x86-64",
                "binary_sha256": hashlib.sha256(binary).hexdigest(),
                "binary_bytes": len(binary),
                "c_sha256": "11" * 32,
                "mode": "test",
                "qemu_self_check": {
                    "ran": False,
                    "stdout_sha256": "22" * 32,
                },
            }
            (artifacts / "fixture.x86.stamp.json").write_text(
                json.dumps(stamp))

            data = b"runtime data"
            source = b"int main(void) { return 0; }\n"
            (deployment / "table.bin").write_bytes(data)
            (deployment / "fixture.c").write_bytes(source)
            manifest = {
                "name": "compose-unit-test",
                "base_image": "example.invalid/image@sha256:" + "33" * 32,
                "artifact_dir": "shared-artifacts",
                "artifacts": [{"name": "fixture", "args": "cost=$5"}],
                "data": [{"name": "table.bin", "path": "table.bin"}],
                "sources": [{"name": "fixture.c", "path": "fixture.c"}],
            }
            manifest_path = deployment / "deployment.json"
            manifest_path.write_text(json.dumps(manifest))
            compose_path = deployment / "docker-compose.yaml"

            subprocess.run(
                [sys.executable, "-B", str(BUILDER), "--manifest",
                 str(manifest_path), "--out", str(compose_path)],
                cwd=ROOT, check=True, capture_output=True, text=True)

            text = compose_path.read_text()
            document = json.loads(text[text.index("{"):])
            environment = next(iter(document["services"].values()))["environment"]
            self.assertEqual(environment["A0_ARGS"], "cost=$$5")
            self.assertEqual(base64.b64decode(environment["D0_B64"]), data)
            self.assertEqual(base64.b64decode(environment["S0_SRC_B64"]), source)
            self.assertEqual(environment["D0_SHA"], hashlib.sha256(data).hexdigest())
            self.assertEqual(environment["S0_SRC_SHA"], hashlib.sha256(source).hexdigest())


if __name__ == "__main__":
    unittest.main()
