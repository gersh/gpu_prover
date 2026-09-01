import json
import tempfile
import unittest
from pathlib import Path

from tg_verifier.compcert_data_run_spec import (
    CompCertDataRunSpec, build_handoff, encode_u64_le, stage_handoff,
    verify_handoff,
)


class CompCertDataRunSpecTests(unittest.TestCase):
    def test_handoff_binds_both_components_and_order(self):
        planes = encode_u64_le([1, 2, 3])
        trace = encode_u64_le([4, 5, 6])
        manifest, payload = build_handoff(planes, trace)
        verify_handoff(manifest, payload)
        with self.assertRaises(ValueError):
            verify_handoff(manifest, trace + planes)
        changed = bytearray(payload)
        changed[0] ^= 1
        with self.assertRaises(ValueError):
            verify_handoff(manifest, bytes(changed))

    def test_unproved_launcher_is_not_receipt_ready(self):
        digest = "1" * 64
        spec = CompCertDataRunSpec("p", digest, digest, digest, "CompCert 3.17", 0,
                                  digest, 8)
        self.assertFalse(spec.receipt_ready())
        with self.assertRaises(ValueError):
            spec.statement_identity_fields()

    def test_proved_spec_uses_payload_as_signed_input(self):
        spec = CompCertDataRunSpec("p", "1" * 64, "2" * 64, "3" * 64,
                                  "CompCert 3.17 x86_64-linux", 0,
                                  "4" * 64, 16,
                                  launcher_proof_sha256="4" * 64)
        self.assertTrue(spec.receipt_ready())
        self.assertEqual(spec.statement_identity_fields()["input_hash"], "4" * 64)
        self.assertIn("launcher_c_sha256=" + "2" * 64,
                      spec.canonical_definition())

    def test_layout_and_component_alignment_fail_closed(self):
        manifest, payload = build_handoff(encode_u64_le([1]), encode_u64_le([2]))
        wrong = dict(manifest)
        wrong["layout"] = "trace || planes"
        with self.assertRaises(ValueError):
            verify_handoff(wrong, payload)
        unaligned = dict(manifest)
        unaligned["producer_planes_bytes"] = 7
        unaligned["trace_bytes"] = len(payload) - 7
        with self.assertRaises(ValueError):
            verify_handoff(unaligned, payload)

    def test_stage_round_trip(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "planes").write_bytes(encode_u64_le([7]))
            (root / "trace").write_bytes(encode_u64_le([8, 9]))
            stage_handoff(root / "planes", root / "trace",
                          root / "payload", root / "manifest")
            verify_handoff(json.loads((root / "manifest").read_text()),
                           (root / "payload").read_bytes())

    def test_encoding_rejects_non_words(self):
        with self.assertRaises(ValueError):
            encode_u64_le([-1])
        with self.assertRaises(ValueError):
            encode_u64_le([2**64])


if __name__ == "__main__":
    unittest.main()
