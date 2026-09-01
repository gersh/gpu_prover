import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from tg_verifier.compcert_data_run_spec import (
    CompCertDataRunSpec, build_handoff, encode_u64_le, stage_handoff,
    verify_handoff,
)


class CompCertDataRunSpecTests(unittest.TestCase):
    def test_handoff_binds_all_components_and_order(self):
        planes = encode_u64_le([1, 2, 3])
        trace = encode_u64_le([4, 5, 6, 7, 8, 9])
        scheduler = encode_u64_le([10, 11, 12])
        manifest, payload = build_handoff(
            planes, trace, scheduler, workspace_words=2)
        verify_handoff(manifest, payload)
        with self.assertRaises(ValueError):
            verify_handoff(manifest, payload[8:] + payload[:8])
        changed = bytearray(payload)
        changed[16] ^= 1
        with self.assertRaises(ValueError):
            verify_handoff(manifest, bytes(changed))

    def test_handoff_rejects_nonzero_workspace(self):
        manifest, payload = build_handoff(
            encode_u64_le([1, 2, 3]), encode_u64_le(range(6)),
            encode_u64_le([7, 8, 9]), workspace_words=1)
        changed = bytearray(payload)
        changed[0] = 1
        # Even recomputing the aggregate/component digests cannot turn a
        # nonzero classifier workspace into the proved Lean rawInput.
        manifest["workspace_sha256"] = hashlib.sha256(changed[:8]).hexdigest()
        manifest["payload_sha256"] = hashlib.sha256(changed).hexdigest()
        with self.assertRaisesRegex(ValueError, "workspace is not zero"):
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
        manifest, payload = build_handoff(
            encode_u64_le([1, 2, 3]), encode_u64_le(range(6)),
            encode_u64_le([7, 8, 9]), workspace_words=1)
        wrong = dict(manifest)
        wrong["layout"] = "trace || planes"
        with self.assertRaises(ValueError):
            verify_handoff(wrong, payload)
        unaligned = dict(manifest)
        unaligned["producer_planes_bytes"] = 23
        unaligned["trace_bytes"] += 1
        with self.assertRaises(ValueError):
            verify_handoff(unaligned, payload)

    def test_layout_geometry_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "workspace_words must be positive"):
            build_handoff(encode_u64_le([1, 2, 3]), encode_u64_le(range(6)),
                          encode_u64_le([7, 8, 9]), workspace_words=0)
        with self.assertRaisesRegex(ValueError, "segment length must be positive"):
            build_handoff(b"", encode_u64_le([1, 2, 3]), b"",
                          workspace_words=1)
        with self.assertRaisesRegex(ValueError, "three words per row"):
            build_handoff(encode_u64_le([1, 2]), encode_u64_le(range(6)),
                          encode_u64_le([7, 8, 9]), workspace_words=1)
        with self.assertRaisesRegex(ValueError, "row boundary"):
            build_handoff(encode_u64_le([1, 2, 3]), encode_u64_le([4, 5, 6]),
                          encode_u64_le([7, 8, 9]), workspace_words=1)
        with self.assertRaisesRegex(ValueError, "three words per row"):
            build_handoff(encode_u64_le([1, 2, 3]), encode_u64_le(range(6)),
                          encode_u64_le([7]), workspace_words=1)

    def test_stage_round_trip(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "planes").write_bytes(encode_u64_le([7, 8, 9]))
            (root / "trace").write_bytes(encode_u64_le(range(6)))
            (root / "scheduler").write_bytes(encode_u64_le([10, 11, 12]))
            stage_handoff(root / "planes", root / "trace", root / "scheduler", 2,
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
