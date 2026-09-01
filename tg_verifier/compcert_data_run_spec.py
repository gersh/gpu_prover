"""Fail-closed specification for data-bearing CompCert enclave runs.

V1 remains for argument-free artifacts.  V2 binds the exact canonical input
blob and records the proof status of the launcher that maps those bytes to the
verified pointer-taking Clight function.
"""

from __future__ import annotations

import hashlib
import json
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

ENCODING = "u64-le-v1"
KIND = "sparkinterval.compcert-data-run-spec.v2"
HANDOFF_KIND = "sparkinterval.compcert-u64-handoff.v1"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def encode_u64_le(words: Iterable[int]) -> bytes:
    output = bytearray()
    for index, word in enumerate(words):
        if not isinstance(word, int) or not 0 <= word < 2**64:
            raise ValueError(f"word {index} is outside uint64")
        output.extend(struct.pack("<Q", word))
    return bytes(output)


@dataclass(frozen=True)
class CompCertDataRunSpec:
    program_name: str
    emitted_c_digest: str
    launcher_c_digest: str
    binary_digest: str
    toolchain: str
    accepted_value: int
    payload_sha256: str
    payload_bytes: int
    payload_encoding: str = ENCODING
    launcher_proof_sha256: str | None = None

    def canonical_definition(self) -> str:
        proof = self.launcher_proof_sha256 or "UNPROVED"
        return "\n".join((
            KIND,
            f"program={self.program_name}",
            f"emitted_c_sha256={self.emitted_c_digest}",
            f"launcher_c_sha256={self.launcher_c_digest}",
            f"binary_sha256={self.binary_digest}",
            f"toolchain={self.toolchain}",
            f"accepted_value={self.accepted_value}",
            f"payload_sha256={self.payload_sha256}",
            f"payload_bytes={self.payload_bytes}",
            f"payload_encoding={self.payload_encoding}",
            f"launcher_proof_sha256={proof}",
            "semantics=verify-the-bound-payload-then-run-the-proved-launcher",
        ))

    def receipt_ready(self) -> bool:
        digests = (self.emitted_c_digest, self.launcher_c_digest, self.binary_digest,
                   self.payload_sha256, self.launcher_proof_sha256)
        return (self.program_name != "" and self.toolchain != ""
                and self.payload_encoding == ENCODING
                and self.payload_bytes >= 0 and self.payload_bytes % 8 == 0
                and all(isinstance(x, str) and len(x) == 64
                        and all(c in "0123456789abcdef" for c in x)
                        for x in digests))

    def statement_identity_fields(self) -> dict[str, str]:
        if not self.receipt_ready():
            raise ValueError("data-bearing run is not receipt-ready: launcher proof missing or malformed")
        result = str(self.accepted_value)
        return {
            "algorithm_id": "compcert-data-run-v2:" + self.program_name,
            "algorithm_hash": sha256_bytes(self.canonical_definition().encode()),
            "input_hash": self.payload_sha256,
            "result": result,
            "output_hash": sha256_bytes(result.encode()),
        }


def build_handoff(producer_planes: bytes, trace: bytes) -> tuple[dict, bytes]:
    payload = producer_planes + trace
    manifest = {
        "kind": HANDOFF_KIND,
        "encoding": ENCODING,
        "layout": "producer-planes || serialized-carry-triples",
        "producer_planes_bytes": len(producer_planes),
        "producer_planes_sha256": sha256_bytes(producer_planes),
        "trace_bytes": len(trace),
        "trace_sha256": sha256_bytes(trace),
        "payload_bytes": len(payload),
        "payload_sha256": sha256_bytes(payload),
    }
    return manifest, payload


def verify_handoff(manifest: dict, payload: bytes) -> None:
    if manifest.get("kind") != HANDOFF_KIND or manifest.get("encoding") != ENCODING:
        raise ValueError("unsupported handoff kind or encoding")
    if manifest.get("layout") != "producer-planes || serialized-carry-triples":
        raise ValueError("unsupported handoff layout")
    plane_len = manifest.get("producer_planes_bytes")
    trace_len = manifest.get("trace_bytes")
    if not isinstance(plane_len, int) or not isinstance(trace_len, int):
        raise ValueError("handoff lengths must be integers")
    if plane_len < 0 or trace_len < 0 or plane_len + trace_len != len(payload):
        raise ValueError("handoff lengths do not cover payload")
    if plane_len % 8 or trace_len % 8:
        raise ValueError("handoff components are not uint64 aligned")
    if len(payload) % 8:
        raise ValueError("u64-le payload length is not word aligned")
    planes, trace = payload[:plane_len], payload[plane_len:]
    expected = {
        "producer_planes_sha256": sha256_bytes(planes),
        "trace_sha256": sha256_bytes(trace),
        "payload_bytes": len(payload),
        "payload_sha256": sha256_bytes(payload),
    }
    for key, value in expected.items():
        if manifest.get(key) != value:
            raise ValueError(f"handoff {key} mismatch")


def stage_handoff(planes_path: Path, trace_path: Path,
                  payload_path: Path, manifest_path: Path) -> None:
    manifest, payload = build_handoff(planes_path.read_bytes(), trace_path.read_bytes())
    verify_handoff(manifest, payload)
    payload_path.write_bytes(payload)
    manifest_path.write_text(json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n")
