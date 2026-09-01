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
HANDOFF_KIND = "sparkinterval.compcert-r2-carry-handoff.v2"
HANDOFF_LAYOUT = (
    "zero-workspace || producer-physical-planes || "
    "serialized-carry-triples || scheduler-witness-triples"
)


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


def _aligned_words(component: bytes, label: str) -> int:
    if len(component) % 8:
        raise ValueError(f"{label} is not uint64 aligned")
    return len(component) // 8


def build_handoff(producer_planes: bytes, trace: bytes, scheduler: bytes,
                  *, workspace_words: int) -> tuple[dict, bytes]:
    """Build the exact R2 carry-replay ``rawInput`` wire image.

    The zero workspace is synthesized rather than accepted from an unchecked
    file.  The remaining component sizes enforce the Lean geometry for a
    segment of length ``L``: three physical words per row, three checkpoint
    words for each of ``L + 1`` checkpoints, and three scheduler words per row.
    """
    if not isinstance(workspace_words, int) or isinstance(workspace_words, bool):
        raise ValueError("workspace_words must be an integer")
    if workspace_words <= 0:
        raise ValueError("R2 carry workspace_words must be positive")
    plane_words = _aligned_words(producer_planes, "producer planes")
    trace_words = _aligned_words(trace, "trace")
    scheduler_words = _aligned_words(scheduler, "scheduler witnesses")
    if plane_words % 3:
        raise ValueError("producer planes are not three words per row")
    segment_words = plane_words // 3
    if segment_words == 0:
        raise ValueError("R2 carry segment length must be positive")
    if trace_words != 3 * (segment_words + 1):
        raise ValueError("trace is not three words for each row boundary")
    if scheduler_words != 3 * segment_words:
        raise ValueError("scheduler witnesses are not three words per row")
    workspace = bytes(8 * workspace_words)
    payload = workspace + producer_planes + trace + scheduler
    payload_words = len(payload) // 8
    manifest = {
        "kind": HANDOFF_KIND,
        "encoding": ENCODING,
        "layout": HANDOFF_LAYOUT,
        "workspace_words": workspace_words,
        "workspace_bytes": len(workspace),
        "workspace_sha256": sha256_bytes(workspace),
        "producer_planes_bytes": len(producer_planes),
        "producer_planes_words": plane_words,
        "producer_planes_sha256": sha256_bytes(producer_planes),
        "trace_bytes": len(trace),
        "trace_words": trace_words,
        "trace_sha256": sha256_bytes(trace),
        "scheduler_bytes": len(scheduler),
        "scheduler_words": scheduler_words,
        "scheduler_sha256": sha256_bytes(scheduler),
        "segment_words": segment_words,
        "payload_bytes": len(payload),
        "payload_words": payload_words,
        "replay_array_len_words": payload_words,
        "payload_sha256": sha256_bytes(payload),
    }
    return manifest, payload


def verify_handoff(manifest: dict, payload: bytes) -> None:
    if manifest.get("kind") != HANDOFF_KIND or manifest.get("encoding") != ENCODING:
        raise ValueError("unsupported handoff kind or encoding")
    if manifest.get("layout") != HANDOFF_LAYOUT:
        raise ValueError("unsupported handoff layout")
    length_keys = (
        "workspace_bytes", "producer_planes_bytes", "trace_bytes",
        "scheduler_bytes",
    )
    lengths = tuple(manifest.get(key) for key in length_keys)
    if any(not isinstance(value, int) or isinstance(value, bool)
           for value in lengths):
        raise ValueError("handoff lengths must be integers")
    workspace_len, plane_len, trace_len, scheduler_len = lengths
    if (any(value < 0 for value in lengths)
            or sum(lengths) != len(payload)):
        raise ValueError("handoff lengths do not cover payload")
    if any(value % 8 for value in lengths) or len(payload) % 8:
        raise ValueError("u64-le payload length is not word aligned")
    workspace_end = workspace_len
    planes_end = workspace_end + plane_len
    trace_end = planes_end + trace_len
    workspace = payload[:workspace_end]
    planes = payload[workspace_end:planes_end]
    trace = payload[planes_end:trace_end]
    scheduler = payload[trace_end:]
    if any(workspace):
        raise ValueError("R2 carry workspace is not zero initialized")
    words = {
        "workspace_words": workspace_len // 8,
        "producer_planes_words": plane_len // 8,
        "trace_words": trace_len // 8,
        "scheduler_words": scheduler_len // 8,
        "payload_words": len(payload) // 8,
        "replay_array_len_words": len(payload) // 8,
    }
    if words["producer_planes_words"] % 3:
        raise ValueError("producer planes are not three words per row")
    segment_words = words["producer_planes_words"] // 3
    if words["workspace_words"] == 0 or segment_words == 0:
        raise ValueError("R2 carry workspace and segment must be nonempty")
    if (words["trace_words"] != 3 * (segment_words + 1)
            or words["scheduler_words"] != 3 * segment_words):
        raise ValueError("R2 carry component geometry is inconsistent")
    expected = {
        "workspace_sha256": sha256_bytes(workspace),
        "producer_planes_sha256": sha256_bytes(planes),
        "trace_sha256": sha256_bytes(trace),
        "scheduler_sha256": sha256_bytes(scheduler),
        "segment_words": segment_words,
        "payload_bytes": len(payload),
        "payload_sha256": sha256_bytes(payload),
        **words,
    }
    for key, value in expected.items():
        if manifest.get(key) != value:
            raise ValueError(f"handoff {key} mismatch")


def stage_handoff(planes_path: Path, trace_path: Path, scheduler_path: Path,
                  workspace_words: int,
                  payload_path: Path, manifest_path: Path) -> None:
    manifest, payload = build_handoff(
        planes_path.read_bytes(), trace_path.read_bytes(),
        scheduler_path.read_bytes(), workspace_words=workspace_words)
    verify_handoff(manifest, payload)
    payload_path.write_bytes(payload)
    manifest_path.write_text(json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n")
