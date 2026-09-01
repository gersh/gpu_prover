# LeanCompCert under Phala TDX

The existing v1 campaign is for standalone, argument-free artifacts. Its
`input_hash` identifies the emitted C because the executable consumes no
runtime payload. Do not use v1 for pointer-taking or file-reading programs.

Data-bearing runs use `CompCertDataRunSpec` v2. V2 binds, separately, the
emitted verified-function C, launcher C, final executable, CompCert toolchain,
canonical `u64-le-v1` payload, and launcher proof artifact.  The R2 carry
handoff is `sparkinterval.compcert-r2-carry-handoff.v2`; its payload is the
exact ordered byte string used by the proved Lean `rawInput`:

```
zero-workspace || producer-physical-planes || serialized-carry-triples || scheduler-witness-triples
```

Its digest is the signed statement's `input_hash`.  Every component must be
whole little-endian 64-bit words.  The manifest binds each component's byte
and word lengths and digest, the segment length, and the exact total replay
array length.  Verification rejects a nonzero workspace and enforces the R2
geometry: `3*L` physical words, `3*(L+1)` trace words, and `3*L` scheduler
witness words.  The staging command synthesizes the zero workspace from the
required word count rather than accepting it from an unchecked file.

Stage and independently verify a payload with:

```bash
python3 tools/tg_compcert_data_payload.py stage \
  --workspace-words WORKSPACE_WORDS \
  --planes planes.u64le --trace trace.u64le \
  --scheduler scheduler.u64le \
  --payload payload.u64le --manifest handoff.json
python3 tools/tg_compcert_data_payload.py verify \
  --payload payload.u64le --manifest handoff.json
```

Inside the measured guest, `verify_data_payload.sh` repeats the manifest and
digest checks. It also requires `TG_COMPCERT_LAUNCHER_PROOF_SHA256`.

The corrected payload schema does not prove launcher semantics.  V2 remains
fail-closed: no launcher has yet been connected to an
existing verified CompCert route. `statement_identity_fields()` refuses to
produce receipt identity fields when the launcher proof digest is absent or
malformed, and v2 is not wired into the v1 campaign runner. Adding a launcher
requires a proof artifact for its exact byte-decoding, length check, call, and
return-value behavior; a reviewed C wrapper alone is insufficient.
