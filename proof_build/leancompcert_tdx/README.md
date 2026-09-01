# LeanCompCert under Phala TDX

The existing v1 campaign is for standalone, argument-free artifacts. Its
`input_hash` identifies the emitted C because the executable consumes no
runtime payload. Do not use v1 for pointer-taking or file-reading programs.

Data-bearing runs use `CompCertDataRunSpec` v2. V2 binds, separately, the
emitted verified-function C, launcher C, final executable, CompCert toolchain,
canonical `u64-le-v1` payload, and launcher proof artifact. The payload is the
ordered byte string

```
producer-planes || serialized-carry-triples
```

and its digest is the signed statement's `input_hash`. Both components must
be whole little-endian 64-bit words. The handoff manifest binds their lengths
and individual digests as well as the aggregate digest.

Stage and independently verify a payload with:

```bash
python3 tools/tg_compcert_data_payload.py stage \
  --planes planes.u64le --trace trace.u64le \
  --payload payload.u64le --manifest handoff.json
python3 tools/tg_compcert_data_payload.py verify \
  --payload payload.u64le --manifest handoff.json
```

Inside the measured guest, `verify_data_payload.sh` repeats the manifest and
digest checks. It also requires `TG_COMPCERT_LAUNCHER_PROOF_SHA256`.

V2 is currently fail-closed: no launcher has yet been connected to an
existing verified CompCert route. `statement_identity_fields()` refuses to
produce receipt identity fields when the launcher proof digest is absent or
malformed, and v2 is not wired into the v1 campaign runner. Adding a launcher
requires a proof artifact for its exact byte-decoding, length check, call, and
return-value behavior; a reviewed C wrapper alone is insufficient.
