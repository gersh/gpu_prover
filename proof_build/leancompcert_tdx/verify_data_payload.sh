#!/bin/bash
# Verify the exact v2 payload inside the measured guest before invocation.
set -euo pipefail

payload=${TG_COMPCERT_PAYLOAD:?TG_COMPCERT_PAYLOAD is required}
manifest=${TG_COMPCERT_HANDOFF_MANIFEST:?TG_COMPCERT_HANDOFF_MANIFEST is required}
expected=${TG_COMPCERT_PAYLOAD_SHA256:?TG_COMPCERT_PAYLOAD_SHA256 is required}
proof=${TG_COMPCERT_LAUNCHER_PROOF_SHA256:?launcher proof digest is required}

[[ "$expected" =~ ^[0-9a-f]{64}$ ]] || exit 2
[[ "$proof" =~ ^[0-9a-f]{64}$ ]] || exit 2
[[ -f "$payload" && ! -L "$payload" && -f "$manifest" && ! -L "$manifest" ]] || exit 2
actual=$(sha256sum -- "$payload" | cut -d ' ' -f 1)
[ "$actual" = "$expected" ] || {
  echo "payload digest differs from the registered v2 input" >&2
  exit 1
}
python3 /opt/sparkinterval/tools/tg_compcert_data_payload.py verify \
  --payload "$payload" --manifest "$manifest"
