#!/usr/bin/env python3
"""Stage or verify a canonical data-bearing CompCert payload."""

import argparse
import json
from pathlib import Path

from tg_verifier.compcert_data_run_spec import stage_handoff, verify_handoff


def main() -> int:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    stage = sub.add_parser("stage")
    stage.add_argument("--planes", type=Path, required=True)
    stage.add_argument("--trace", type=Path, required=True)
    stage.add_argument("--payload", type=Path, required=True)
    stage.add_argument("--manifest", type=Path, required=True)
    verify = sub.add_parser("verify")
    verify.add_argument("--payload", type=Path, required=True)
    verify.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "stage":
        stage_handoff(args.planes, args.trace, args.payload, args.manifest)
    else:
        manifest = json.loads(args.manifest.read_text())
        verify_handoff(manifest, args.payload.read_bytes())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
