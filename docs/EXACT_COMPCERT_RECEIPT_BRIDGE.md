# Exact rolled C/Clight artifacts and Phala receipts

This is the reusable handoff from the exact rolled-C proof artifact to the
existing Phala receipt protocol. It is designed so the long computation runs
only in the compiled artifact. Neither Lean nor Rocq evaluates the long loop.

## The three inputs

Keep these as separate artifacts:

1. the restricted C file emitted by Lean and the compact Coq contract emitted
   from the same `Reflect.Program`;
2. the exact Clight proof produced by `clight-exact-rolled.py`, plus the
   CompCert-linked binary and its build stamp; and
3. the signed Phala receipt for running that binary.

For a scalar rolled program, emit the first two files from one Lean process.
The checked example in `leancompcert` is:

```sh
lake env lean --run bench/RolledFixedPointExactEmit.lean \
  /tmp/program.c /tmp/program-source.v
```

A project-specific emitter should make the same two calls:
`Verified.Reflect.emitRolled` for the C and
`Verified.ProgramClightEmit.emitRolledProgramContract` for the contract. The
contract retains the denotation as a premise; it does not compute it.

Run the semantic checker, not its syntax-only mode:

```sh
export COMPCERT_DIR=/path/to/CompCert-3.17
python3 "$LEANCOMPCERT/scripts/clight-exact-rolled.py" \
  /tmp/program.c /tmp/program-source.v /tmp/program-clight-proof
```

The default command proves complete equality between the normalized
`clightgen` function AST and the canonical function compiled from the
Lean-emitted source data, then applies the generic Clight semantic theorem.
It defaults to 120 seconds and 4 GiB per subprocess. The positive and
single-operator-mutation control is:

```sh
python3 "$LEANCOMPCERT/scripts/clight-exact-rolled.py" \
  --self-test /tmp/program-clight-self-test
```

`--syntax-only` intentionally omits the semantic corollary and is therefore
not the acceptance command for this pipeline.

## Build and attest exactly those bytes

Compile `/tmp/program.c` with the pinned CompCert toolchain and preserve the
normal x86 build stamp. Before spending money, check that the stamp carries
the same C and binary hashes:

```sh
sha256sum /tmp/program.c /path/to/x86-artifacts/program
jq '{c_sha256,binary_sha256,target,toolchain}' \
  /path/to/x86-artifacts/program.x86.stamp.json
```

Then use the existing generic deployment flow:

```sh
python3 attestation/phala/build_compose.py \
  --manifest /path/to/deployment/deployment.json
bash attestation/phala/dry_run.sh /path/to/deployment
bash attestation/phala/negative_test.sh /path/to/deployment
PHALA_CLOUD_API_KEY=... \
  bash attestation/phala/deploy.sh /path/to/deployment
python3 attestation/phala/verify_run.py \
  --deployment /path/to/deployment \
  --log /path/to/deployment/retained-evidence/phala-run.log
python3 tools/attest/emit_lean_receipt.py \
  /path/to/deployment/retained-evidence \
  compcert-run-v1:program
```

Do not commit private deployment paths, logs, generated proof directories,
build stamps, binaries, or quote evidence to this library.

## Lean-side composition

Import:

```lean
import SparkInterval.Execution.CompCertReceiptExecution
```

The proof-side route is:

```text
exactCompCertReceiptCheck = true
  -> CertifiedExactCompCertReceipt

exact C/Clight/compiler/machine proof
  -> ReceiptArtifactBinding

one closed physical admission
  -> ReceiptExecutionAdmission

sourceBehavior_of_receiptAdmission
  -> exists input output, program.successBehavior input output
```

`exactCompCertReceiptCheck` includes the existing pinned-key, signature,
compose, algorithm-id, and algorithm-hash checks. It additionally verifies
the two v1 field equations that the base checker did not expose:

```text
receipt.inputHash  = SHA256(spec.emittedCDigest)
receipt.outputHash = SHA256(receipt.result)
```

When a closed adapter populates it from reviewed artifacts,
`ReceiptArtifactBinding` joins the C digest reported for the exact checker's
accepted bytes and the exact machine-proof binary digest to the same signed
`CompCertRunSpec`. Its public constructor does not authenticate the external
contract file or checker transcript. Its
`executableSHA256` theorem uses the already-proved exact measurement and a
closed SHA-256 measurement scheme; it does not re-hash the binary during the
final composition.

The only field of `ReceiptExecutionAdmission` is
`MachineExecutionFromReceipt`: there exist actual input/output bytes, the
output hashes to the signed result, and the exact reviewed machine program
executed on those bytes. A consumer's single attestation axiom may construct
that proposition for a closed reviewed artifact. It must not quantify over a
caller-selected measurement function, machine semantics, program, or compiler
chain.

The input stays existential because v1 `inputHash` commits to the emitted-C
digest, not to command-line arguments or data files. Those are fixed by the
reviewed compose and remain part of the physical-admission claim.

## Precise remaining boundary

The exact rolled checker proves one CompCert Clight function, conditional on
the serialized program's denotation. It does not by itself prove:

- that a Rocq proof term is a Lean proof term; the generated first-order
  source contract remains a cross-kernel artifact boundary;
- the selected `main`, ABI wrapper, full linked ELF, loader, or ISA execution;
- assembler/linker correctness beyond whatever concrete theorem populates the
  `MachineCompiledProgram` chain;
- container/runtime correctness, Intel TDX conformance, quote verification, or
  that a physical event occurred; or
- that the receipt's stdout digest uniquely identifies arbitrary output
  bytes. The low-level admission existentially retains the actual bytes and
  assumes no SHA-256 injectivity theorem.

Therefore the new interface does not turn the present C-to-Clight theorem into
a whole-executable or whole-Phala proof. It makes the identities and the one
physical premise explicit, so each missing lower-level refinement can be
filled without changing the receipt or the application theorem.
