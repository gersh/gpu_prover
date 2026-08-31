/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.CompCertRunReceipt
import SparkInterval.Execution.DeterministicCompCertChain

/-!
# Exact CompCert receipt-to-execution composition

This module is the axiom-free junction between three independently reviewable
objects:

1. a checked Phala receipt and its `CompCertRunSpec`;
2. a static `MachineCompiledProgram`, whose proof chain runs from the exact
   measured executable through ELF/ISA, assembler/linker, CompCert Clight, and
   the deterministic Lean byte program; and
3. the one empirical proposition that the receipt's physical run is an
   execution in that closed machine model.

The ordinary theorem at the bottom composes these into the Lean program's
`successBehavior`.  This file defines no axiom.  A consumer may admit
`ReceiptExecutionAdmission` only for a closed, reviewed artifact and machine.
An axiom quantified over caller-selected `MeasurementScheme`,
`PureEntryModel`, or `MachineCompiledProgram` would be unsound.

## Why there is a stronger receipt check

`compcertRunReceiptCheck` authenticates every signed field and binds the
receipt's algorithm id/hash to the spec.  The v1 wire format also carries two
redundant commitments:

* `inputHash = SHA256(spec.emittedCDigest)`; and
* `outputHash = SHA256(result)`.

The base checker historically did not compare those redundant fields.  The
exact artifact route uses `exactCompCertReceiptCheck`, which adds both
equalities without changing the v1 format or invalidating correctly produced
receipts.  This prevents a consistently signed but unrelated `inputHash` or
`outputHash` from being treated as the exact contract's commitment.

## What this still does not prove

`ReceiptArtifactBinding.contractCDigest` is intended to be the C SHA-256
reported for the bytes accepted by the reviewed external exact C-to-Clight
checker.  Its public constructor cannot establish that external provenance.
Equality with the receipt spec connects the two identities; it does not import
or re-prove a Rocq theorem in Lean.  The actual semantic content must inhabit
`MachineCompiledProgram`'s compiler chain.  Likewise, a
C-to-canonical-Clight theorem alone does not provide the ELF/loader/ISA or
assembler/linker fields of that chain.
-/

set_option autoImplicit false

namespace SparkInterval.Execution

open SparkInterval.Certificate

/-- The base authenticated-receipt check plus the two exact v1 field
relationships used by the C/Clight artifact route. -/
def exactCompCertReceiptCheck
    (receipt : CompCertRunReceipt) (spec : CompCertRunSpec) : Bool :=
  compcertRunReceiptCheck receipt spec &&
    receipt.inputHash == SHA256.digestString spec.emittedCDigest &&
    receipt.outputHash == SHA256.digestString receipt.result

/-- Kernel-checkable receipt evidence with the exact source-identity and
result-commitment relationships made explicit. -/
structure CertifiedExactCompCertReceipt
    (receipt : CompCertRunReceipt) (spec : CompCertRunSpec) : Prop where
  authenticated : CertifiedCompCertReceipt receipt spec
  inputBindsSourceDigest :
    receipt.inputHash = SHA256.digestString spec.emittedCDigest
  outputBindsResult :
    receipt.outputHash = SHA256.digestString receipt.result

/-- Soundness of `exactCompCertReceiptCheck`.  This is Boolean decomposition
plus the existing axiom-free receipt checker soundness theorem. -/
theorem certifyExactCompCertReceipt
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    (checked : exactCompCertReceiptCheck receipt spec = true) :
    CertifiedExactCompCertReceipt receipt spec := by
  simp only [exactCompCertReceiptCheck, Bool.and_eq_true] at checked
  exact {
    authenticated := certifyCompCertReceipt checked.1.1
    inputBindsSourceDigest := by
      simpa only [beq_iff_eq] using checked.1.2
    outputBindsResult := by
      simpa only [beq_iff_eq] using checked.2
  }

/-- A source-identity mismatch is refused independently of the signature and
base receipt result. -/
theorem exactCompCertReceiptCheck_eq_false_of_input_mismatch
    (receipt : CompCertRunReceipt) (spec : CompCertRunSpec)
    (mismatch :
      receipt.inputHash ≠ SHA256.digestString spec.emittedCDigest) :
    exactCompCertReceiptCheck receipt spec = false := by
  unfold exactCompCertReceiptCheck
  have refused :
      (receipt.inputHash == SHA256.digestString spec.emittedCDigest) = false :=
    beq_eq_false_iff_ne.mpr mismatch
  rw [refused]
  simp

/-- A result-commitment mismatch is refused independently of the signature
and base receipt result. -/
theorem exactCompCertReceiptCheck_eq_false_of_output_mismatch
    (receipt : CompCertRunReceipt) (spec : CompCertRunSpec)
    (mismatch : receipt.outputHash ≠ SHA256.digestString receipt.result) :
    exactCompCertReceiptCheck receipt spec = false := by
  unfold exactCompCertReceiptCheck
  have refused :
      (receipt.outputHash == SHA256.digestString receipt.result) = false :=
    beq_eq_false_iff_ne.mpr mismatch
  rw [refused]
  simp

namespace Architecture.DeterministicCompCertChain

/-- Static identity junction for one exact compiler proof artifact.

`compiled` carries the semantic proof chain.  In a closed production adapter,
`contractCDigest` is the C SHA reported for the bytes accepted by the reviewed
exact C-to-Clight checker, and `contractDigestBound` checks it against the
receipt spec.  This generic structure does not authenticate the external
contract file or checker transcript.
`measurementIsSHA256` and `binaryDigestBound` bind the exact executable
retained by the machine proof to the SHA-256 named by the same spec without
re-hashing a large binary during composition. -/
structure ReceiptArtifactBinding
    (program : DeterministicFinalizerIR.Program)
    (spec : CompCertRunSpec) : Type 1 where
  compiled : MachineCompiledProgram program
  contractCDigest : Digest
  contractDigestBound : contractCDigest = spec.emittedCDigest
  measurementIsSHA256 :
    compiled.scheme.digestBytes = SHA256.digestByteArray
  binaryDigestBound : compiled.executable.digest = spec.binaryDigest

namespace ReceiptArtifactBinding

/-- The executable bytes inside the semantic proof have exactly the binary
SHA-256 committed by the signed spec.  This follows from the compiler chain's
existing exact-measurement proof; no production execution is replayed. -/
theorem executableSHA256
    {program : DeterministicFinalizerIR.Program}
    {spec : CompCertRunSpec}
    (artifact : ReceiptArtifactBinding program spec) :
    SHA256.digestByteArray artifact.compiled.executable.bytes =
      spec.binaryDigest := by
  have exactMeasurement :
      artifact.compiled.executable.Exact artifact.compiled.scheme :=
    artifact.compiled.machine.chain.elfAndISA.executableExact
  calc
    SHA256.digestByteArray artifact.compiled.executable.bytes =
        artifact.compiled.scheme.digestBytes
          artifact.compiled.executable.bytes := by
      rw [artifact.measurementIsSHA256]
    _ = artifact.compiled.executable.digest := exactMeasurement.2
    _ = spec.binaryDigest := artifact.binaryDigestBound

/-- The exact C/Clight contract and the accepted receipt name the same C
digest.  The theorem is identity plumbing only; the contract's semantic
theorem remains a field of the compiler proof chain. -/
theorem receiptInputBindsContract
    {program : DeterministicFinalizerIR.Program}
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    (artifact : ReceiptArtifactBinding program spec)
    (checked : CertifiedExactCompCertReceipt receipt spec) :
    receipt.inputHash = SHA256.digestString artifact.contractCDigest := by
  rw [artifact.contractDigestBound]
  exact checked.inputBindsSourceDigest

end ReceiptArtifactBinding

/-- Exact low-level proposition supplied by the physical-run boundary.

The input and output bytes remain existentially hidden, but the output's
SHA-256 is the signed `result` field.  The receipt protocol's `inputHash` is a
commitment to the emitted-C identity, **not** a hash of command-line arguments
or data files, so this definition deliberately does not pretend that the
runtime input is empty or directly receipt-bound.  Arguments and data are
instead fixed by the reviewed compose and therefore belong to the physical
admission boundary.  The execution itself is about the exact executable,
entry point, measurement scheme, and formal machine already fixed by
`compiled`.

This proposition does not say that the source program succeeded; that follows
only by applying the independent compiler/machine refinement theorem. -/
def MachineExecutionFromReceipt
    {program : DeterministicFinalizerIR.Program}
    (receipt : CompCertRunReceipt)
    (compiled : MachineCompiledProgram program) : Prop :=
  ∃ inputBytes outputBytes : ByteArray,
    SHA256.digestByteArray outputBytes = receipt.result ∧
      compiled.MachineExecutionAt inputBytes outputBytes

/-- The deliberately small authority-bearing interface a consumer may place
behind its one attestation axiom.

The indices keep the accepted receipt and static artifact visible at the
boundary.  The only field is the physical machine-execution proposition.  In
production, the axiom that constructs this structure must be closed over the
reviewed `artifact`; it must not allow a caller to choose one. -/
structure ReceiptExecutionAdmission
    {program : DeterministicFinalizerIR.Program}
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    (_checked : CertifiedExactCompCertReceipt receipt spec)
    (artifact : ReceiptArtifactBinding program spec) : Prop where
  machineExecuted :
    MachineExecutionFromReceipt receipt artifact.compiled

/-- A checked, receipt-bound physical execution of a statically proved exact
artifact yields the deterministic Lean source behavior.

This is ordinary theorem composition.  It neither verifies an attestation nor
evaluates the source program locally. -/
theorem sourceBehavior_of_receiptAdmission
    {program : DeterministicFinalizerIR.Program}
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    {checked : CertifiedExactCompCertReceipt receipt spec}
    {artifact : ReceiptArtifactBinding program spec}
    (admission : ReceiptExecutionAdmission checked artifact) :
    ∃ inputBytes outputBytes : ByteArray,
      SHA256.digestByteArray outputBytes = receipt.result ∧
        program.successBehavior inputBytes outputBytes := by
  rcases admission.machineExecuted with
    ⟨inputBytes, outputBytes, outputDigest, executed⟩
  exact ⟨inputBytes, outputBytes, outputDigest,
    artifact.compiled.sourceBehavior_of_machineExecutionAt executed⟩

end Architecture.DeterministicCompCertChain

end SparkInterval.Execution
