/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.CompCertReceiptExecution

/-!
# Proof-only test for exact CompCert receipt composition

This test elaborates the reusable interface symbolically.  It performs no
production receipt verification, C compilation, binary hashing, or machine
execution.
-/

set_option autoImplicit false

namespace SparkInterval.Tests.CompCertReceiptExecution

open SparkInterval.Execution
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.DeterministicCompCertChain
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR

example
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    (checked : exactCompCertReceiptCheck receipt spec = true) :
    CertifiedExactCompCertReceipt receipt spec :=
  certifyExactCompCertReceipt checked

example
    (receipt : CompCertRunReceipt) (spec : CompCertRunSpec)
    (mismatch :
      receipt.inputHash ≠
        SparkInterval.Certificate.SHA256.digestString spec.emittedCDigest) :
    exactCompCertReceiptCheck receipt spec = false :=
  exactCompCertReceiptCheck_eq_false_of_input_mismatch
    receipt spec mismatch

example
    {program : Program} {spec : CompCertRunSpec}
    (artifact : ReceiptArtifactBinding program spec) :
    SparkInterval.Certificate.SHA256.digestByteArray
        artifact.compiled.executable.bytes = spec.binaryDigest :=
  artifact.executableSHA256

example
    {program : Program}
    {receipt : CompCertRunReceipt} {spec : CompCertRunSpec}
    {checked : CertifiedExactCompCertReceipt receipt spec}
    {artifact : ReceiptArtifactBinding program spec}
    (admission : ReceiptExecutionAdmission checked artifact) :
    ∃ inputBytes outputBytes : ByteArray,
      SparkInterval.Certificate.SHA256.digestByteArray outputBytes =
          receipt.result ∧
        program.successBehavior inputBytes outputBytes :=
  sourceBehavior_of_receiptAdmission admission

#print axioms certifyExactCompCertReceipt
#print axioms ReceiptArtifactBinding.executableSHA256
#print axioms sourceBehavior_of_receiptAdmission

end SparkInterval.Tests.CompCertReceiptExecution
