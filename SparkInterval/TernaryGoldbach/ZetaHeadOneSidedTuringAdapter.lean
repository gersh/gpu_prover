/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadTuringMultiplicityDenotation
import SparkInterval.Zeta.PT21OneSidedTuringDenotation

/-!
# One-sided Turing adapter for the Platt head

The operational Platt-head producer needs only an upper bound on the positive
multiplicity count at height 20,000.  This module derives precisely that
interface from the repository's checked paired one-sided Turing certificate.

The adapter deliberately does not ask for an exact zero count.  The upper
rounded Turing inequality supplies `N(20000) ≤ countValue`; the checked strict
Hardy-Z brackets in the operational producer supply the reverse inequality.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadOneSidedTuringAdapter

open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open PT21BlockSemanticDenotation
open PT21OneSidedTuringDenotation
open ZetaHeadTuringMultiplicityDenotation

/-- A checked paired Turing computation whose right counting ordinate is the
Platt-head height and whose emitted upper count is `countValue`. -/
structure CheckedUpperEvidence (countValue : Nat) : Type where
  certificate : PairedTuringClosureCertificate
  checked : certificate.check = true
  lowerValues : certificate.lowerWindow.input.Realization
  upperValues : certificate.upperWindow.input.Realization
  analytic : certificate.AnalyticTuringBounds lowerValues upperValues
    (positiveMultiplicityCount certificate.lowerWindow.input.b)
    (positiveMultiplicityCount certificate.upperWindow.input.a)
  upperHeight :
    ((certificate.upperWindow.input.a : ℚ) : ℝ) =
      ZetaHeadSourceSemantics.sourceHeight
  emittedCount : certificate.upperCount = countValue

namespace CheckedUpperEvidence

/-- The checked upper rounded inequality is exactly the one-sided bridge
consumed by the operational source program. -/
theorem toPositiveCountUpperSourceBridge
    {countValue : Nat} (evidence : CheckedUpperEvidence countValue) :
    PositiveCountUpperSourceBridge countValue := by
  have hrounded := evidence.certificate.rounded_endpoint_counts
    evidence.checked evidence.lowerValues evidence.upperValues
  have hupperInt :
      (positiveMultiplicityCount
        evidence.certificate.upperWindow.input.a : ℤ) ≤
        (evidence.certificate.upperCount : ℤ) := by
    rw [← hrounded.2]
    exact evidence.analytic.upper
  have hupperNat :
      positiveMultiplicityCount
          evidence.certificate.upperWindow.input.a ≤
        evidence.certificate.upperCount := by
    exact_mod_cast hupperInt
  constructor
  rw [← evidence.emittedCount, ← evidence.upperHeight]
  exact hupperNat

end CheckedUpperEvidence

/-- Inputs in the exact theorem-level form already proved by
`PT21OneSidedTuringDenotation.analyticTuringBounds`. -/
structure AnalyticInputs
    (certificate : PairedTuringClosureCertificate)
    (lowerValues : certificate.lowerWindow.input.Realization)
    (upperValues : certificate.upperWindow.input.Realization) : Prop where
  lowerAverage : WindowAverageBounds certificate.lowerWindow.input lowerValues
  upperAverage : WindowAverageBounds certificate.upperWindow.input upperValues
  flanks : FlankIntegralEvidence certificate.lowerWindow.input
    certificate.upperWindow.input

/-- Build the checked upper evidence from the exact one-sided average and
flank theorems.  All rational rounding remains in the executable certificate
checker. -/
def checkedUpperEvidenceOfAnalyticInputs
    {countValue : Nat}
    (certificate : PairedTuringClosureCertificate)
    (checked : certificate.check = true)
    (lowerValues : certificate.lowerWindow.input.Realization)
    (upperValues : certificate.upperWindow.input.Realization)
    (inputs : AnalyticInputs certificate lowerValues upperValues)
    (upperHeight :
      ((certificate.upperWindow.input.a : ℚ) : ℝ) =
        ZetaHeadSourceSemantics.sourceHeight)
    (emittedCount : certificate.upperCount = countValue) :
    CheckedUpperEvidence countValue where
  certificate := certificate
  checked := checked
  lowerValues := lowerValues
  upperValues := upperValues
  analytic := analyticTuringBounds certificate checked lowerValues upperValues
    inputs.lowerAverage inputs.upperAverage inputs.flanks
  upperHeight := upperHeight
  emittedCount := emittedCount

/-- Direct final form convenient for a source denotation package. -/
theorem positiveCountUpperSourceBridgeOfAnalyticInputs
    {countValue : Nat}
    (certificate : PairedTuringClosureCertificate)
    (checked : certificate.check = true)
    (lowerValues : certificate.lowerWindow.input.Realization)
    (upperValues : certificate.upperWindow.input.Realization)
    (inputs : AnalyticInputs certificate lowerValues upperValues)
    (upperHeight :
      ((certificate.upperWindow.input.a : ℚ) : ℝ) =
        ZetaHeadSourceSemantics.sourceHeight)
    (emittedCount : certificate.upperCount = countValue) :
    PositiveCountUpperSourceBridge countValue :=
  (checkedUpperEvidenceOfAnalyticInputs certificate checked lowerValues
    upperValues inputs upperHeight emittedCount).toPositiveCountUpperSourceBridge

end SparkInterval.TernaryGoldbach.ZetaHeadOneSidedTuringAdapter

end
