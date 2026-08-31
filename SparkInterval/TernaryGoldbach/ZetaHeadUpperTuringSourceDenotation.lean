/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadOneSidedTuringAdapter
import SparkInterval.Zeta.PT21FlankStaircaseDenotation
import SparkInterval.Zeta.PT21SourceScalarDenotation

/-!
# Direct source denotation for the Platt-head upper Turing computation

To prove that the 22,491 strict brackets exhaust all positive zeta zeros
through height 20,000, only the upper half of Turing's method is needed.  A
paired PT21 block certificate unnecessarily asks for a lower window and a
main block.  This module gives atom02 its exact smaller source contract:

* one checked `UpperTuringCertificate` on `[20000,20021]`;
* one finite family of strict Hardy-Z brackets in that right flank, whose
  rational upper endpoints reproduce the source staircase weight;
* successful exact-rational replay of the four Turing scalar intervals; and
* the reusable phase, counting, and averaged-S analytic bridges.

The resulting theorem is
`positiveMultiplicityCount 20000 <= emittedCount`.  No count equality or
count inequality is accepted from the program, no zero is assumed simple,
and the proof does not execute a production flank.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadUpperTuringSourceDenotation

open MeasureTheory
open SparkInterval.Certificate
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open PT21BlockSemanticDenotation
open PT21FlankStaircaseDenotation
open PT21OneSidedTuringDenotation
open PT21SourceScalarDenotation
open ZetaHeadTuringMultiplicityDenotation
open scoped BigOperators

/-- Finite right-flank data consumed by `turing_max`.  The exact rational
sum binds the integer grid weight in the Turing input to the conservative
upper endpoint of each certified root cell. -/
structure UpperFlankCertificate (input : TuringWindowInput) where
  slots : Nat
  family : TouchingRationalBracketFamily slots

namespace UpperFlankCertificate

def IsValid {input : TuringWindowInput}
    (certificate : UpperFlankCertificate input) : Prop :=
  certificate.family.check = true ∧
    0 ≤ input.a ∧ input.a < input.b ∧
    (∀ index,
      input.a ≤ (certificate.family.entries index).lower ∧
        (certificate.family.entries index).upper ≤ input.b) ∧
    (((input.rightWeight : ℤ) : ℚ) * input.delta) =
      ∑ index : Fin certificate.slots,
        (input.b - (certificate.family.entries index).upper)

instance {input : TuringWindowInput}
    (certificate : UpperFlankCertificate input) :
    Decidable certificate.IsValid := by
  unfold IsValid
  infer_instance

/-- Executable finite checker for the bracket geometry and exact staircase
weight. -/
def check {input : TuringWindowInput}
    (certificate : UpperFlankCertificate input) : Bool :=
  decide certificate.IsValid

@[simp] theorem check_eq_true
    {input : TuringWindowInput}
    {certificate : UpperFlankCertificate input} :
    certificate.check = true ↔ certificate.IsValid := by
  simp [check]

/-- Mathematical meaning owed by the endpoint evaluator.  This is not part
of byte acceptance and contains no Turing count proposition. -/
structure EndpointDenotation {input : TuringWindowInput}
    (certificate : UpperFlankCertificate input) : Prop where
  encloses : ∀ index,
    (certificate.family.entries index).EnclosesEndpoints hardyZ

/-- Checked strict right-flank brackets prove exactly the staircase integral
inequality used by the source's upper quotient. -/
theorem upperIntegralEvidence
    {input : TuringWindowInput}
    {certificate : UpperFlankCertificate input}
    (hcheck : certificate.check = true)
    (endpoints : certificate.EndpointDenotation) :
    ((input.b - input.a : ℚ) : ℝ) *
          positiveCountReal (input.a : ℝ) +
        ((((input.rightWeight : ℤ) : ℚ) * input.delta : ℚ) : ℝ) ≤
      ∫ t in (input.a : ℝ)..(input.b : ℝ), positiveCountReal t := by
  classical
  have hvalid := check_eq_true.mp hcheck
  obtain ⟨zeroCertificate, hcertificateEndpoints⟩ :=
    certificate.family.exists_touchingZeroCertificate
      hvalid.1 endpoints.encloses
  let selection := Classical.choice
    (zeroCertificate.exists_rootSelection fun _ ↦
      continuous_hardyZ.continuousOn)
  have hab : (input.a : ℝ) < (input.b : ℝ) := by
    exact_mod_cast hvalid.2.2.1
  have ha0 : (0 : ℝ) ≤ (input.a : ℝ) := by
    exact_mod_cast hvalid.2.1
  have hthreshold (index : Fin certificate.slots) :
      (input.a : ℝ) ≤
          ((certificate.family.entries index).lower : ℝ) ∧
        ((certificate.family.entries index).lower : ℝ) ≤
          selection.point index ∧
        selection.point index ≤
          ((certificate.family.entries index).upper : ℝ) ∧
        ((certificate.family.entries index).upper : ℝ) ≤
          (input.b : ℝ) := by
    have hrange := hvalid.2.2.2.1 index
    have hcarrier := selection.mem_carrier index
    change (zeroCertificate.brackets index).lower ≤
        selection.point index ∧
      selection.point index ≤ (zeroCertificate.brackets index).upper
      at hcarrier
    exact ⟨by exact_mod_cast hrange.1,
      by rw [← (hcertificateEndpoints index).1]; exact hcarrier.1,
      by rw [← (hcertificateEndpoints index).2]; exact hcarrier.2,
      by exact_mod_cast hrange.2⟩
  have hrootRange (index : Fin certificate.slots) :
      (input.a : ℝ) < selection.point index ∧
        selection.point index ≤ (input.b : ℝ) := by
    have hstrict := selection.mem_interior index
    exact ⟨(hthreshold index).1.trans_lt (by
        rw [← (hcertificateEndpoints index).1]
        exact hstrict.1),
      (hthreshold index).2.2.1.trans (hthreshold index).2.2.2⟩
  have hraw :=
    flankIntegralInequalities_of_roots ha0 hab
      selection.point
      (fun index ↦ ((certificate.family.entries index).lower : ℝ))
      (fun index ↦ ((certificate.family.entries index).upper : ℝ))
      selection.injective selection.is_zero hrootRange hthreshold
  have hsum :
      ∑ index : Fin certificate.slots,
          ((input.b : ℝ) -
            ((certificate.family.entries index).upper : ℝ)) =
        ((((input.rightWeight : ℤ) : ℚ) * input.delta : ℚ) : ℝ) := by
    have hweight := hvalid.2.2.2.2
    rw [hweight]
    push_cast
    rfl
  simpa [hsum] using hraw.2

end UpperFlankCertificate

/-- Upper-window average bound plus the checked flank staircase implies the
actual Mathlib multiplicity-count upper bound. -/
theorem positiveMultiplicityCount_le_upperCertificateCount
    (certificate : UpperTuringCertificate)
    (hcheck : certificate.check = true)
    (values : certificate.input.Realization)
    (average : WindowAverageBounds certificate.input values)
    (flank :
      ((certificate.input.b - certificate.input.a : ℚ) : ℝ) *
            positiveCountReal (certificate.input.a : ℝ) +
          ((((certificate.input.rightWeight : ℤ) : ℚ) *
              certificate.input.delta : ℚ) : ℝ) ≤
        ∫ t in (certificate.input.a : ℝ)..
          (certificate.input.b : ℝ), positiveCountReal t) :
    positiveMultiplicityCount certificate.input.a ≤ certificate.count := by
  have hvalid := UpperTuringCertificate.check_eq_true.mp hcheck
  have hspanQ : 0 < certificate.input.b - certificate.input.a :=
    sub_pos.mpr hvalid.1
  have hspan :
      0 < (((certificate.input.b - certificate.input.a : ℚ) : ℝ)) := by
    exact_mod_cast hspanQ
  have hquotient :
      positiveCountReal certificate.input.a ≤
        values.upperQuotient + 1 := by
    unfold TuringWindowInput.Realization.upperQuotient
    rw [show
      (values.sBound -
            (((certificate.input.rightWeight : ℤ) : ℚ) *
              certificate.input.delta : ℚ) +
            values.common) /
            (((certificate.input.b - certificate.input.a : ℚ) : ℝ)) + 1 =
          (values.sBound -
            (((certificate.input.rightWeight : ℤ) : ℚ) *
              certificate.input.delta : ℚ) +
            values.common +
            (((certificate.input.b - certificate.input.a : ℚ) : ℝ))) /
            (((certificate.input.b - certificate.input.a : ℚ) : ℝ)) by
      field_simp]
    apply (le_div_iff₀ hspan).mpr
    linarith [average.upper, flank]
  have hfloor :
      (positiveMultiplicityCount certificate.input.a : ℤ) - 1 ≤
        ⌊values.upperQuotient⌋ := by
    apply Int.le_floor.mpr
    norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [positiveCountReal] at hquotient
    linarith
  have hrounded := certificate.floor_quotient_eq hcheck values
  unfold UpperTuringCertificate.floorTarget at hrounded
  omega

/-! ## Complete source-shaped adapter -/

/-- All non-byte inputs needed by the direct upper-Turing source theorem.
`phase` and `counting` are reusable global analytic theorems.  The scalar and
flank fields are executable finite checks plus endpoint evaluator denotation;
there is no assumed pointwise count or final count bound. -/
structure SourceInputs (countValue : Nat) : Type where
  certificate : UpperTuringCertificate
  certificateChecked : certificate.check = true
  scalarChecked : PT21SourceScalarDenotation.check certificate.input = true
  flank : UpperFlankCertificate certificate.input
  flankChecked : flank.check = true
  flankEndpoints : flank.EndpointDenotation
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PhaseApproximationBridge theta
  counting : PositiveCountingBridge theta S
  upperHeight : ((certificate.input.a : ℚ) : ℝ) =
    ZetaHeadSourceSemantics.sourceHeight
  emittedCount : certificate.count = countValue

namespace SourceInputs

theorem input_a_eq
    {countValue : Nat} (inputs : SourceInputs countValue) :
    inputs.certificate.input.a = (20_000 : ℚ) := by
  have hreal : ((inputs.certificate.input.a : ℚ) : ℝ) = 20_000 := by
    simpa [ZetaHeadSourceSemantics.sourceHeight] using inputs.upperHeight
  exact_mod_cast hreal

theorem input_a_ge_two
    {countValue : Nat} (inputs : SourceInputs countValue) :
    (2 : ℚ) ≤ inputs.certificate.input.a := by
  rw [inputs.input_a_eq]
  norm_num

theorem input_a_above_trudgianThreshold
    {countValue : Nat} (inputs : SourceInputs countValue) :
    168 * Real.pi < (inputs.certificate.input.a : ℝ) := by
  rw [inputs.input_a_eq]
  have hpi := Real.pi_lt_four
  norm_num
  nlinarith

/-- Direct construction of the exact one-sided bridge consumed by atom02. -/
theorem toPositiveCountUpperSourceBridge
    {countValue : Nat} (inputs : SourceInputs countValue) :
    PositiveCountUpperSourceBridge countValue := by
  have hvalid := UpperTuringCertificate.check_eq_true.mp
    inputs.certificateChecked
  have hstrict : inputs.certificate.input.a <
      inputs.certificate.input.b := hvalid.1
  let finite := PT21SourceScalarDenotation.check_sound
    inputs.input_a_ge_two hstrict inputs.scalarChecked
  let values := finite.values inputs.theta inputs.phase
    inputs.input_a_ge_two hstrict
  have hscalars : ScalarRealization inputs.certificate.input values
      inputs.theta :=
    finite.scalarRealization inputs.phase inputs.input_a_ge_two hstrict
  have havg : WindowAverageBounds inputs.certificate.input values :=
    windowAverageBounds inputs.counting values hscalars
      inputs.input_a_above_trudgianThreshold hstrict
  have hflank := inputs.flank.upperIntegralEvidence
    inputs.flankChecked inputs.flankEndpoints
  have hcount :
      positiveMultiplicityCount inputs.certificate.input.a ≤
        inputs.certificate.count :=
    positiveMultiplicityCount_le_upperCertificateCount inputs.certificate
      inputs.certificateChecked values havg hflank
  constructor
  rw [← inputs.emittedCount, ← inputs.upperHeight]
  exact hcount

end SourceInputs

end SparkInterval.TernaryGoldbach.ZetaHeadUpperTuringSourceDenotation

end
