/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskDD
import SparkInterval.Zeta.PT21SourceErrorWideningDenotation

/-!
# Decoded DD `add_square_error` primitive

This module gives the literal five-word DD input/output of
`dd_disk_add_square_error` an exact checked meaning.  The two additional raw
words name the coordinate error supplied by the source and the upward
`disk_norm_upper(error,error)` intermediate.  A successful rational check
proves containment for every perturbation in the advertised coordinate
square.

The intermediate word is logical data for the static implementation proof;
it need not be written into a runtime artifact.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDWideningDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-- Exact rational obligations of one decoded source widening call. -/
structure Certificate where
  input : ComplexDisk
  output : ComplexDisk
  coordinateError : ℚ
  diskBudget : ℚ
  deriving Repr, DecidableEq

namespace Certificate

def WellFormed (certificate : Certificate) : Prop :=
  certificate.output.re = certificate.input.re ∧
  certificate.output.im = certificate.input.im ∧
  0 ≤ certificate.coordinateError ∧
  0 ≤ certificate.diskBudget ∧
  2 * certificate.coordinateError ^ 2 ≤ certificate.diskBudget ^ 2 ∧
  certificate.input.radius + certificate.diskBudget ≤
    certificate.output.radius

instance (certificate : Certificate) : Decidable certificate.WellFormed := by
  unfold WellFormed
  infer_instance

def check (certificate : Certificate) : Bool := decide certificate.WellFormed

theorem check_sound {certificate : Certificate}
    (hcheck : certificate.check = true) : certificate.WellFormed :=
  of_decide_eq_true hcheck

/-- The decoded output contains the main value plus every admitted Cartesian
perturbation. -/
theorem output_contains
    {certificate : Certificate} {main delta : ℂ}
    (hcheck : certificate.check = true)
    (hmain : certificate.input.ContainsComplex main)
    (hdelta : CoordinateBounded delta certificate.coordinateError) :
    certificate.output.ContainsComplex (main + delta) := by
  rcases check_sound hcheck with
    ⟨hre, him, herror, hbudget, hsquare, hradius⟩
  have hcanonical := widenDisk_contains_coordinate_error
    herror hbudget hmain hdelta.re_le hdelta.im_le hsquare
  rw [ComplexDisk.ContainsComplex] at hcanonical ⊢
  have hcenter : certificate.output.center = certificate.input.center := by
    apply Complex.ext
    · simpa [ComplexDisk.center] using hre
    · simpa [ComplexDisk.center] using him
  rw [hcenter]
  exact hcanonical.trans (by exact_mod_cast hradius)

end Certificate

/-- Raw DD input/output plus the two directed binary64 budgets. -/
structure RawCertificate where
  input : RawDisk
  output : RawDisk
  coordinateErrorBits : ℕ
  diskBudgetBits : ℕ
  deriving Repr, DecidableEq, BEq

namespace RawCertificate

def decode (raw : RawCertificate) : Option Certificate := do
  let input ← raw.input.decode
  let output ← raw.output.decode
  let coordinateError ← Binary64.decodeFinite raw.coordinateErrorBits
  let diskBudget ← Binary64.decodeFinite raw.diskBudgetBits
  pure ⟨input, output, coordinateError, diskBudget⟩

def check (raw : RawCertificate) : Bool :=
  match raw.decode with
  | none => false
  | some certificate => certificate.check

def Validated (raw : RawCertificate) : Prop :=
  ∃ certificate : Certificate,
    raw.decode = some certificate ∧ certificate.WellFormed

theorem check_sound {raw : RawCertificate}
    (hcheck : raw.check = true) : raw.Validated := by
  unfold check at hcheck
  cases hdecode : raw.decode with
  | none => simp [hdecode] at hcheck
  | some certificate =>
      exact ⟨certificate, hdecode, Certificate.check_sound (by
        simpa [hdecode] using hcheck)⟩

theorem output_contains
    {raw : RawCertificate} {certificate : Certificate}
    (hcheck : raw.check = true)
    (hdecode : raw.decode = some certificate)
    {main delta : ℂ}
    (hmain : certificate.input.ContainsComplex main)
    (hdelta : CoordinateBounded delta certificate.coordinateError) :
    certificate.output.ContainsComplex (main + delta) := by
  have htyped : certificate.check = true := by
    unfold check at hcheck
    simpa [hdecode] using hcheck
  exact certificate.output_contains htyped hmain hdelta

end RawCertificate

/-- Static binding of one actual raw source widening call. -/
structure CallBinding (inputRaw outputRaw : RawDisk)
    (coordinateErrorBits : ℕ) : Type where
  diskBudgetBits : ℕ
  checked : (RawCertificate.mk inputRaw outputRaw coordinateErrorBits
    diskBudgetBits).check = true

namespace CallBinding

/-- Decode a statically checked widening call and expose its exact output
postcondition. -/
theorem output_contains
    {inputRaw outputRaw : RawDisk} {coordinateErrorBits : ℕ}
    (binding : CallBinding inputRaw outputRaw coordinateErrorBits)
    {input : ComplexDisk} {coordinateError : ℚ}
    (hinputDecode : inputRaw.decode = some input)
    (herrorDecode : Binary64.decodeFinite coordinateErrorBits =
      some coordinateError)
    {main delta : ℂ}
    (hmain : input.ContainsComplex main)
    (hdelta : CoordinateBounded delta coordinateError) :
    ∃ output : ComplexDisk,
      outputRaw.decode = some output ∧
        output.ContainsComplex (main + delta) := by
  have checked := binding.checked
  cases houtput : outputRaw.decode with
  | none =>
      simp [RawCertificate.check, RawCertificate.decode, hinputDecode,
        houtput, herrorDecode] at checked
  | some output =>
      cases hbudget : Binary64.decodeFinite binding.diskBudgetBits with
      | none =>
          simp [RawCertificate.check, RawCertificate.decode, hinputDecode,
            houtput, herrorDecode, hbudget] at checked
      | some diskBudget =>
          refine ⟨output, rfl, ?_⟩
          let rawCertificate : RawCertificate :=
            ⟨inputRaw, outputRaw, coordinateErrorBits,
              binding.diskBudgetBits⟩
          let certificate : Certificate :=
            ⟨input, output, coordinateError, diskBudget⟩
          have hdecode : rawCertificate.decode = some certificate := by
            simp [rawCertificate, certificate, RawCertificate.decode,
              hinputDecode, houtput, herrorDecode, hbudget]
          exact RawCertificate.output_contains
            (raw := rawCertificate) (certificate := certificate)
            checked hdecode hmain hdelta

end CallBinding

/-- Universal raw source implementation.  The output and upward norm word
are deterministic functions of the admitted raw input and error word. -/
structure RawWideningImplementation where
  output : RawDisk → ℕ → RawDisk
  diskBudgetBits : RawDisk → ℕ → ℕ
  Safe : RawDisk → ℕ → Prop
  binding : ∀ inputRaw coordinateErrorBits,
    Safe inputRaw coordinateErrorBits →
    CallBinding inputRaw (output inputRaw coordinateErrorBits)
      coordinateErrorBits

/-- Data-only deterministic implementation of the source widening formula. -/
structure RawWideningProgram where
  output : RawDisk → ℕ → RawDisk
  diskBudgetBits : RawDisk → ℕ → ℕ

namespace RawWideningProgram

def Safe (program : RawWideningProgram)
    (inputRaw : RawDisk) (coordinateErrorBits : ℕ) : Prop :=
  (RawCertificate.mk inputRaw
    (program.output inputRaw coordinateErrorBits)
    coordinateErrorBits
    (program.diskBudgetBits inputRaw coordinateErrorBits)).check = true

/-- The executable exact checker constructs the universal widening interface
without a theorem-valued runtime trace. -/
def toImplementation (program : RawWideningProgram) :
    RawWideningImplementation where
  output := program.output
  diskBudgetBits := program.diskBudgetBits
  Safe := program.Safe
  binding := by
    intro inputRaw coordinateErrorBits hsafe
    exact ⟨program.diskBudgetBits inputRaw coordinateErrorBits, hsafe⟩

end RawWideningProgram

end SparkInterval.Zeta.PT21SourceDDWideningDenotation

end
