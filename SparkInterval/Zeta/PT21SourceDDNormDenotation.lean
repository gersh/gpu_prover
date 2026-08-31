/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskDD

/-!
# Decoded directed centre-norm bounds for PT21 DD roots

`dd_initialize_root_center_norms` computes one upward bound for each immutable
root centre and the radix-2 kernel reuses it in every multiplication.  This
module checks that bound once at exact rational precision.  It therefore
supports the intended static proof shape without a norm certificate per
butterfly.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDNormDenotation

open SparkInterval.Certificate
open SparkInterval.Certified

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

structure Certificate where
  disk : ComplexDisk
  centerNormBound : ℚ
  deriving Repr, DecidableEq

namespace Certificate

def WellFormed (certificate : Certificate) : Prop :=
  0 ≤ certificate.centerNormBound ∧
    certificate.disk.centerNormSq ≤ certificate.centerNormBound ^ 2

instance (certificate : Certificate) : Decidable certificate.WellFormed := by
  unfold WellFormed
  infer_instance

def check (certificate : Certificate) : Bool := decide certificate.WellFormed

theorem check_sound {certificate : Certificate}
    (hcheck : certificate.check = true) : certificate.WellFormed :=
  of_decide_eq_true hcheck

/-- The checked rational bound is an upper bound for the Euclidean centre
norm used by the multiplication radius proof. -/
theorem center_norm_le
    {certificate : Certificate} (hcheck : certificate.check = true) :
    ‖certificate.disk.center‖ ≤ (certificate.centerNormBound : ℝ) := by
  rcases check_sound hcheck with ⟨hbound, hsquare⟩
  have hboundR : (0 : ℝ) ≤ (certificate.centerNormBound : ℝ) := by
    exact_mod_cast hbound
  have hsquareR : ‖certificate.disk.center‖ ^ 2 ≤
      (certificate.centerNormBound : ℝ) ^ 2 := by
    rw [ComplexDisk.center_norm_sq]
    exact_mod_cast hsquare
  nlinarith [norm_nonneg certificate.disk.center]

end Certificate

structure RawCertificate where
  disk : RawDisk
  centerNormBoundBits : ℕ
  deriving Repr, DecidableEq, BEq

namespace RawCertificate

def decode (raw : RawCertificate) : Option Certificate := do
  let disk ← raw.disk.decode
  let centerNormBound ← Binary64.decodeFinite raw.centerNormBoundBits
  pure ⟨disk, centerNormBound⟩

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

theorem center_norm_le
    {raw : RawCertificate} {certificate : Certificate}
    (hcheck : raw.check = true)
    (hdecode : raw.decode = some certificate) :
    ‖certificate.disk.center‖ ≤ (certificate.centerNormBound : ℝ) := by
  have htyped : certificate.check = true := by
    unfold check at hcheck
    simpa [hdecode] using hcheck
  exact certificate.center_norm_le htyped

end RawCertificate

/-- Static binding of one root-table cell and its reusable directed norm
word. -/
structure RootNormBinding (rootRaw : RawDisk) (centerNormBoundBits : ℕ) :
    Type where
  checked : (RawCertificate.mk rootRaw centerNormBoundBits).check = true

namespace RootNormBinding

theorem center_norm_le
    {rootRaw : RawDisk} {centerNormBoundBits : ℕ}
    (binding : RootNormBinding rootRaw centerNormBoundBits)
    {root : ComplexDisk} {centerNormBound : ℚ}
    (hroot : rootRaw.decode = some root)
    (hbound : Binary64.decodeFinite centerNormBoundBits =
      some centerNormBound) :
    ‖root.center‖ ≤ (centerNormBound : ℝ) := by
  let raw : RawCertificate := ⟨rootRaw, centerNormBoundBits⟩
  let certificate : Certificate := ⟨root, centerNormBound⟩
  have hdecode : raw.decode = some certificate := by
    simp [raw, certificate, RawCertificate.decode, hroot, hbound]
  exact RawCertificate.center_norm_le
    (raw := raw) (certificate := certificate) binding.checked hdecode

end RootNormBinding

/-- Deterministic source `dd_norm_upper` output word. -/
structure RawRootNormProgram where
  centerNormBoundBits : RawDisk → ℕ

namespace RawRootNormProgram

def Safe (program : RawRootNormProgram) (rootRaw : RawDisk) : Prop :=
  (RawCertificate.mk rootRaw (program.centerNormBoundBits rootRaw)).check = true

/-- Exact-check success yields the reusable root-table binding. -/
def binding (program : RawRootNormProgram) (rootRaw : RawDisk)
    (hsafe : program.Safe rootRaw) :
    RootNormBinding rootRaw (program.centerNormBoundBits rootRaw) :=
  ⟨hsafe⟩

end RawRootNormProgram

end SparkInterval.Zeta.PT21SourceDDNormDenotation

end
