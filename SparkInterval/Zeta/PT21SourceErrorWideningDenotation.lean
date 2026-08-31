/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDisk

/-!
# Static denotation of PT21 square-error widening

The DD source uses `dd_disk_add_square_error` whenever an analytic estimate
is stated separately for the real and imaginary coordinates.  This module
isolates the one reusable primitive contract needed by all of those calls.
It is deliberately universal and source-sized: a machine refinement proves
the contract once for the decoded binary64/DD implementation, rather than
emitting one certificate at every call site.

`CoordinateBounded delta error` is the literal square
`[-error,error] + i[-error,error]`.  The contract says that widening a disk
contains `main + delta` whenever the input disk contains `main`.  Nothing is
evaluated here, and the contract does not turn an analytic error estimate
into a theorem: the caller must still supply the coordinate bounds.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceErrorWideningDenotation

open SparkInterval.Certified

/-- Increase only the rational Euclidean radius. -/
def widenDisk (budget : ℚ) (disk : ComplexDisk) : ComplexDisk :=
  ⟨disk.re, disk.im, disk.radius + budget⟩

@[simp] theorem widenDisk_center (budget : ℚ) (disk : ComplexDisk) :
    (widenDisk budget disk).center = disk.center := rfl

theorem norm_le_of_coordinate_square
    {delta : ℂ} {coordinateBudget diskBudget : ℚ}
    (hcoordinate : 0 ≤ coordinateBudget)
    (hdisk : 0 ≤ diskBudget)
    (hre : |delta.re| ≤ (coordinateBudget : ℝ))
    (him : |delta.im| ≤ (coordinateBudget : ℝ))
    (hsquare : 2 * coordinateBudget ^ 2 ≤ diskBudget ^ 2) :
    ‖delta‖ ≤ (diskBudget : ℝ) := by
  have hcoordinateR : (0 : ℝ) ≤ (coordinateBudget : ℝ) := by
    exact_mod_cast hcoordinate
  have hdiskR : (0 : ℝ) ≤ (diskBudget : ℝ) := by
    exact_mod_cast hdisk
  have hsquareR : 2 * (coordinateBudget : ℝ) ^ 2 ≤
      (diskBudget : ℝ) ^ 2 := by exact_mod_cast hsquare
  have hreSq : delta.re ^ 2 ≤ (coordinateBudget : ℝ) ^ 2 := by
    calc
      delta.re ^ 2 = |delta.re| ^ 2 := (sq_abs delta.re).symm
      _ ≤ (coordinateBudget : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg delta.re) hre 2
  have himSq : delta.im ^ 2 ≤ (coordinateBudget : ℝ) ^ 2 := by
    calc
      delta.im ^ 2 = |delta.im| ^ 2 := (sq_abs delta.im).symm
      _ ≤ (coordinateBudget : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg delta.im) him 2
  have hnormSq : ‖delta‖ ^ 2 ≤ (diskBudget : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg delta]

theorem widenDisk_contains_coordinate_error
    {disk : ComplexDisk} {coordinateBudget diskBudget : ℚ}
    {main delta : ℂ}
    (hcoordinate : 0 ≤ coordinateBudget)
    (hdisk : 0 ≤ diskBudget)
    (hmain : disk.ContainsComplex main)
    (hre : |delta.re| ≤ (coordinateBudget : ℝ))
    (him : |delta.im| ≤ (coordinateBudget : ℝ))
    (hsquare : 2 * coordinateBudget ^ 2 ≤ diskBudget ^ 2) :
    (widenDisk diskBudget disk).ContainsComplex (main + delta) := by
  rw [ComplexDisk.ContainsComplex, widenDisk_center]
  have hdecomp : main + delta - disk.center =
      delta + (main - disk.center) := by ring
  rw [hdecomp]
  calc
    ‖delta + (main - disk.center)‖ ≤
        ‖delta‖ + ‖main - disk.center‖ := norm_add_le _ _
    _ ≤ (diskBudget : ℝ) + (disk.radius : ℝ) := add_le_add
      (norm_le_of_coordinate_square hcoordinate hdisk hre him hsquare) hmain
    _ = ((disk.radius + diskBudget : ℚ) : ℝ) := by push_cast; ring

/-- A complex perturbation bounded independently in both coordinates. -/
structure CoordinateBounded (delta : ℂ) (error : ℚ) : Prop where
  error_nonneg : 0 ≤ error
  re_le : |delta.re| ≤ (error : ℝ)
  im_le : |delta.im| ≤ (error : ℝ)

namespace CoordinateBounded

theorem zero (error : ℚ) (herror : 0 ≤ error) :
    CoordinateBounded 0 error where
  error_nonneg := herror
  re_le := by simp; exact_mod_cast herror
  im_le := by simp; exact_mod_cast herror

theorem neg {delta : ℂ} {error : ℚ}
    (hdelta : CoordinateBounded delta error) :
    CoordinateBounded (-delta) error where
  error_nonneg := hdelta.error_nonneg
  re_le := by simpa using hdelta.re_le
  im_le := by simpa using hdelta.im_le

end CoordinateBounded

/-- Exact Hoare contract of `dd_disk_add_square_error` after decoding its
binary64/DD input and output.  This is a static primitive obligation, not
per-run evidence. -/
structure ErrorWideningPrimitive where
  addSquareError : ComplexDisk → ℚ → ComplexDisk
  addSquareError_contains : ∀ {disk : ComplexDisk} {main delta : ℂ}
      {error : ℚ},
    disk.ContainsComplex main → CoordinateBounded delta error →
      (addSquareError disk error).ContainsComplex (main + delta)

/-! ## Exact-rational implementation adapter -/

/-- Sufficient exact inequalities for a decoded implementation of
`dd_disk_add_square_error`.  `diskBudget` denotes the upward hypotenuse
`disk_norm_upper(error,error)` and `radius_lower` denotes the final upward
radius addition. -/
structure CertifiedWideningImplementation where
  addSquareError : ComplexDisk → ℚ → ComplexDisk
  diskBudget : ℚ → ℚ
  output_re : ∀ disk error,
    (addSquareError disk error).re = disk.re
  output_im : ∀ disk error,
    (addSquareError disk error).im = disk.im
  budget_nonneg : ∀ {error : ℚ}, 0 ≤ error → 0 ≤ diskBudget error
  budget_square : ∀ {error : ℚ}, 0 ≤ error →
    2 * error ^ 2 ≤ (diskBudget error) ^ 2
  radius_lower : ∀ disk error,
    disk.radius + diskBudget error ≤ (addSquareError disk error).radius

namespace CertifiedWideningImplementation

/-- Exact decoded centre/radius inequalities discharge the universal
square-error primitive contract. -/
def toErrorWideningPrimitive
    (implementation : CertifiedWideningImplementation) :
    ErrorWideningPrimitive where
  addSquareError := implementation.addSquareError
  addSquareError_contains := by
    intro disk main delta error hmain hdelta
    have hcanonical :
        (widenDisk
          (implementation.diskBudget error) disk).ContainsComplex
            (main + delta) := by
      apply widenDisk_contains_coordinate_error
        hdelta.error_nonneg (implementation.budget_nonneg hdelta.error_nonneg)
        hmain
      · simpa using hdelta.re_le
      · simpa using hdelta.im_le
      · exact implementation.budget_square hdelta.error_nonneg
    rw [ComplexDisk.ContainsComplex] at hcanonical ⊢
    have hcenter :
        (implementation.addSquareError disk error).center = disk.center := by
      apply Complex.ext
      · simpa [ComplexDisk.center] using implementation.output_re disk error
      · simpa [ComplexDisk.center] using implementation.output_im disk error
    rw [hcenter]
    exact hcanonical.trans (by
      exact_mod_cast implementation.radius_lower disk error)

end CertifiedWideningImplementation

/-! ## Source parity branch -/

/-- Literal `(index & 1) ? -value : value` branch on exact values. -/
def parityValue (index : ℕ) (value : ℂ) : ℂ :=
  if index % 2 ≠ 0 then -value else value

/-- Literal parity branch on decoded disks. -/
def parityDisk (index : ℕ) (disk : ComplexDisk) : ComplexDisk :=
  if index % 2 ≠ 0 then
    ⟨-disk.re, -disk.im, disk.radius⟩
  else disk

theorem parityDisk_contains {index : ℕ} {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (parityDisk index disk).ContainsComplex (parityValue index value) := by
  by_cases hodd : index % 2 ≠ 0
  · have hdisk : parityDisk index disk =
        ⟨-disk.re, -disk.im, disk.radius⟩ := by
      simp [parityDisk, hodd]
    have hvalue : parityValue index value = -value := by
      simp [parityValue, hodd]
    rw [hdisk, hvalue, ComplexDisk.ContainsComplex]
    have hcenter : (⟨-disk.re, -disk.im, disk.radius⟩ : ComplexDisk).center =
        -disk.center := by
      apply Complex.ext <;> simp [ComplexDisk.center]
    rw [hcenter]
    calc
      ‖-value - -disk.center‖ = ‖value - disk.center‖ := by
        rw [neg_sub_neg]
        exact norm_sub_rev disk.center value
      _ ≤ (disk.radius : ℝ) := hcontains
  · simpa [parityDisk, parityValue, hodd] using hcontains

end SparkInterval.Zeta.PT21SourceErrorWideningDenotation

end
