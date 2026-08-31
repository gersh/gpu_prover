/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDisk

/-!
# Lightweight exact unary disk operations for PT21

These operations are exact centre rearrangements.  Keeping their proofs in a
small module lets the non-FFT source denotations avoid importing the complete
windowed-radix correctness development.
-/

set_option autoImplicit false

namespace SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

open SparkInterval.Certified

/-- Exact disk negation. -/
def negateDisk (disk : ComplexDisk) : ComplexDisk :=
  ⟨-disk.re, -disk.im, disk.radius⟩

@[simp] theorem negateDisk_center (disk : ComplexDisk) :
    (negateDisk disk).center = -disk.center := by
  apply Complex.ext <;> simp [negateDisk, ComplexDisk.center]

theorem negateDisk_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (negateDisk disk).ContainsComplex (-value) := by
  rw [ComplexDisk.ContainsComplex, negateDisk_center]
  calc
    ‖-value - -disk.center‖ = ‖value - disk.center‖ := by
      rw [neg_sub_neg]
      exact norm_sub_rev disk.center value
    _ ≤ (disk.radius : ℝ) := hcontains

/-- Exact multiplication by `i`. -/
def timesIDisk (disk : ComplexDisk) : ComplexDisk :=
  ⟨-disk.im, disk.re, disk.radius⟩

@[simp] theorem timesIDisk_center (disk : ComplexDisk) :
    (timesIDisk disk).center = Complex.I * disk.center := by
  apply Complex.ext <;>
    simp [timesIDisk, ComplexDisk.center, Complex.mul_re, Complex.mul_im]

theorem timesIDisk_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (timesIDisk disk).ContainsComplex (Complex.I * value) := by
  rw [ComplexDisk.ContainsComplex, timesIDisk_center]
  have hfactor : Complex.I * value - Complex.I * disk.center =
      Complex.I * (value - disk.center) := by ring
  rw [hfactor, Complex.norm_mul, Complex.norm_I, one_mul]
  exact hcontains

/-- Exact complex conjugation. -/
def conjugateDisk (disk : ComplexDisk) : ComplexDisk :=
  ⟨disk.re, -disk.im, disk.radius⟩

@[simp] theorem conjugateDisk_center (disk : ComplexDisk) :
    (conjugateDisk disk).center = starRingEnd ℂ disk.center := by
  apply Complex.ext <;> simp [conjugateDisk, ComplexDisk.center]

theorem conjugateDisk_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (conjugateDisk disk).ContainsComplex (starRingEnd ℂ value) := by
  rw [ComplexDisk.ContainsComplex, conjugateDisk_center, ← map_sub,
    Complex.norm_conj]
  exact hcontains

/-- Project to the real coordinate while retaining the Euclidean radius. -/
def realProjectionDisk (disk : ComplexDisk) : ComplexDisk :=
  ⟨disk.re, 0, disk.radius⟩

@[simp] theorem realProjectionDisk_center (disk : ComplexDisk) :
    (realProjectionDisk disk).center = (disk.re : ℂ) := by
  apply Complex.ext <;> simp [realProjectionDisk, ComplexDisk.center]

theorem realProjectionDisk_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (realProjectionDisk disk).ContainsComplex (value.re : ℂ) := by
  rw [ComplexDisk.ContainsComplex, realProjectionDisk_center]
  have hsub : (value.re : ℂ) - (disk.re : ℂ) =
      ((value.re - (disk.re : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hre := Complex.abs_re_le_norm (value - disk.center)
  simpa only [Complex.sub_re, ComplexDisk.center_re, realProjectionDisk]
    using hre.trans hcontains

/-- Exact constants used at Hermitian index zero. -/
def onePlusI : ComplexDisk := ⟨1, 1, 0⟩
def oneMinusI : ComplexDisk := ⟨1, -1, 0⟩

theorem onePlusI_contains : onePlusI.ContainsComplex (1 + Complex.I) := by
  have hcenter : onePlusI.center = 1 + Complex.I := by
    apply Complex.ext <;> norm_num [onePlusI, ComplexDisk.center]
  rw [ComplexDisk.ContainsComplex, hcenter, sub_self, norm_zero]
  norm_num [onePlusI]

theorem oneMinusI_contains : oneMinusI.ContainsComplex (1 - Complex.I) := by
  have hcenter : oneMinusI.center = 1 - Complex.I := by
    apply Complex.ext <;> norm_num [oneMinusI, ComplexDisk.center]
  rw [ComplexDisk.ContainsComplex, hcenter, sub_self, norm_zero]
  norm_num [oneMinusI]

/-- Complex value assigned at the exceptional Hermitian endpoint. -/
def hermidftEndpoint (left right : ℂ) : ℂ :=
  ⟨left.re + right.re, left.re - right.re⟩

theorem hermidftEndpoint_eq (left right : ℂ) :
    hermidftEndpoint left right =
      (left.re : ℂ) * (1 + Complex.I) +
        (right.re : ℂ) * (1 - Complex.I) := by
  apply Complex.ext
  · simp [hermidftEndpoint, Complex.mul_re]
  · simp [hermidftEndpoint, Complex.mul_im]
    ring

end SparkInterval.Zeta.PT21SourceDiskUnaryDenotation
