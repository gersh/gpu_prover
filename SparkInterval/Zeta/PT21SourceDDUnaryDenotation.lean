/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certificate.Binary64SignFlip
import SparkInterval.Certified.ComplexDiskDD
import SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-!
# Raw DD unary source operations

The PT21 CUDA source implements DD negation by applying unary minus to both
binary64 limbs.  Conjugation and multiplication by `i` are only rearrangements
of that operation, while real projection writes the exact all-zero DD word.
This module proves those five-word transformations commute with exact rational
decoding.  Consequently these operations require no arithmetic receipt and no
additional denotation assumption.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDUnaryDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-- Source `dd_negate_center`: unary minus on both binary64 limbs. -/
def negateRawDD (raw : RawDD) : RawDD :=
  ⟨Binary64.flipSign raw.hiBits, Binary64.flipSign raw.loBits⟩

/-- Raw DD negation commutes with exact-rational decoding. -/
theorem negateRawDD_decode {raw : RawDD} {value : ℚ}
    (hdecode : raw.decode = some value) :
    (negateRawDD raw).decode = some (-value) := by
  unfold RawDD.decode at hdecode ⊢
  cases hhi : Binary64.decodeFinite raw.hiBits with
  | none => simp [hhi] at hdecode
  | some hi =>
      cases hlo : Binary64.decodeFinite raw.loBits with
      | none => simp [hhi, hlo] at hdecode
      | some lo =>
          have hnegHi := Binary64.decodeFinite_flipSign hhi
          have hnegLo := Binary64.decodeFinite_flipSign hlo
          simp [negateRawDD, hnegHi, hnegLo, hhi, hlo] at hdecode ⊢
          rw [← hdecode]
          ring

/-- The all-zero DD word written by aggregate initialization in the source. -/
def zeroRawDD : RawDD := ⟨0, 0⟩

theorem decodeFinite_zero : Binary64.decodeFinite 0 = some 0 := by
  apply (Binary64.decodeFinite_eq_some_iff 0 0).mpr
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Binary64.wordLimit]
  · norm_num [Binary64.exponentBits, Binary64.fractionModulus,
      Binary64.exponentModulus, Binary64.exponentAllOnes]
  · unfold Binary64.finiteValue
    have he : Binary64.exponentBits 0 = 0 := by
      norm_num [Binary64.exponentBits, Binary64.fractionModulus,
        Binary64.exponentModulus]
    have hf : Binary64.fractionBits 0 = 0 := by
      norm_num [Binary64.fractionBits, Binary64.fractionModulus]
    have hs : Binary64.signBit 0 = false := by
      norm_num [Binary64.signBit, Binary64.signThreshold]
    rw [he, hf, hs]
    change (0 : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0
    exact zero_mul _

@[simp] theorem zeroRawDD_decode : zeroRawDD.decode = some 0 := by
  simp [zeroRawDD, RawDD.decode, decodeFinite_zero]

/-- Literal source `dd_disk_negate`. -/
def negateRawDisk (raw : RawDisk) : RawDisk :=
  ⟨negateRawDD raw.re, negateRawDD raw.im, raw.radiusBits⟩

/-- Literal source `dd_disk_conjugate`. -/
def conjugateRawDisk (raw : RawDisk) : RawDisk :=
  ⟨raw.re, negateRawDD raw.im, raw.radiusBits⟩

/-- Literal source `dd_disk_times_i`. -/
def timesIRawDisk (raw : RawDisk) : RawDisk :=
  ⟨negateRawDD raw.im, raw.re, raw.radiusBits⟩

/-- Literal source `dd_disk_real_projection`. -/
def realProjectionRawDisk (raw : RawDisk) : RawDisk :=
  ⟨raw.re, zeroRawDD, raw.radiusBits⟩

theorem negateRawDisk_decode {raw : RawDisk} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (negateRawDisk raw).decode = some (negateDisk disk) := by
  unfold RawDisk.decode at hdecode ⊢
  cases hre : raw.re.decode with
  | none => simp [hre] at hdecode
  | some re =>
      cases him : raw.im.decode with
      | none => simp [hre, him] at hdecode
      | some im =>
          cases hradius : Binary64.decodeFinite raw.radiusBits with
          | none => simp [hre, him, hradius] at hdecode
          | some radius =>
              have hnegRe := negateRawDD_decode hre
              have hnegIm := negateRawDD_decode him
              simp [negateRawDisk, hnegRe, hnegIm, hre, him, hradius]
                at hdecode ⊢
              subst disk
              rfl

theorem conjugateRawDisk_decode {raw : RawDisk} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (conjugateRawDisk raw).decode = some (conjugateDisk disk) := by
  unfold RawDisk.decode at hdecode ⊢
  cases hre : raw.re.decode with
  | none => simp [hre] at hdecode
  | some re =>
      cases him : raw.im.decode with
      | none => simp [hre, him] at hdecode
      | some im =>
          cases hradius : Binary64.decodeFinite raw.radiusBits with
          | none => simp [hre, him, hradius] at hdecode
          | some radius =>
              have hnegIm := negateRawDD_decode him
              simp [conjugateRawDisk, hnegIm, hre, him, hradius]
                at hdecode ⊢
              subst disk
              rfl

theorem timesIRawDisk_decode {raw : RawDisk} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (timesIRawDisk raw).decode = some (timesIDisk disk) := by
  unfold RawDisk.decode at hdecode ⊢
  cases hre : raw.re.decode with
  | none => simp [hre] at hdecode
  | some re =>
      cases him : raw.im.decode with
      | none => simp [hre, him] at hdecode
      | some im =>
          cases hradius : Binary64.decodeFinite raw.radiusBits with
          | none => simp [hre, him, hradius] at hdecode
          | some radius =>
              have hnegIm := negateRawDD_decode him
              simp [timesIRawDisk, hnegIm, hre, him, hradius]
                at hdecode ⊢
              subst disk
              rfl

theorem realProjectionRawDisk_decode {raw : RawDisk} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (realProjectionRawDisk raw).decode =
      some (realProjectionDisk disk) := by
  unfold RawDisk.decode at hdecode ⊢
  cases hre : raw.re.decode with
  | none => simp [hre] at hdecode
  | some re =>
      cases him : raw.im.decode with
      | none => simp [hre, him] at hdecode
      | some im =>
          cases hradius : Binary64.decodeFinite raw.radiusBits with
          | none => simp [hre, him, hradius] at hdecode
          | some radius =>
              simp [realProjectionRawDisk, zeroRawDD_decode, hre, him,
                hradius] at hdecode ⊢
              subst disk
              rfl

/-! ## Direct containment postconditions -/

theorem negateRawDisk_contains
    {raw : RawDisk} {disk : ComplexDisk} {value : ℂ}
    (hdecode : raw.decode = some disk)
    (hcontains : disk.ContainsComplex value) :
    (negateRawDisk raw).decode = some (negateDisk disk) ∧
      (negateDisk disk).ContainsComplex (-value) :=
  ⟨negateRawDisk_decode hdecode, negateDisk_contains hcontains⟩

theorem conjugateRawDisk_contains
    {raw : RawDisk} {disk : ComplexDisk} {value : ℂ}
    (hdecode : raw.decode = some disk)
    (hcontains : disk.ContainsComplex value) :
    (conjugateRawDisk raw).decode = some (conjugateDisk disk) ∧
      (conjugateDisk disk).ContainsComplex (starRingEnd ℂ value) :=
  ⟨conjugateRawDisk_decode hdecode, conjugateDisk_contains hcontains⟩

theorem timesIRawDisk_contains
    {raw : RawDisk} {disk : ComplexDisk} {value : ℂ}
    (hdecode : raw.decode = some disk)
    (hcontains : disk.ContainsComplex value) :
    (timesIRawDisk raw).decode = some (timesIDisk disk) ∧
      (timesIDisk disk).ContainsComplex (Complex.I * value) :=
  ⟨timesIRawDisk_decode hdecode, timesIDisk_contains hcontains⟩

theorem realProjectionRawDisk_contains
    {raw : RawDisk} {disk : ComplexDisk} {value : ℂ}
    (hdecode : raw.decode = some disk)
    (hcontains : disk.ContainsComplex value) :
    (realProjectionRawDisk raw).decode = some (realProjectionDisk disk) ∧
      (realProjectionDisk disk).ContainsComplex (value.re : ℂ) :=
  ⟨realProjectionRawDisk_decode hdecode,
    realProjectionDisk_contains hcontains⟩

end SparkInterval.Zeta.PT21SourceDDUnaryDenotation

end
