/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
import SparkInterval.Zeta.PT21SourceDDUnaryDenotation
import SparkInterval.Zeta.PT21SourceDDWideningDenotation
import SparkInterval.Zeta.PT21SourcePostprocessDenotation
import Mathlib.Data.Nat.Bitwise

/-!
# Raw DD refinement of PT21 `dd_postprocess_G`

This module composes the literal five-word operations used by the CUDA
postprocess kernel: the exact `21/128` disk constant, checked DD multiply,
checked square-error widening, raw sign-bit negation on odd positions, and
the all-zero truncation branch.  The theorem is pointwise and symbolic; it
does not execute a production row or retain a per-cell trace.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDPostprocessDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD
open SparkInterval.Zeta.PT21SourceDDUnaryDenotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation
open SparkInterval.Zeta.PT21SourcePostprocessDenotation

/-! ## Exact raw source constants -/

/-- Five all-zero words written by the truncation branch. -/
def zeroRawDisk : RawDisk := ⟨zeroRawDD, zeroRawDD, 0⟩

@[simp] theorem zeroRawDisk_decode :
    zeroRawDisk.decode = some zeroDisk := by
  simp [zeroRawDisk, RawDisk.decode, zeroRawDD_decode, decodeFinite_zero,
    zeroDisk]

/-- IEEE-754 encoding of the exactly representable source literal `21/128`.
The high real limb is `0x3fc5000000000000`; every other word is positive
zero. -/
def inverseA1RawDD : RawDD := ⟨0x3fc5000000000000, 0⟩

def inverseA1RawDisk : RawDisk :=
  ⟨inverseA1RawDD, zeroRawDD, 0⟩

private theorem decodeFinite_inverseA1 :
    Binary64.decodeFinite 0x3fc5000000000000 = some (21 / 128 : ℚ) := by
  apply (Binary64.decodeFinite_eq_some_iff _ _).mpr
  norm_num [Binary64.wordLimit, Binary64.exponentBits,
    Binary64.fractionModulus, Binary64.exponentModulus,
    Binary64.exponentAllOnes, Binary64.finiteValue,
    Binary64.fractionBits, Binary64.signBit, Binary64.signThreshold]

@[simp] theorem inverseA1RawDD_decode :
    inverseA1RawDD.decode = some (21 / 128 : ℚ) := by
  simp [inverseA1RawDD, RawDD.decode, decodeFinite_inverseA1,
    decodeFinite_zero]

@[simp] theorem inverseA1RawDisk_decode :
    inverseA1RawDisk.decode = some inverseA1Disk := by
  simp [inverseA1RawDisk, RawDisk.decode, inverseA1RawDD_decode,
    zeroRawDD_decode, decodeFinite_zero, inverseA1Disk]

/-! ## Raw parity -/

theorem bitAndOne_eq_modTwo (index : ℕ) : index &&& 1 = index % 2 := by
  rw [show 1 = 2 ^ 0 by norm_num, Nat.and_two_pow, pow_zero, mul_one,
    Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one index with hzero | hone
  · simp [hzero]
  · simp [hone]

theorem bitAndOne_ne_zero_iff (index : ℕ) :
    index &&& 1 ≠ 0 ↔ index % 2 ≠ 0 := by
  rw [bitAndOne_eq_modTwo]

/-- Literal odd-index raw branch after replacing `index & 1` by its equivalent
modulo-two predicate. -/
def rawParity (index : ℕ) (raw : RawDisk) : RawDisk :=
  if index % 2 ≠ 0 then negateRawDisk raw else raw

theorem rawParity_contains
    {index : ℕ} {raw : RawDisk} {disk : ComplexDisk} {value : ℂ}
    (hdecode : raw.decode = some disk)
    (hcontains : disk.ContainsComplex value) :
    ∃ output : ComplexDisk,
      (rawParity index raw).decode = some output ∧
      output.ContainsComplex (parityValue index value) := by
  by_cases hodd : index % 2 ≠ 0
  · refine ⟨negateDisk disk, ?_, ?_⟩
    · simpa [rawParity, hodd] using negateRawDisk_decode hdecode
    · simpa [parityValue, hodd] using negateDisk_contains hcontains
  · exact ⟨disk, by simpa [rawParity, hodd] using hdecode,
      by simpa [parityValue, hodd] using hcontains⟩

/-! ## Literal raw postprocess loop -/

/-- Static implementation interfaces for the two rounded source primitives.
The raw unary and constant operations above need no interface field. -/
structure RawPostprocessImplementation where
  multiply : RawDisk → RawDisk → RawDisk
  multiplySafe : RawDisk → RawDisk → Prop
  multiplyBinding : ∀ left right,
    multiplySafe left right →
      PT21SourceDDPrimitiveDenotation.MulCallBinding left right
        (multiply left right)
  widening : PT21SourceDDWideningDenotation.RawWideningImplementation

namespace RawPostprocessImplementation

/-- Reuse the ordinary source primitive implementation without restating its
multiplication proof. -/
def ofPrimitives
    (primitives : PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation)
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation) :
    RawPostprocessImplementation where
  multiply := primitives.mulOutput
  multiplySafe := primitives.mulSafe
  multiplyBinding := primitives.mulBinding
  widening := widening

end RawPostprocessImplementation

/-! ## Other pointwise raw kernels -/

/-- Literal five-word `dd_copy_add_g_error` worker. -/
def rawCopyAddGError
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation)
    (input : RawDisk) (errorBits : ℕ) : RawDisk :=
  widening.output input errorBits

theorem rawCopyAddGError_contains
    {widening : PT21SourceDDWideningDenotation.RawWideningImplementation}
    {inputRaw : RawDisk} {errorBits : ℕ}
    {inputDisk : ComplexDisk} {input delta : ℂ} {error : ℚ}
    (hsafe : widening.Safe inputRaw errorBits)
    (hinputDecode : inputRaw.decode = some inputDisk)
    (herrorDecode : Binary64.decodeFinite errorBits = some error)
    (hinput : inputDisk.ContainsComplex input)
    (hdelta : CoordinateBounded delta error) :
    ∃ output : ComplexDisk,
      (rawCopyAddGError widening inputRaw errorBits).decode = some output ∧
      output.ContainsComplex (exactCopyAddGError input delta) := by
  have binding := widening.binding inputRaw errorBits hsafe
  rcases binding.output_contains hinputDecode herrorDecode hinput hdelta with
    ⟨output, houtputDecode, houtputContains⟩
  exact ⟨output, by simpa [rawCopyAddGError] using houtputDecode,
    by simpa [exactCopyAddGError] using houtputContains⟩

/-- Literal five-word `dd_pointwise_products` worker. -/
def rawPointwiseProduct
    (primitives : PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation)
    (left right : RawDisk) : RawDisk :=
  primitives.mulOutput left right

theorem rawPointwiseProduct_contains
    {primitives : PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation}
    {leftRaw rightRaw : RawDisk} {leftDisk rightDisk : ComplexDisk}
    {left right : ℂ}
    (hsafe : primitives.mulSafe leftRaw rightRaw)
    (hleftDecode : leftRaw.decode = some leftDisk)
    (hrightDecode : rightRaw.decode = some rightDisk)
    (hleft : leftDisk.ContainsComplex left)
    (hright : rightDisk.ContainsComplex right) :
    ∃ output : ComplexDisk,
      (rawPointwiseProduct primitives leftRaw rightRaw).decode = some output ∧
      output.ContainsComplex (left * right) := by
  exact (primitives.mulBinding leftRaw rightRaw hsafe).output_contains
    hleftDecode hrightDecode hleft hright

/-- Literal raw output of one `dd_postprocess_G` worker. -/
def rawPostprocessG {length : ℕ}
    (implementation : RawPostprocessImplementation)
    (row : Fin length → RawDisk) (transformErrorBits : ℕ)
    (index : Fin length) : RawDisk :=
  if index.val > length / 2 then zeroRawDisk
  else
    let scaled := implementation.multiply (row index) inverseA1RawDisk
    let widened := implementation.widening.output scaled transformErrorBits
    rawParity index.val widened

/-- Exact finite-domain safety needed by the two rounded operations in the
nontruncated branch. -/
def PostprocessSafe {length : ℕ}
    (implementation : RawPostprocessImplementation)
    (row : Fin length → RawDisk) (transformErrorBits : ℕ) : Prop :=
  ∀ index : Fin length,
    index.val ≤ length / 2 →
      implementation.multiplySafe (row index) inverseA1RawDisk ∧
      implementation.widening.Safe
        (implementation.multiply (row index) inverseA1RawDisk)
        transformErrorBits

/-- The complete raw worker decodes to a disk containing the exact source
postprocess expression.  The only numerical hypothesis is the advertised
coordinate bound for the external transform error. -/
theorem rawPostprocessG_contains {length : ℕ}
    {implementation : RawPostprocessImplementation}
    {rowRaw : Fin length → RawDisk}
    {rowDisks : Fin length → ComplexDisk}
    {exactRow delta : Fin length → ℂ}
    {transformErrorBits : ℕ} {transformError : ℚ}
    (hsafe : PostprocessSafe implementation rowRaw transformErrorBits)
    (hrowDecode : ∀ index, (rowRaw index).decode = some (rowDisks index))
    (hrow : ∀ index,
      (rowDisks index).ContainsComplex (exactRow index))
    (herrorDecode : Binary64.decodeFinite transformErrorBits =
      some transformError)
    (hdelta : ∀ index, CoordinateBounded (delta index) transformError) :
    ∀ index,
      ∃ output : ComplexDisk,
        (rawPostprocessG implementation rowRaw transformErrorBits index).decode =
          some output ∧
        output.ContainsComplex (exactPostprocessG exactRow delta index) := by
  intro index
  by_cases htruncate : index.val > length / 2
  · exact ⟨zeroDisk,
      by simpa [rawPostprocessG, htruncate] using zeroRawDisk_decode,
      by simpa [exactPostprocessG, htruncate] using zeroDisk_contains_zero⟩
  · have hindex : index.val ≤ length / 2 := Nat.le_of_not_gt htruncate
    rcases hsafe index hindex with ⟨hmulSafe, hwidenSafe⟩
    let scaledRaw :=
      implementation.multiply (rowRaw index) inverseA1RawDisk
    have hscaledBinding :
        PT21SourceDDPrimitiveDenotation.MulCallBinding
          (rowRaw index) inverseA1RawDisk scaledRaw :=
      implementation.multiplyBinding _ _ hmulSafe
    rcases hscaledBinding.output_contains
        (hrowDecode index) inverseA1RawDisk_decode
        (hrow index) inverseA1Disk_contains with
      ⟨scaledDisk, hscaledDecode, hscaledContains⟩
    let widenedRaw :=
      implementation.widening.output scaledRaw transformErrorBits
    have hwidenBinding :
        PT21SourceDDWideningDenotation.CallBinding
          scaledRaw widenedRaw transformErrorBits :=
      implementation.widening.binding _ _ hwidenSafe
    rcases hwidenBinding.output_contains hscaledDecode herrorDecode
        hscaledContains (hdelta index) with
      ⟨widenedDisk, hwidenedDecode, hwidenedContains⟩
    rcases rawParity_contains (index := index.val) hwidenedDecode
        hwidenedContains with ⟨output, houtputDecode, houtputContains⟩
    refine ⟨output, ?_, ?_⟩
    · simpa [rawPostprocessG, htruncate, scaledRaw, widenedRaw] using
        houtputDecode
    · simpa [exactPostprocessG, htruncate, inverseA1Value] using
        houtputContains

end SparkInterval.Zeta.PT21SourceDDPostprocessDenotation

end
