/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDBitReverseDenotation
import SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
import SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
import SparkInterval.Zeta.PT21SourceDDRootTableDenotation
import SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation

/-!
# PT21 Gamma rows through the first source transform

This module composes the literal per-bucket `dd_build_gamma_rows` recurrence,
the `dd_copy_add_g_error` widening, the CUDA bit-reverse scatter, and the
negative radix-2 transform.  It is a symbolic source theorem: the transform
is not evaluated and no per-cell trace or receipt is retained.

The only finite hypotheses are the exact primitive-check predicates on the
live raw words.  The only host numerical hypotheses are decoded containment
of Gamma, `two_pi_t`, stage reciprocals, and the MPFR root table.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDBitReverseDenotation
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Correctness
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDRootTableDenotation
open SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation
open SparkInterval.Zeta.PT21SourcePostprocessDenotation
open SparkInterval.Zeta.PT21SourceTaylorSumDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-! ## `dd_build_gamma_rows` as one transform line -/

/-- Raw row written at `stage` by the source Gamma-row kernel. -/
def rawGammaState {logLength : ℕ}
    (primitives : RawDiskPrimitiveImplementation)
    (gamma0 twoPiT : Fin (2 ^ logLength) → RawDisk)
    (stageReciprocal : ℕ → RawDisk) (stage : ℕ) :
    RawState logLength :=
  ⟨fun index => rawGammaRow primitives (gamma0 index) (twoPiT index)
    stageReciprocal stage⟩

/-- Exact complex row denoted by `rawGammaState`. -/
noncomputable def exactGammaState {logLength : ℕ}
    (gamma0 twoPiT : Fin (2 ^ logLength) → ℂ)
    (stageReciprocal : ℕ → ℂ) (stage : ℕ) : ExactState logLength :=
  ⟨fun index => exactGammaRow (gamma0 index) (twoPiT index)
    stageReciprocal stage⟩

/-- Exact checker domain for every recurrence call in one written row. -/
def GammaStateSafe {logLength : ℕ}
    (primitives : RawDiskPrimitiveImplementation)
    (gamma0 twoPiT : Fin (2 ^ logLength) → RawDisk)
    (stageReciprocal : ℕ → RawDisk) (stage : ℕ) : Prop :=
  ∀ index, GammaRunSafe primitives (gamma0 index) (twoPiT index)
    stageReciprocal stage

/-- Pointwise decoded host inputs and successful exact primitive checks imply
the full Gamma row's mathematical recurrence. -/
theorem rawGammaState_realizes {logLength stage : ℕ}
    {primitives : RawDiskPrimitiveImplementation}
    {gamma0Raw twoPiTRaw : Fin (2 ^ logLength) → RawDisk}
    {stageReciprocalRaw : ℕ → RawDisk}
    {gamma0Disk twoPiTDisk : Fin (2 ^ logLength) → ComplexDisk}
    {stageReciprocalDisk : ℕ → ComplexDisk}
    {gamma0 twoPiT : Fin (2 ^ logLength) → ℂ}
    {stageReciprocal : ℕ → ℂ}
    (hsafe : GammaStateSafe primitives gamma0Raw twoPiTRaw
      stageReciprocalRaw stage)
    (hgamma0Decode : ∀ index,
      (gamma0Raw index).decode = some (gamma0Disk index))
    (htwoPiTDecode : ∀ index,
      (twoPiTRaw index).decode = some (twoPiTDisk index))
    (hreciprocalDecode : ∀ k,
      (stageReciprocalRaw k).decode = some (stageReciprocalDisk k))
    (hgamma0 : ∀ index,
      (gamma0Disk index).ContainsComplex (gamma0 index))
    (htwoPiT : ∀ index,
      (twoPiTDisk index).ContainsComplex (twoPiT index))
    (hreciprocal : ∀ k,
      (stageReciprocalDisk k).ContainsComplex (stageReciprocal k)) :
    StateRealization
      (rawGammaState primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage)
      (exactGammaState gamma0 twoPiT stageReciprocal stage) := by
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawGammaState primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage).value
          index).decode = some output ∧
      output.ContainsComplex
        ((exactGammaState gamma0 twoPiT stageReciprocal stage).value index) := by
    intro index
    simpa [rawGammaState, exactGammaState] using
      (rawGammaRow_contains
        (primitives := primitives)
        (hgamma0Decode := hgamma0Decode index)
        (htwoPiTDecode := htwoPiTDecode index)
        (hreciprocalDecode := hreciprocalDecode)
        (hgamma0 := hgamma0 index) (htwoPiT := htwoPiT index)
        (hreciprocal := hreciprocal) stage (hsafe index))
  choose output hdecode hcontains using hcell
  exact ⟨⟨output⟩, hdecode, hcontains⟩

/-! ## `dd_copy_add_g_error` over one row -/

def rawWidenState {logLength : ℕ}
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation)
    (input : RawState logLength) (errorBits : ℕ) : RawState logLength :=
  ⟨fun index => rawCopyAddGError widening (input.value index) errorBits⟩

noncomputable def exactWidenState {logLength : ℕ}
    (input : ExactState logLength) (delta : Fin (2 ^ logLength) → ℂ) :
    ExactState logLength :=
  ⟨fun index => exactCopyAddGError (input.value index) (delta index)⟩

def WidenStateSafe {logLength : ℕ}
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation)
    (input : RawState logLength) (errorBits : ℕ) : Prop :=
  ∀ index, widening.Safe (input.value index) errorBits

theorem rawWidenState_realizes {logLength : ℕ}
    {widening : PT21SourceDDWideningDenotation.RawWideningImplementation}
    {input : RawState logLength} {exact : ExactState logLength}
    {errorBits : ℕ} {error : ℚ}
    {delta : Fin (2 ^ logLength) → ℂ}
    (hsafe : WidenStateSafe widening input errorBits)
    (hinput : StateRealization input exact)
    (herrorDecode : SparkInterval.Certificate.Binary64.decodeFinite
      errorBits = some error)
    (hdelta : ∀ index,
      SparkInterval.Zeta.PT21SourceErrorWideningDenotation.CoordinateBounded
        (delta index) error) :
    StateRealization (rawWidenState widening input errorBits)
      (exactWidenState exact delta) := by
  rcases hinput with ⟨decoded, hdecode, hcontains⟩
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawWidenState widening input errorBits).value index).decode =
        some output ∧
      output.ContainsComplex ((exactWidenState exact delta).value index) := by
    intro index
    simpa [rawWidenState, exactWidenState] using
      (rawCopyAddGError_contains
        (widening := widening) (hsafe := hsafe index)
        (hinputDecode := hdecode index) (herrorDecode := herrorDecode)
        (hinput := hcontains index) (hdelta := hdelta index))
  choose output houtputDecode houtputContains using hcell
  exact ⟨⟨output⟩, houtputDecode, houtputContains⟩

/-! ## Maximum-root-table transform wrappers -/

/-- Literal bit-reverse plus negative transform, retaining the source's fixed
maximum-root-table stride for a possibly shorter transform. -/
def rawNegativeTransform {logLength maximumLog : ℕ}
    (implementation : RawButterflyImplementation)
    (roots : PositiveRootTable maximumLog) (input : RawState logLength) :
    RawState logLength :=
  rawNegativeFFT implementation roots.negativeStageRaw
    roots.stageCenterNormBits (rawBitReversed input)

/-- Positive-sign counterpart used by the later pipeline transforms. -/
def rawPositiveTransform {logLength maximumLog : ℕ}
    (implementation : RawButterflyImplementation)
    (roots : PositiveRootTable maximumLog) (input : RawState logLength) :
    RawState logLength :=
  rawPositiveFFT implementation roots.stageRaw roots.stageCenterNormBits
    (rawBitReversed input)

theorem rawNegativeTransform_realizes {logLength maximumLog : ℕ}
    {implementation : RawButterflyImplementation}
    {roots : PositiveRootTable maximumLog}
    {input : RawState logLength} {exact : ExactState logLength}
    (hle : logLength ≤ maximumLog)
    (hsafe : RunSafe implementation roots.negativeStageRaw
      roots.stageCenterNormBits logLength 0 (rawBitReversed input))
    (hinput : StateRealization input exact) :
    StateRealization (rawNegativeTransform implementation roots input)
      (negativeDFTState exact) := by
  exact rawNegativeFFT_of_natural_realizes hsafe hinput
    roots.negativeStageDecoded (roots.negativeTwiddlesContainUpTo hle)

theorem rawPositiveTransform_realizes {logLength maximumLog : ℕ}
    {implementation : RawButterflyImplementation}
    {roots : PositiveRootTable maximumLog}
    {input : RawState logLength} {exact : ExactState logLength}
    (hle : logLength ≤ maximumLog)
    (hsafe : RunSafe implementation roots.stageRaw
      roots.stageCenterNormBits logLength 0 (rawBitReversed input))
    (hinput : StateRealization input exact) :
    StateRealization (rawPositiveTransform implementation roots input)
      (positiveDFTState exact) := by
  exact rawPositiveFFT_of_natural_realizes hsafe hinput roots.stageDecoded
    (roots.positiveTwiddlesContainUpTo hle)

/-! ## Complete first source segment -/

def rawGammaNegativeTransform {logLength maximumLog : ℕ}
    (primitives : RawDiskPrimitiveImplementation)
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation)
    (butterfly : RawButterflyImplementation)
    (roots : PositiveRootTable maximumLog)
    (gamma0 twoPiT : Fin (2 ^ logLength) → RawDisk)
    (stageReciprocal : ℕ → RawDisk) (stage errorBits : ℕ) :
    RawState logLength :=
  rawNegativeTransform butterfly roots
    (rawWidenState widening
      (rawGammaState primitives gamma0 twoPiT stageReciprocal stage)
      errorBits)

/-- End-to-end source theorem for one of the 23 independent Gamma rows up to
the first negative FFT.  All large work remains in the checked computation;
Lean composes only the denotations. -/
theorem rawGammaNegativeTransform_realizes
    {logLength maximumLog stage : ℕ}
    {primitives : RawDiskPrimitiveImplementation}
    {widening : PT21SourceDDWideningDenotation.RawWideningImplementation}
    {butterfly : RawButterflyImplementation}
    {roots : PositiveRootTable maximumLog}
    {gamma0Raw twoPiTRaw : Fin (2 ^ logLength) → RawDisk}
    {stageReciprocalRaw : ℕ → RawDisk}
    {gamma0Disk twoPiTDisk : Fin (2 ^ logLength) → ComplexDisk}
    {stageReciprocalDisk : ℕ → ComplexDisk}
    {gamma0 twoPiT : Fin (2 ^ logLength) → ℂ}
    {stageReciprocal : ℕ → ℂ}
    {errorBits : ℕ} {error : ℚ}
    {delta : Fin (2 ^ logLength) → ℂ}
    (hle : logLength ≤ maximumLog)
    (hgammaSafe : GammaStateSafe primitives gamma0Raw twoPiTRaw
      stageReciprocalRaw stage)
    (hgamma0Decode : ∀ index,
      (gamma0Raw index).decode = some (gamma0Disk index))
    (htwoPiTDecode : ∀ index,
      (twoPiTRaw index).decode = some (twoPiTDisk index))
    (hreciprocalDecode : ∀ k,
      (stageReciprocalRaw k).decode = some (stageReciprocalDisk k))
    (hgamma0 : ∀ index,
      (gamma0Disk index).ContainsComplex (gamma0 index))
    (htwoPiT : ∀ index,
      (twoPiTDisk index).ContainsComplex (twoPiT index))
    (hreciprocal : ∀ k,
      (stageReciprocalDisk k).ContainsComplex (stageReciprocal k))
    (hwidenSafe : WidenStateSafe widening
      (rawGammaState primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage)
      errorBits)
    (herrorDecode : SparkInterval.Certificate.Binary64.decodeFinite
      errorBits = some error)
    (hdelta : ∀ index,
      SparkInterval.Zeta.PT21SourceErrorWideningDenotation.CoordinateBounded
        (delta index) error)
    (hfftSafe : RunSafe butterfly roots.negativeStageRaw
      roots.stageCenterNormBits logLength 0
      (rawBitReversed (rawWidenState widening
        (rawGammaState primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage)
        errorBits))) :
    StateRealization
      (rawGammaNegativeTransform primitives widening butterfly roots gamma0Raw
        twoPiTRaw stageReciprocalRaw stage errorBits)
      (negativeDFTState (exactWidenState
        (exactGammaState gamma0 twoPiT stageReciprocal stage) delta)) := by
  apply rawNegativeTransform_realizes hle hfftSafe
  apply rawWidenState_realizes hwidenSafe
  · exact rawGammaState_realizes hgammaSafe hgamma0Decode htwoPiTDecode
      hreciprocalDecode hgamma0 htwoPiT hreciprocal
  · exact herrorDecode
  · exact hdelta

end SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation

end
