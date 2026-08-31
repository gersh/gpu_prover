/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation

/-!
# PT21 postprocess and row-convolution denotation

This module composes the middle source kernels after the first Gamma FFT:
`dd_postprocess_G`, the positive G and S transforms, pointwise products, and
the final negative convolution transform.  Every state is a deterministic
function of raw source words; hypotheses are only the exact checker safety
predicates for calls actually made by those functions.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation
open SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Correctness
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDRootTableDenotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation
open SparkInterval.Zeta.PT21SourcePostprocessDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-! ## Row-wide postprocess -/

def rawPostprocessState {logLength : ℕ}
    (implementation : RawPostprocessImplementation)
    (input : RawState logLength) (transformErrorBits : ℕ) :
    RawState logLength :=
  ⟨rawPostprocessG implementation input.value transformErrorBits⟩

noncomputable def exactPostprocessState {logLength : ℕ}
    (input : ExactState logLength)
    (delta : Fin (2 ^ logLength) → ℂ) : ExactState logLength :=
  ⟨exactPostprocessG input.value delta⟩

theorem rawPostprocessState_realizes {logLength : ℕ}
    {implementation : RawPostprocessImplementation}
    {input : RawState logLength} {exact : ExactState logLength}
    {delta : Fin (2 ^ logLength) → ℂ}
    {transformErrorBits : ℕ} {transformError : ℚ}
    (hsafe : PostprocessSafe implementation input.value transformErrorBits)
    (hinput : StateRealization input exact)
    (herrorDecode : SparkInterval.Certificate.Binary64.decodeFinite
      transformErrorBits = some transformError)
    (hdelta : ∀ index, CoordinateBounded (delta index) transformError) :
    StateRealization
      (rawPostprocessState implementation input transformErrorBits)
      (exactPostprocessState exact delta) := by
  rcases hinput with ⟨decoded, hdecode, hcontains⟩
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawPostprocessState implementation input transformErrorBits).value
        index).decode = some output ∧
      output.ContainsComplex
        ((exactPostprocessState exact delta).value index) := by
    intro index
    simpa [rawPostprocessState, exactPostprocessState] using
      (rawPostprocessG_contains (implementation := implementation)
        (hsafe := hsafe) (hrowDecode := hdecode) (hrow := hcontains)
        (herrorDecode := herrorDecode) (hdelta := hdelta) index)
  choose output houtputDecode houtputContains using hcell
  exact ⟨⟨output⟩, houtputDecode, houtputContains⟩

/-! ## Row-wide pointwise product -/

def rawPointwiseProductState {logLength : ℕ}
    (primitives : RawDiskPrimitiveImplementation)
    (left right : RawState logLength) : RawState logLength :=
  ⟨fun index => rawPointwiseProduct primitives
    (left.value index) (right.value index)⟩

noncomputable def exactPointwiseProductState {logLength : ℕ}
    (left right : ExactState logLength) : ExactState logLength :=
  ⟨fun index => left.value index * right.value index⟩

def PointwiseProductSafe {logLength : ℕ}
    (primitives : RawDiskPrimitiveImplementation)
    (left right : RawState logLength) : Prop :=
  ∀ index, primitives.mulSafe (left.value index) (right.value index)

theorem rawPointwiseProductState_realizes {logLength : ℕ}
    {primitives : RawDiskPrimitiveImplementation}
    {leftRaw rightRaw : RawState logLength}
    {left right : ExactState logLength}
    (hsafe : PointwiseProductSafe primitives leftRaw rightRaw)
    (hleft : StateRealization leftRaw left)
    (hright : StateRealization rightRaw right) :
    StateRealization (rawPointwiseProductState primitives leftRaw rightRaw)
      (exactPointwiseProductState left right) := by
  rcases hleft with ⟨leftDisks, hleftDecode, hleftContains⟩
  rcases hright with ⟨rightDisks, hrightDecode, hrightContains⟩
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawPointwiseProductState primitives leftRaw rightRaw).value
        index).decode = some output ∧
      output.ContainsComplex
        ((exactPointwiseProductState left right).value index) := by
    intro index
    simpa [rawPointwiseProductState, exactPointwiseProductState] using
      (rawPointwiseProduct_contains (primitives := primitives)
        (hsafe := hsafe index) (hleftDecode := hleftDecode index)
        (hrightDecode := hrightDecode index)
        (hleft := hleftContains index) (hright := hrightContains index))
  choose output houtputDecode houtputContains using hcell
  exact ⟨⟨output⟩, houtputDecode, houtputContains⟩

/-! ## Literal middle pipeline for one Taylor row -/

def rawRowConvolution {logLength maximumLog : ℕ}
    (postprocess : RawPostprocessImplementation)
    (primitives : RawDiskPrimitiveImplementation)
    (butterfly : RawButterflyImplementation)
    (roots : PositiveRootTable maximumLog)
    (gNegative sInput : RawState logLength)
    (transformErrorBits : ℕ) : RawState logLength :=
  let gPost := rawPostprocessState postprocess gNegative transformErrorBits
  let gPositive := rawPositiveTransform butterfly roots gPost
  let sPositive := rawPositiveTransform butterfly roots sInput
  let products := rawPointwiseProductState primitives gPositive sPositive
  rawNegativeTransform butterfly roots products

noncomputable def exactRowConvolution {logLength : ℕ}
    (gNegative sInput : ExactState logLength)
    (delta : Fin (2 ^ logLength) → ℂ) : ExactState logLength :=
  let gPost := exactPostprocessState gNegative delta
  let gPositive := positiveDFTState gPost
  let sPositive := positiveDFTState sInput
  negativeDFTState (exactPointwiseProductState gPositive sPositive)

/-- The exact five-kernel middle segment for one row.  Its safety premises
are executable finite predicates over the deterministic intermediate raw
states, so a compiled run can establish them without Lean evaluating a row. -/
theorem rawRowConvolution_realizes {logLength maximumLog : ℕ}
    {postprocess : RawPostprocessImplementation}
    {primitives : RawDiskPrimitiveImplementation}
    {butterfly : RawButterflyImplementation}
    {roots : PositiveRootTable maximumLog}
    {gNegativeRaw sInputRaw : RawState logLength}
    {gNegative sInput : ExactState logLength}
    {transformErrorBits : ℕ} {transformError : ℚ}
    {delta : Fin (2 ^ logLength) → ℂ}
    (hle : logLength ≤ maximumLog)
    (hgNegative : StateRealization gNegativeRaw gNegative)
    (hsInput : StateRealization sInputRaw sInput)
    (hpostSafe : PostprocessSafe postprocess gNegativeRaw.value
      transformErrorBits)
    (herrorDecode : SparkInterval.Certificate.Binary64.decodeFinite
      transformErrorBits = some transformError)
    (hdelta : ∀ index, CoordinateBounded (delta index) transformError)
    (hgPositiveSafe : RunSafe butterfly roots.stageRaw
      roots.stageCenterNormBits logLength 0
      (SparkInterval.Zeta.PT21SourceDDBitReverseDenotation.rawBitReversed
        (rawPostprocessState postprocess gNegativeRaw transformErrorBits)))
    (hsPositiveSafe : RunSafe butterfly roots.stageRaw
      roots.stageCenterNormBits logLength 0
      (SparkInterval.Zeta.PT21SourceDDBitReverseDenotation.rawBitReversed
        sInputRaw))
    (hproductSafe : PointwiseProductSafe primitives
      (rawPositiveTransform butterfly roots
        (rawPostprocessState postprocess gNegativeRaw transformErrorBits))
      (rawPositiveTransform butterfly roots sInputRaw))
    (hconvolutionSafe : RunSafe butterfly roots.negativeStageRaw
      roots.stageCenterNormBits logLength 0
      (SparkInterval.Zeta.PT21SourceDDBitReverseDenotation.rawBitReversed
        (rawPointwiseProductState primitives
          (rawPositiveTransform butterfly roots
            (rawPostprocessState postprocess gNegativeRaw transformErrorBits))
          (rawPositiveTransform butterfly roots sInputRaw)))) :
    StateRealization
      (rawRowConvolution postprocess primitives butterfly roots gNegativeRaw
        sInputRaw transformErrorBits)
      (exactRowConvolution gNegative sInput delta) := by
  have hgPost : StateRealization
      (rawPostprocessState postprocess gNegativeRaw transformErrorBits)
      (exactPostprocessState gNegative delta) :=
    rawPostprocessState_realizes hpostSafe hgNegative herrorDecode hdelta
  have hgPositive := rawPositiveTransform_realizes hle hgPositiveSafe hgPost
  have hsPositive := rawPositiveTransform_realizes hle hsPositiveSafe hsInput
  have hproducts := rawPointwiseProductState_realizes hproductSafe
    hgPositive hsPositive
  have hconvolution := rawNegativeTransform_realizes hle
    hconvolutionSafe hproducts
  simpa [rawRowConvolution, exactRowConvolution] using hconvolution

end SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation

end
