/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDFinalPipelineDenotation
import SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
import SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation

/-!
# Complete finite DD window-pipeline denotation

This module is the source-shaped, trace-free composition of one PT21 window:

* 23 Gamma recurrences and source-error widenings;
* negative Gamma FFTs;
* postprocess, positive G/S FFTs, products, and negative convolutions;
* the 23-term normalized retained sum;
* half-spectrum initialization, Hermitian preprocess, and final FFT.

The raw output is a deterministic function of data-only primitive programs
and raw source inputs.  `WindowSafety` is exactly the family of executable
rational-check predicates on the intermediate words.  Lean never evaluates a
32,768- or 65,536-point state.  The theorem intentionally ends at the exact
finite source expression; the Riemann--Siegel/interpolation remainder remains
the separate analytic approximation bridge.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDBitReverseDenotation
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDFinalPipelineDenotation
open SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation
open SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation
open SparkInterval.Zeta.PT21SourceDDHermidftDenotation
open SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
open SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Correctness
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDRootTableDenotation
open SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation
open SparkInterval.Zeta.PT21SourceDDTaylorRetainedDenotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

def sourceStages : ℕ := 23

def liveStage (stage : ℕ) : Fin sourceStages :=
  ⟨stage % sourceStages, Nat.mod_lt _ (by norm_num [sourceStages])⟩

def retainedIndex {logLength : ℕ}
    (index : Fin ((2 ^ logLength) / 2)) : Fin (2 ^ logLength) :=
  ⟨index.val, index.isLt.trans_le (Nat.div_le_self _ _)⟩

theorem reducedLength_eq (logLength : ℕ) :
    2 * 2 ^ logLength = 2 ^ (logLength + 1) := by
  simp [pow_succ, Nat.mul_comm]

/-! ## Data-only source implementations -/

/-- Deterministic raw arithmetic programs.  Their `Safe` predicates are the
exact executable checkers, not theorem-valued per-operation receipts. -/
structure SourcePrograms where
  ordinary : RawDiskPrimitivePrograms
  knownNorm : RawKnownRightNormMulProgram
  widening : PT21SourceDDWideningDenotation.RawWideningProgram
  padding : PT21SourceDDWideningDenotation.RawWideningProgram

namespace SourcePrograms

def ordinaryImplementation (programs : SourcePrograms) :
    RawDiskPrimitiveImplementation :=
  programs.ordinary.toImplementation

def knownNormImplementation (programs : SourcePrograms) :
    RawKnownRightNormMulImplementation :=
  programs.knownNorm.toImplementation

def wideningImplementation (programs : SourcePrograms) :
    PT21SourceDDWideningDenotation.RawWideningImplementation :=
  programs.widening.toImplementation

def butterfly (programs : SourcePrograms) : RawButterflyImplementation :=
  RawButterflyImplementation.ofPrimitives programs.ordinaryImplementation
    programs.knownNormImplementation

def postprocess (programs : SourcePrograms) : RawPostprocessImplementation :=
  RawPostprocessImplementation.ofPrimitives programs.ordinaryImplementation
    programs.wideningImplementation

def halfSpectrum (programs : SourcePrograms) :
    RawHalfSpectrumImplementation :=
  RawHalfSpectrumImplementation.ofPrograms programs.padding
    programs.wideningImplementation

def hermidft (programs : SourcePrograms) : RawHermidftImplementation :=
  RawHermidftImplementation.ofPrimitives programs.ordinaryImplementation
    programs.knownNormImplementation

end SourcePrograms

/-! ## Decoded input and error denotation -/

/-- All non-safety inputs for one source window.  MPFR-generated values and
packet values carry decoded containment; each advertised source error keeps
its exact binary64 decoding and coordinate-bounded perturbation explicit. -/
structure WindowData (logLength : ℕ) : Type where
  gammaExact : Fin (2 ^ logLength) → ℂ
  gamma : RawArrayDenotation gammaExact
  twoPiTExact : Fin (2 ^ logLength) → ℂ
  twoPiT : RawArrayDenotation twoPiTExact
  stageReciprocalExact : ℕ → ℂ
  stageReciprocalRaw : ℕ → RawDisk
  stageReciprocalDisk : ℕ → ComplexDisk
  stageReciprocalDecoded : ∀ stage,
    (stageReciprocalRaw stage).decode = some (stageReciprocalDisk stage)
  stageReciprocalContains : ∀ stage,
    (stageReciprocalDisk stage).ContainsComplex (stageReciprocalExact stage)
  sknExact : Fin sourceStages → ExactState logLength
  sknRaw : Fin sourceStages → RawState logLength
  sknRealizes : ∀ stage, StateRealization (sknRaw stage) (sknExact stage)
  roots : PositiveRootTable (logLength + 1)
  reciprocalLengthExact : ℂ
  reciprocalLengthRaw : RawDisk
  reciprocalLengthDisk : ComplexDisk
  reciprocalLengthDecoded : reciprocalLengthRaw.decode =
    some reciprocalLengthDisk
  reciprocalLengthContains : reciprocalLengthDisk.ContainsComplex
    reciprocalLengthExact
  omegaExact : ℂ
  omegaRaw : RawDisk
  omegaDisk : ComplexDisk
  omegaDecoded : omegaRaw.decode = some omegaDisk
  omegaContains : omegaDisk.ContainsComplex omegaExact
  gErrorBits : ℕ
  gError : ℚ
  gErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    gErrorBits = some gError
  gDelta : Fin sourceStages → Fin (2 ^ logLength) → ℂ
  gDeltaBounded : ∀ stage index,
    CoordinateBounded (gDelta stage index) gError
  transformErrorBits : ℕ
  transformError : ℚ
  transformErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    transformErrorBits = some transformError
  transformDelta : Fin sourceStages → Fin (2 ^ logLength) → ℂ
  transformDeltaBounded : ∀ stage index,
    CoordinateBounded (transformDelta stage index) transformError
  fmaxErrorBits : ℕ
  fmaxError : ℚ
  fmaxErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    fmaxErrorBits = some fmaxError
  fhatSumErrorBits : ℕ
  fhatSumError : ℚ
  fhatSumErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    fhatSumErrorBits = some fhatSumError
  taylorErrorBits : ℕ
  taylorError : ℚ
  taylorErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    taylorErrorBits = some taylorError
  fhatTransformErrorBits : ℕ
  fhatTransformError : ℚ
  fhatTransformErrorDecoded : SparkInterval.Certificate.Binary64.decodeFinite
    fhatTransformErrorBits = some fhatTransformError
  paddingDelta : Fin (2 * 2 ^ logLength + 1) → ℂ
  fhatSumDelta : Fin (2 * 2 ^ logLength + 1) → ℂ
  taylorDelta : Fin (2 * 2 ^ logLength + 1) → ℂ
  fhatTransformDelta : Fin (2 * 2 ^ logLength + 1) → ℂ
  paddingDeltaBounded : ∀ index,
    CoordinateBounded (paddingDelta index) fmaxError
  fhatSumDeltaBounded : ∀ index,
    CoordinateBounded (fhatSumDelta index) fhatSumError
  taylorDeltaBounded : ∀ index,
    CoordinateBounded (taylorDelta index) taylorError
  fhatTransformDeltaBounded : ∀ index,
    CoordinateBounded (fhatTransformDelta index) fhatTransformError

/-! ## Deterministic raw and exact intermediate states -/

def rawGammaNegativeRow {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) (stage : Fin sourceStages) :
    RawState logLength :=
  rawGammaNegativeTransform programs.ordinaryImplementation
    programs.wideningImplementation programs.butterfly data.roots
    data.gamma.raw data.twoPiT.raw data.stageReciprocalRaw stage.val
    data.gErrorBits

noncomputable def exactGammaNegativeRow {logLength : ℕ}
    (data : WindowData logLength) (stage : Fin sourceStages) :
    ExactState logLength :=
  negativeDFTState
    (exactWidenState
      (exactGammaState data.gammaExact data.twoPiTExact
        data.stageReciprocalExact stage.val)
      (data.gDelta stage))

def rawConvolutionRow {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) (stage : Fin sourceStages) :
    RawState logLength :=
  rawRowConvolution programs.postprocess programs.ordinaryImplementation
    programs.butterfly data.roots (rawGammaNegativeRow programs data stage)
    (data.sknRaw stage) data.transformErrorBits

noncomputable def exactConvolutionRow {logLength : ℕ}
    (data : WindowData logLength) (stage : Fin sourceStages) :
    ExactState logLength :=
  exactRowConvolution (exactGammaNegativeRow data stage)
    (data.sknExact stage) (data.transformDelta stage)

def rawRetained {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) : Fin ((2 ^ logLength) / 2) → RawDisk :=
  rawTaylorRetained programs.ordinaryImplementation
    (fun stage index =>
      (rawConvolutionRow programs data (liveStage stage)).value
        (retainedIndex index))
    data.reciprocalLengthRaw sourceStages

noncomputable def exactRetained {logLength : ℕ}
    (data : WindowData logLength) : Fin ((2 ^ logLength) / 2) → ℂ :=
  exactTaylorRetained
    (fun stage index =>
      (exactConvolutionRow data (liveStage stage)).value
        (retainedIndex index))
    data.reciprocalLengthExact sourceStages

def rawHalfSpectrumWindow {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) :
    Fin (2 * 2 ^ logLength + 1) → RawDisk :=
  rawHalfSpectrumArray programs.halfSpectrum (rawRetained programs data)
    data.fmaxErrorBits data.fhatSumErrorBits data.taylorErrorBits
    data.fhatTransformErrorBits

noncomputable def exactHalfSpectrumWindow {logLength : ℕ}
    (data : WindowData logLength) :
    Fin (2 * 2 ^ logLength + 1) → ℂ :=
  exactHalfSpectrumArray (exactRetained data) data.paddingDelta
    data.fhatSumDelta data.taylorDelta data.fhatTransformDelta

def rawWindowOutput {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) : RawState (logLength + 1) :=
  rawFinalTransformWithTable (reducedLength_eq logLength) programs.hermidft
    programs.butterfly data.roots (rawHalfSpectrumWindow programs data)
    data.omegaRaw

noncomputable def exactWindowOutput {logLength : ℕ}
    (data : WindowData logLength) : ExactState (logLength + 1) :=
  positiveDFTState
    (exactHermidftState (reducedLength_eq logLength)
      (exactHalfSpectrumWindow data) data.roots.directValue data.omegaExact)

/-! ## Executable safety predicate for the whole window -/

/-- Every field is an exact finite checker predicate over a deterministic
intermediate state.  A source/CompCert execution proves this record; no field
asserts endpoint meaning or zeta correctness. -/
structure WindowSafety {logLength : ℕ} (programs : SourcePrograms)
    (data : WindowData logLength) : Prop where
  gamma : ∀ stage : Fin sourceStages,
    GammaStateSafe programs.ordinaryImplementation data.gamma.raw
      data.twoPiT.raw data.stageReciprocalRaw stage.val
  gammaWiden : ∀ stage : Fin sourceStages,
    WidenStateSafe programs.wideningImplementation
      (rawGammaState programs.ordinaryImplementation data.gamma.raw
        data.twoPiT.raw data.stageReciprocalRaw stage.val)
      data.gErrorBits
  gammaNegativeFFT : ∀ stage : Fin sourceStages,
    RunSafe programs.butterfly data.roots.negativeStageRaw
      data.roots.stageCenterNormBits logLength 0
      (rawBitReversed
        (rawWidenState programs.wideningImplementation
          (rawGammaState programs.ordinaryImplementation data.gamma.raw
            data.twoPiT.raw data.stageReciprocalRaw stage.val)
          data.gErrorBits))
  postprocess : ∀ stage : Fin sourceStages,
    PostprocessSafe programs.postprocess
      (rawGammaNegativeRow programs data stage).value data.transformErrorBits
  gPositiveFFT : ∀ stage : Fin sourceStages,
    RunSafe programs.butterfly data.roots.stageRaw
      data.roots.stageCenterNormBits logLength 0
      (rawBitReversed
        (rawPostprocessState programs.postprocess
          (rawGammaNegativeRow programs data stage)
          data.transformErrorBits))
  sPositiveFFT : ∀ stage : Fin sourceStages,
    RunSafe programs.butterfly data.roots.stageRaw
      data.roots.stageCenterNormBits logLength 0
      (rawBitReversed (data.sknRaw stage))
  product : ∀ stage : Fin sourceStages,
    PointwiseProductSafe programs.ordinaryImplementation
      (rawPositiveTransform programs.butterfly data.roots
        (rawPostprocessState programs.postprocess
          (rawGammaNegativeRow programs data stage)
          data.transformErrorBits))
      (rawPositiveTransform programs.butterfly data.roots
        (data.sknRaw stage))
  convolutionFFT : ∀ stage : Fin sourceStages,
    RunSafe programs.butterfly data.roots.negativeStageRaw
      data.roots.stageCenterNormBits logLength 0
      (rawBitReversed
        (rawPointwiseProductState programs.ordinaryImplementation
          (rawPositiveTransform programs.butterfly data.roots
            (rawPostprocessState programs.postprocess
              (rawGammaNegativeRow programs data stage)
              data.transformErrorBits))
          (rawPositiveTransform programs.butterfly data.roots
            (data.sknRaw stage))))
  taylor : TaylorRetainedSafe programs.ordinaryImplementation
    (fun stage index =>
      (rawConvolutionRow programs data (liveStage stage)).value
        (retainedIndex index))
    data.reciprocalLengthRaw sourceStages
  halfSpectrum : HalfSpectrumSafe programs.halfSpectrum
    (rawRetained programs data) data.fmaxErrorBits data.fhatSumErrorBits
    data.taylorErrorBits data.fhatTransformErrorBits
  hermidft : HermidftSafe programs.hermidft
    (rawHalfSpectrumWindow programs data) data.roots.directRaw
    data.roots.directCenterNormBits data.omegaRaw
  finalFFT : RunSafe programs.butterfly data.roots.stageRaw
    data.roots.stageCenterNormBits (logLength + 1) 0
    (rawBitReversed
      (rawHermidftState (reducedLength_eq logLength) programs.hermidft
        (rawHalfSpectrumWindow programs data) data.roots.directRaw
        data.roots.directCenterNormBits data.omegaRaw))

/-! ## End-to-end finite denotation theorem -/

theorem rawWindowOutput_realizes {logLength : ℕ}
    {programs : SourcePrograms} {data : WindowData logLength}
    (hsafe : WindowSafety programs data) :
    StateRealization (rawWindowOutput programs data) (exactWindowOutput data) := by
  have hgamma : ∀ stage : Fin sourceStages,
      StateRealization (rawGammaNegativeRow programs data stage)
        (exactGammaNegativeRow data stage) := by
    intro stage
    exact rawGammaNegativeTransform_realizes (by omega)
      (hsafe.gamma stage) data.gamma.decoded data.twoPiT.decoded
      data.stageReciprocalDecoded data.gamma.contains data.twoPiT.contains
      data.stageReciprocalContains (hsafe.gammaWiden stage)
      data.gErrorDecoded (data.gDeltaBounded stage)
      (hsafe.gammaNegativeFFT stage)
  have hconvolution : ∀ stage : Fin sourceStages,
      StateRealization (rawConvolutionRow programs data stage)
        (exactConvolutionRow data stage) := by
    intro stage
    exact rawRowConvolution_realizes (by omega) (hgamma stage)
      (data.sknRealizes stage) (hsafe.postprocess stage)
      data.transformErrorDecoded (data.transformDeltaBounded stage)
      (hsafe.gPositiveFFT stage) (hsafe.sPositiveFFT stage)
      (hsafe.product stage) (hsafe.convolutionFFT stage)
  choose convolutionDisks hconvolutionDecode hconvolutionContains using
    hconvolution
  have hretainedCells := rawTaylorRetained_contains
    (primitives := programs.ordinaryImplementation)
    (hsafe := hsafe.taylor)
    (hrowDecode := fun stage index =>
      hconvolutionDecode (liveStage stage) (retainedIndex index))
    (hrows := fun stage index =>
      hconvolutionContains (liveStage stage) (retainedIndex index))
    (hreciprocalDecode := data.reciprocalLengthDecoded)
    (hreciprocal := data.reciprocalLengthContains)
  choose retainedDisks hretainedDecode hretainedContains using hretainedCells
  have hretained : ArrayRealization (rawRetained programs data)
      (exactRetained data) :=
    ⟨retainedDisks, hretainedDecode, hretainedContains⟩
  have hhalf : ArrayRealization (rawHalfSpectrumWindow programs data)
      (exactHalfSpectrumWindow data) :=
    rawHalfSpectrumArray_realizes hsafe.halfSpectrum hretained
      data.fmaxErrorDecoded data.fhatSumErrorDecoded data.taylorErrorDecoded
      data.fhatTransformErrorDecoded data.paddingDeltaBounded
      data.fhatSumDeltaBounded data.taylorDeltaBounded
      data.fhatTransformDeltaBounded
  exact rawFinalTransformWithTable_realizes (by omega) hsafe.hermidft hhalf
    data.omegaDecoded data.omegaContains hsafe.finalFFT

end SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation

end
