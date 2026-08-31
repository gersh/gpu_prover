/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation
import SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation
import SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation
import SparkInterval.Zeta.PT21SourceDDHermidftDenotation
import SparkInterval.Zeta.PT21SourceDDTaylorRetainedDenotation

/-!
# PT21 retained values through the final real samples

This module joins the retained Taylor array, literal half-spectrum worker,
literal Hermitian preprocess, final positive FFT, and sample projection.  It
does not identify the finite expression with zeta; that analytic remainder is
kept at the existing approximation bridge.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDFinalPipelineDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDGammaTransformDenotation
open SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation
open SparkInterval.Zeta.PT21SourceDDHermidftDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Correctness
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDRootTableDenotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-- Pointwise decoded containment for a raw array whose storage shape is not
itself an FFT state. -/
def ArrayRealization {count : ℕ} (raw : Fin count → RawDisk)
    (exact : Fin count → ℂ) : Prop :=
  ∃ disks : Fin count → ComplexDisk,
    (∀ index, (raw index).decode = some (disks index)) ∧
    ∀ index, (disks index).ContainsComplex (exact index)

/-! ## Retained array to half spectrum -/

def rawHalfSpectrumArray {convolutionLength : ℕ}
    (implementation : RawHalfSpectrumImplementation)
    (retained : Fin (convolutionLength / 2) → RawDisk)
    (fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits : ℕ) :
    Fin (2 * convolutionLength + 1) → RawDisk :=
  rawHalfSpectrum implementation retained fmaxErrorBits fhatSumErrorBits
    taylorErrorBits transformErrorBits

noncomputable def exactHalfSpectrumArray {convolutionLength : ℕ}
    (retained : Fin (convolutionLength / 2) → ℂ)
    (paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * convolutionLength + 1) → ℂ) :
    Fin (2 * convolutionLength + 1) → ℂ :=
  SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation.exactHalfSpectrum
    retained paddingDelta fhatSumDelta taylorDelta transformDelta

theorem rawHalfSpectrumArray_realizes {convolutionLength : ℕ}
    {implementation : RawHalfSpectrumImplementation}
    {retainedRaw : Fin (convolutionLength / 2) → RawDisk}
    {exactRetained : Fin (convolutionLength / 2) → ℂ}
    {paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * convolutionLength + 1) → ℂ}
    {fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits : ℕ}
    {fmaxError fhatSumError taylorError transformError : ℚ}
    (hsafe : HalfSpectrumSafe implementation retainedRaw fmaxErrorBits
      fhatSumErrorBits taylorErrorBits transformErrorBits)
    (hretained : ArrayRealization retainedRaw exactRetained)
    (hfmaxDecode : SparkInterval.Certificate.Binary64.decodeFinite
      fmaxErrorBits = some fmaxError)
    (hfhatDecode : SparkInterval.Certificate.Binary64.decodeFinite
      fhatSumErrorBits = some fhatSumError)
    (htaylorDecode : SparkInterval.Certificate.Binary64.decodeFinite
      taylorErrorBits = some taylorError)
    (htransformDecode : SparkInterval.Certificate.Binary64.decodeFinite
      transformErrorBits = some transformError)
    (hpadding : ∀ index, CoordinateBounded (paddingDelta index) fmaxError)
    (hfhat : ∀ index, CoordinateBounded (fhatSumDelta index) fhatSumError)
    (htaylor : ∀ index, CoordinateBounded (taylorDelta index) taylorError)
    (htransform : ∀ index,
      CoordinateBounded (transformDelta index) transformError) :
    ArrayRealization
      (rawHalfSpectrumArray implementation retainedRaw fmaxErrorBits
        fhatSumErrorBits taylorErrorBits transformErrorBits)
      (exactHalfSpectrumArray exactRetained paddingDelta fhatSumDelta
        taylorDelta transformDelta) := by
  rcases hretained with ⟨retainedDisks, hretainedDecode, hretainedContains⟩
  have hcell := rawHalfSpectrum_contains
    (implementation := implementation) (hsafe := hsafe)
    (hretainedDecode := hretainedDecode) (hretained := hretainedContains)
    (hfmaxDecode := hfmaxDecode) (hfhatDecode := hfhatDecode)
    (htaylorDecode := htaylorDecode) (htransformDecode := htransformDecode)
    (hpadding := hpadding) (hfhat := hfhat) (htaylor := htaylor)
    (htransform := htransform)
  choose disks hdecode hcontains using hcell
  exact ⟨disks, hdecode, hcontains⟩

/-! ## Half spectrum to one raw FFT state -/

def rawHermidftState {logLength reducedLength : ℕ}
    (hsize : reducedLength = 2 ^ logLength)
    (implementation : RawHermidftImplementation)
    (halfSpectrum : Fin (reducedLength + 1) → RawDisk)
    (roots : ℕ → RawDisk) (rootCenterNormBits : ℕ → ℕ)
    (omega : RawDisk) : RawState logLength :=
  ⟨fun index => rawHermidftPreprocess implementation halfSpectrum roots
    rootCenterNormBits omega (Fin.cast hsize.symm index)⟩

noncomputable def exactHermidftState {logLength reducedLength : ℕ}
    (hsize : reducedLength = 2 ^ logLength)
    (halfSpectrum : Fin (reducedLength + 1) → ℂ)
    (roots : ℕ → ℂ) (omega : ℂ) : ExactState logLength :=
  ⟨fun index =>
    SparkInterval.Zeta.PT21SourceHermidftDenotation.exactHermidftPreprocess
      halfSpectrum roots omega (Fin.cast hsize.symm index)⟩

theorem rawHermidftState_realizes {logLength reducedLength : ℕ}
    {hsize : reducedLength = 2 ^ logLength}
    {implementation : RawHermidftImplementation}
    {halfSpectrumRaw : Fin (reducedLength + 1) → RawDisk}
    {exactHalfSpectrum : Fin (reducedLength + 1) → ℂ}
    {rootRaw : ℕ → RawDisk} {rootDisks : ℕ → ComplexDisk}
    {roots : ℕ → ℂ} {rootCenterNormBits : ℕ → ℕ}
    {omegaRaw : RawDisk} {omegaDisk : ComplexDisk} {omegaValue : ℂ}
    (hsafe : HermidftSafe implementation halfSpectrumRaw rootRaw
      rootCenterNormBits omegaRaw)
    (hhalf : ArrayRealization halfSpectrumRaw exactHalfSpectrum)
    (hrootDecode : ∀ index, (rootRaw index).decode = some (rootDisks index))
    (hroots : ∀ index,
      (rootDisks index).ContainsComplex (roots index))
    (homegaDecode : omegaRaw.decode = some omegaDisk)
    (homega : omegaDisk.ContainsComplex omegaValue) :
    StateRealization
      (rawHermidftState hsize implementation halfSpectrumRaw rootRaw
        rootCenterNormBits omegaRaw)
      (exactHermidftState hsize exactHalfSpectrum roots omegaValue) := by
  rcases hhalf with ⟨halfDisks, hhalfDecode, hhalfContains⟩
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawHermidftState hsize implementation halfSpectrumRaw rootRaw
        rootCenterNormBits omegaRaw).value index).decode = some output ∧
      output.ContainsComplex
        ((exactHermidftState hsize exactHalfSpectrum roots omegaValue).value
          index) := by
    intro index
    simpa [rawHermidftState, exactHermidftState] using
      (rawHermidftPreprocess_contains (implementation := implementation)
        (hsafe := hsafe) (hhalfDecode := hhalfDecode)
        (hhalf := hhalfContains) (hrootDecode := hrootDecode)
        (hroots := hroots) (homegaDecode := homegaDecode)
        (homega := homega) (Fin.cast hsize.symm index))
  choose output hdecode hcontains using hcell
  exact ⟨⟨output⟩, hdecode, hcontains⟩

/-! ## Final positive FFT -/

def rawFinalTransform {logLength reducedLength maximumLog : ℕ}
    (hsize : reducedLength = 2 ^ logLength)
    (hermidft : RawHermidftImplementation)
    (butterfly : RawButterflyImplementation)
    (transformRoots : PositiveRootTable maximumLog)
    (halfSpectrum : Fin (reducedLength + 1) → RawDisk)
    (hermidftRoots : ℕ → RawDisk) (hermidftRootNormBits : ℕ → ℕ)
    (omega : RawDisk) : RawState logLength :=
  rawPositiveTransform butterfly transformRoots
    (rawHermidftState hsize hermidft halfSpectrum hermidftRoots
      hermidftRootNormBits omega)

/-- Literal Hermitian preprocess plus final FFT.  Combining this theorem with
`extractRealState_contains` gives the exact real sample expression consumed
by the host endpoint builder. -/
theorem rawFinalTransform_realizes
    {logLength reducedLength maximumLog : ℕ}
    {hsize : reducedLength = 2 ^ logLength}
    {hermidft : RawHermidftImplementation}
    {butterfly : RawButterflyImplementation}
    {transformRoots : PositiveRootTable maximumLog}
    {halfSpectrumRaw : Fin (reducedLength + 1) → RawDisk}
    {exactHalfSpectrum : Fin (reducedLength + 1) → ℂ}
    {hermidftRootRaw : ℕ → RawDisk}
    {hermidftRootDisks : ℕ → ComplexDisk}
    {hermidftRoots : ℕ → ℂ} {hermidftRootNormBits : ℕ → ℕ}
    {omegaRaw : RawDisk} {omegaDisk : ComplexDisk} {omegaValue : ℂ}
    (hle : logLength ≤ maximumLog)
    (hhermidftSafe : HermidftSafe hermidft halfSpectrumRaw hermidftRootRaw
      hermidftRootNormBits omegaRaw)
    (hhalf : ArrayRealization halfSpectrumRaw exactHalfSpectrum)
    (hrootDecode : ∀ index,
      (hermidftRootRaw index).decode = some (hermidftRootDisks index))
    (hroots : ∀ index,
      (hermidftRootDisks index).ContainsComplex (hermidftRoots index))
    (homegaDecode : omegaRaw.decode = some omegaDisk)
    (homega : omegaDisk.ContainsComplex omegaValue)
    (hfftSafe : RunSafe butterfly transformRoots.stageRaw
      transformRoots.stageCenterNormBits logLength 0
      (SparkInterval.Zeta.PT21SourceDDBitReverseDenotation.rawBitReversed
        (rawHermidftState hsize hermidft halfSpectrumRaw hermidftRootRaw
          hermidftRootNormBits omegaRaw))) :
    StateRealization
      (rawFinalTransform hsize hermidft butterfly transformRoots
        halfSpectrumRaw hermidftRootRaw hermidftRootNormBits omegaRaw)
      (positiveDFTState
        (exactHermidftState hsize exactHalfSpectrum hermidftRoots
          omegaValue)) := by
  apply rawPositiveTransform_realizes hle hfftSafe
  exact rawHermidftState_realizes hhermidftSafe hhalf hrootDecode hroots
    homegaDecode homega

/-! ## Shared initialized root table specialization -/

/-- The actual source passes the same maximum-length root and norm tables to
the Hermitian preprocess and to the final FFT. -/
def rawFinalTransformWithTable {logLength reducedLength maximumLog : ℕ}
    (hsize : reducedLength = 2 ^ logLength)
    (hermidft : RawHermidftImplementation)
    (butterfly : RawButterflyImplementation)
    (roots : PositiveRootTable maximumLog)
    (halfSpectrum : Fin (reducedLength + 1) → RawDisk)
    (omega : RawDisk) : RawState logLength :=
  rawFinalTransform hsize hermidft butterfly roots halfSpectrum
    roots.directRaw roots.directCenterNormBits omega

/-- Root decoding and unit-root containment for the Hermitian call graph are
discharged entirely by the initialized table.  Remaining premises are exact
primitive safety, half-spectrum meaning, omega containment, and final FFT
safety. -/
theorem rawFinalTransformWithTable_realizes
    {logLength reducedLength maximumLog : ℕ}
    {hsize : reducedLength = 2 ^ logLength}
    {hermidft : RawHermidftImplementation}
    {butterfly : RawButterflyImplementation}
    {roots : PositiveRootTable maximumLog}
    {halfSpectrumRaw : Fin (reducedLength + 1) → RawDisk}
    {exactHalfSpectrum : Fin (reducedLength + 1) → ℂ}
    {omegaRaw : RawDisk} {omegaDisk : ComplexDisk} {omegaValue : ℂ}
    (hle : logLength ≤ maximumLog)
    (hhermidftSafe : HermidftSafe hermidft halfSpectrumRaw roots.directRaw
      roots.directCenterNormBits omegaRaw)
    (hhalf : ArrayRealization halfSpectrumRaw exactHalfSpectrum)
    (homegaDecode : omegaRaw.decode = some omegaDisk)
    (homega : omegaDisk.ContainsComplex omegaValue)
    (hfftSafe : RunSafe butterfly roots.stageRaw roots.stageCenterNormBits
      logLength 0
      (SparkInterval.Zeta.PT21SourceDDBitReverseDenotation.rawBitReversed
        (rawHermidftState hsize hermidft halfSpectrumRaw roots.directRaw
          roots.directCenterNormBits omegaRaw))) :
    StateRealization
      (rawFinalTransformWithTable hsize hermidft butterfly roots
        halfSpectrumRaw omegaRaw)
      (positiveDFTState
        (exactHermidftState hsize exactHalfSpectrum roots.directValue
          omegaValue)) := by
  exact rawFinalTransform_realizes hle hhermidftSafe hhalf
    roots.directDecoded roots.directContains homegaDecode homega hfftSafe

end SparkInterval.Zeta.PT21SourceDDFinalPipelineDenotation

end
