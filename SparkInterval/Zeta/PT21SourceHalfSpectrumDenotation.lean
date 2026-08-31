/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourcePostprocessDenotation

/-!
# Trace-free PT21 half-spectrum initialization

This module transcribes `dd_initialize_half_spectrum`.  Indices below
`convolution_length / 2` retain the normalized Taylor sum; every other index
starts from zero widened by `fmax_error`.  The three subsequent source-error
widenings and the final parity negation are applied in their literal order.

The theorem is symbolic in an index of the `2 * convolution_length + 1`
half-spectrum.  Its four `CoordinateBounded` premises are precisely the
finite/analytic estimates consumed by the four source widenings; no estimate
is manufactured by this source proof.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation

/-- Dependent address into the retained prefix. -/
def retainedIndex {convolutionLength : ℕ}
    (index : Fin (2 * convolutionLength + 1))
    (hretained : index.val < convolutionLength / 2) :
    Fin (convolutionLength / 2) :=
  ⟨index.val, hretained⟩

/-- Base branch of `dd_initialize_half_spectrum`.  The source's direct zero
disk with `disk_norm_upper(fmax_error,fmax_error)` has the same denotation as
applying the reusable square-error primitive to an exact zero disk. -/
def diskHalfSpectrumBase {convolutionLength : ℕ}
    (widening : ErrorWideningPrimitive)
    (retained : Fin (convolutionLength / 2) → ComplexDisk)
    (fmaxError : ℚ) (index : Fin (2 * convolutionLength + 1)) :
    ComplexDisk :=
  if hretained : index.val < convolutionLength / 2 then
    retained (retainedIndex index hretained)
  else
    widening.addSquareError
      SparkInterval.Zeta.PT21SourcePostprocessDenotation.zeroDisk fmaxError

/-- Exact value represented by the base branch. -/
def exactHalfSpectrumBase {convolutionLength : ℕ}
    (retained : Fin (convolutionLength / 2) → ℂ)
    (paddingDelta : Fin (2 * convolutionLength + 1) → ℂ)
    (index : Fin (2 * convolutionLength + 1)) : ℂ :=
  if hretained : index.val < convolutionLength / 2 then
    retained (retainedIndex index hretained)
  else
    paddingDelta index

theorem diskHalfSpectrumBase_contains {convolutionLength : ℕ}
    {widening : ErrorWideningPrimitive}
    {retained : Fin (convolutionLength / 2) → ComplexDisk}
    {exactRetained : Fin (convolutionLength / 2) → ℂ}
    {paddingDelta : Fin (2 * convolutionLength + 1) → ℂ}
    {fmaxError : ℚ}
    (hretainedValues : ∀ index,
      (retained index).ContainsComplex (exactRetained index))
    (hpadding : ∀ index, CoordinateBounded (paddingDelta index) fmaxError) :
    ∀ index,
      (diskHalfSpectrumBase widening retained fmaxError index).ContainsComplex
        (exactHalfSpectrumBase exactRetained paddingDelta index) := by
  intro index
  by_cases hretained : index.val < convolutionLength / 2
  · simpa [diskHalfSpectrumBase, exactHalfSpectrumBase, hretained] using
      hretainedValues (retainedIndex index hretained)
  · have hzero := widening.addSquareError_contains
      SparkInterval.Zeta.PT21SourcePostprocessDenotation.zeroDisk_contains_zero
      (hpadding index)
    simpa [diskHalfSpectrumBase, exactHalfSpectrumBase, hretained] using hzero

/-- Literal sequence of the base branch, three unconditional square-error
widenings, and parity negation. -/
def diskHalfSpectrum {convolutionLength : ℕ}
    (widening : ErrorWideningPrimitive)
    (retained : Fin (convolutionLength / 2) → ComplexDisk)
    (fmaxError fhatSumError taylorError transformError : ℚ)
    (index : Fin (2 * convolutionLength + 1)) : ComplexDisk :=
  let base := diskHalfSpectrumBase widening retained fmaxError index
  let fhat := widening.addSquareError base fhatSumError
  let taylor := widening.addSquareError fhat taylorError
  let transformed := widening.addSquareError taylor transformError
  parityDisk index.val transformed

/-- Exact expression enclosed by `diskHalfSpectrum`. -/
def exactHalfSpectrum {convolutionLength : ℕ}
    (retained : Fin (convolutionLength / 2) → ℂ)
    (paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * convolutionLength + 1) → ℂ)
    (index : Fin (2 * convolutionLength + 1)) : ℂ :=
  parityValue index.val
    (((exactHalfSpectrumBase retained paddingDelta index +
        fhatSumDelta index) + taylorDelta index) + transformDelta index)

/-- The complete source half-spectrum worker contains its exact retained or
padding value plus every explicitly admitted source perturbation. -/
theorem diskHalfSpectrum_contains {convolutionLength : ℕ}
    {widening : ErrorWideningPrimitive}
    {retained : Fin (convolutionLength / 2) → ComplexDisk}
    {exactRetained : Fin (convolutionLength / 2) → ℂ}
    {paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * convolutionLength + 1) → ℂ}
    {fmaxError fhatSumError taylorError transformError : ℚ}
    (hretained : ∀ index,
      (retained index).ContainsComplex (exactRetained index))
    (hpadding : ∀ index,
      CoordinateBounded (paddingDelta index) fmaxError)
    (hfhat : ∀ index,
      CoordinateBounded (fhatSumDelta index) fhatSumError)
    (htaylor : ∀ index,
      CoordinateBounded (taylorDelta index) taylorError)
    (htransform : ∀ index,
      CoordinateBounded (transformDelta index) transformError) :
    ∀ index,
      (diskHalfSpectrum widening retained fmaxError fhatSumError
          taylorError transformError index).ContainsComplex
        (exactHalfSpectrum exactRetained paddingDelta fhatSumDelta
          taylorDelta transformDelta index) := by
  intro index
  have hbase := diskHalfSpectrumBase_contains (widening := widening)
    hretained hpadding index
  have hfhatValue := widening.addSquareError_contains hbase (hfhat index)
  have htaylorValue := widening.addSquareError_contains hfhatValue
    (htaylor index)
  have htransformValue := widening.addSquareError_contains htaylorValue
    (htransform index)
  simpa [diskHalfSpectrum, exactHalfSpectrum] using
    parityDisk_contains htransformValue

/-- Production-size specialization.  This fixes only the source array shape;
it does not construct its 65,537 values. -/
theorem sourceHalfSpectrum32768_contains
    {widening : ErrorWideningPrimitive}
    {retained : Fin (32768 / 2) → ComplexDisk}
    {exactRetained : Fin (32768 / 2) → ℂ}
    {paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * 32768 + 1) → ℂ}
    {fmaxError fhatSumError taylorError transformError : ℚ}
    (hretained : ∀ index,
      (retained index).ContainsComplex (exactRetained index))
    (hpadding : ∀ index,
      CoordinateBounded (paddingDelta index) fmaxError)
    (hfhat : ∀ index,
      CoordinateBounded (fhatSumDelta index) fhatSumError)
    (htaylor : ∀ index,
      CoordinateBounded (taylorDelta index) taylorError)
    (htransform : ∀ index,
      CoordinateBounded (transformDelta index) transformError) :
    ∀ index,
      (diskHalfSpectrum widening retained fmaxError fhatSumError
          taylorError transformError index).ContainsComplex
        (exactHalfSpectrum exactRetained paddingDelta fhatSumDelta
          taylorDelta transformDelta index) :=
  diskHalfSpectrum_contains hretained hpadding hfhat htaylor htransform

end SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation

end
