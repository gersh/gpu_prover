/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDRadix2Denotation
import SparkInterval.Zeta.PT21SourceSampleExtractionDenotation

/-!
# Raw final FFT state to host endpoint samples

This module joins the raw transform-state theorem to the actual
`dd_extract_samples` field projection and then to the host `make_endpoint`
binding.  It leaves only the two honest approximation-ball endpoint bounds;
no new computation or receipt is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21EndpointApproximationDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceEndpointDenotation
open SparkInterval.Zeta.PT21SourceSampleExtractionDenotation

/-- Pointwise decoded meaning of every real sample written by
`dd_extract_samples`. -/
theorem extractRealState_contains {logLength : ℕ}
    {raw : RawState logLength} {exact : ExactState logLength}
    (hstate : StateRealization raw exact) :
    ∃ decoded : DiskState logLength,
      (∀ index,
        (extractRealRaw (raw.value index)).decode =
          some (realProjection (decoded.value index))) ∧
      ∀ index,
        (realProjection (decoded.value index)).ContainsComplex
          ((exact.value index).re : ℂ) := by
  rcases hstate with ⟨decoded, hdecode, hcontains⟩
  refine ⟨decoded, ?_, ?_⟩
  · intro index
    exact extractRealRaw_decode (hdecode index)
  · intro index
    exact realProjection_contains (hcontains index)

/-- Pointwise decoded meaning of every adjacent imaginary sample. -/
theorem extractImagState_contains {logLength : ℕ}
    {raw : RawState logLength} {exact : ExactState logLength}
    (hstate : StateRealization raw exact) :
    ∃ decoded : DiskState logLength,
      (∀ index,
        (extractImagRaw (raw.value index)).decode =
          some (imagProjection (decoded.value index))) ∧
      ∀ index,
        (imagProjection (decoded.value index)).ContainsComplex
          ((exact.value index).im : ℂ) := by
  rcases hstate with ⟨decoded, hdecode, hcontains⟩
  refine ⟨decoded, ?_, ?_⟩
  · intro index
    exact extractImagRaw_decode (hdecode index)
  · intro index
    exact imagProjection_contains (hcontains index)

/-- One final raw state cell reaches the exact host endpoint binding.  The
two containment hypotheses are precisely the remaining finite
approximation-ball inequalities at this ordinate. -/
theorem realEndpointBinding_of_state {logLength : ℕ}
    {raw : RawState logLength} {exact : ExactState logLength}
    (hstate : StateRealization raw exact)
    (index : Fin (2 ^ logLength))
    {endpoint : PT21ArtifactBinding.SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (hendpoint : RawRealDisk106.decodeSignedEndpoint
      (extractRealRaw (raw.value index)) = some endpoint)
    (herror : 0 ≤ approximation.error (x : ℝ))
    (hlower : ∀ disk : ComplexDisk,
      (raw.value index).decode = some disk →
      (realProjection disk).ContainsComplex
        ((approximation.value (x : ℝ) - approximation.error (x : ℝ) : ℝ) :
          ℂ))
    (hupper : ∀ disk : ComplexDisk,
      (raw.value index).decode = some disk →
      (realProjection disk).ContainsComplex
        ((approximation.value (x : ℝ) + approximation.error (x : ℝ) : ℝ) :
          ℂ)) :
    ∃ binding : DecodedRealDiskEndpointBinding
        (extractRealRaw (raw.value index)) endpoint approximation x,
      binding.decodeSignedEndpoint_eq = hendpoint := by
  rcases hstate with ⟨decoded, hdecode, _hcontains⟩
  let binding := realEndpointBinding (hdecode index) hendpoint herror
    (hlower (decoded.value index) (hdecode index))
    (hupper (decoded.value index) (hdecode index))
  refine ⟨binding, ?_⟩
  exact Subsingleton.elim _ _

end SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation

end
