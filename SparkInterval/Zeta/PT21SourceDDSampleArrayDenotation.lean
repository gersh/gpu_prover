/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation
import SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation

/-!
# Interleaved real sample-array denotation

`dd_extract_samples` writes real and imaginary projections of each final
complex cell into adjacent `RealDisk106` records.  This module proves the
exact quotient/parity layout for the whole array, without evaluating it.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDSampleArrayDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDFinalSampleDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceSampleExtractionDenotation

abbrev RawRealDisk106 :=
  SparkInterval.Certified.ComplexDisk.Containment.Wire.RawRealDisk106

def complexIndex {logLength : ℕ}
    (sample : Fin (2 * 2 ^ logLength)) : Fin (2 ^ logLength) :=
  ⟨sample.val / 2, by
    have hpositive : 0 < 2 ^ logLength := Nat.pow_pos (by omega)
    omega
  ⟩

/-- Literal adjacent field selection used by `dd_extract_samples`. -/
def rawSampleAt {logLength : ℕ} (state : RawState logLength)
    (sample : Fin (2 * 2 ^ logLength)) : RawRealDisk106 :=
  if sample.val % 2 = 0 then
    extractRealRaw (state.value (complexIndex sample))
  else
    extractImagRaw (state.value (complexIndex sample))

/-- Exact real value carried by the corresponding interleaved sample. -/
noncomputable def exactSampleAt {logLength : ℕ} (state : ExactState logLength)
    (sample : Fin (2 * 2 ^ logLength)) : ℝ :=
  if sample.val % 2 = 0 then
    (state.value (complexIndex sample)).re
  else
    (state.value (complexIndex sample)).im

/-- Every interleaved output record decodes to a real-centred disk containing
the exact selected component of the finite source expression. -/
theorem rawSampleArray_realizes {logLength : ℕ}
    {raw : RawState logLength} {exact : ExactState logLength}
    (hstate : StateRealization raw exact) :
    ∃ disks : Fin (2 * 2 ^ logLength) → ComplexDisk,
      (∀ sample, (rawSampleAt raw sample).decode = some (disks sample)) ∧
      ∀ sample,
        (disks sample).ContainsComplex ((exactSampleAt exact sample : ℝ) : ℂ) := by
  rcases hstate with ⟨decoded, hdecode, hcontains⟩
  let disks : Fin (2 * 2 ^ logLength) → ComplexDisk := fun sample =>
    if sample.val % 2 = 0 then
      realProjection (decoded.value (complexIndex sample))
    else
      imagProjection (decoded.value (complexIndex sample))
  refine ⟨disks, ?_, ?_⟩
  · intro sample
    by_cases heven : sample.val % 2 = 0
    · simpa [rawSampleAt, disks, heven] using
        extractRealRaw_decode (hdecode (complexIndex sample))
    · simpa [rawSampleAt, disks, heven] using
        extractImagRaw_decode (hdecode (complexIndex sample))
  · intro sample
    by_cases heven : sample.val % 2 = 0
    · simpa [disks, exactSampleAt, heven] using
        realProjection_contains (hcontains (complexIndex sample))
    · simpa [disks, exactSampleAt, heven] using
        imagProjection_contains (hcontains (complexIndex sample))

/-- Complete finite source window specialized to its interleaved sample
array.  All arithmetic work remains in `WindowSafety`. -/
theorem rawWindowSampleArray_realizes {logLength : ℕ}
    {programs : PT21SourceDDWindowPipelineDenotation.SourcePrograms}
    {data : PT21SourceDDWindowPipelineDenotation.WindowData logLength}
    (hsafe : PT21SourceDDWindowPipelineDenotation.WindowSafety programs data) :
    ∃ disks : Fin (2 * 2 ^ (logLength + 1)) → ComplexDisk,
      (∀ sample,
        (rawSampleAt
          (PT21SourceDDWindowPipelineDenotation.rawWindowOutput programs data)
          sample).decode = some (disks sample)) ∧
      ∀ sample,
        (disks sample).ContainsComplex
          ((exactSampleAt
            (PT21SourceDDWindowPipelineDenotation.exactWindowOutput data)
            sample : ℝ) : ℂ) :=
  rawSampleArray_realizes
    (PT21SourceDDWindowPipelineDenotation.rawWindowOutput_realizes hsafe)

end SparkInterval.Zeta.PT21SourceDDSampleArrayDenotation

end
