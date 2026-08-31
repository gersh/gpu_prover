/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
import SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation

/-!
# Raw DD refinement of PT21 half-spectrum initialization

This is the five-word counterpart of `PT21SourceHalfSpectrumDenotation`.  It
retains the source prefix or constructs the direct fmax padding disk, applies
the three checked square-error widenings in source order, and performs the
exact raw parity negation.  The proof is pointwise and does not evaluate the
65,537-cell production array.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD
open SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation
open SparkInterval.Zeta.PT21SourceHalfSpectrumDenotation
open SparkInterval.Zeta.PT21SourcePostprocessDenotation

/-- Static implementation of the direct padding-radius expression and the
reused source widening primitive.  `paddingBinding` allows the implementation
proof to show that the direct `{0,0,disk_norm_upper(e,e)}` source initializer
satisfies the same exact contract as widening the zero disk. -/
structure RawHalfSpectrumImplementation where
  paddingOutput : ℕ → RawDisk
  paddingSafe : ℕ → Prop
  paddingBinding : ∀ errorBits,
    paddingSafe errorBits →
      PT21SourceDDWideningDenotation.CallBinding
        zeroRawDisk (paddingOutput errorBits) errorBits
  widening : PT21SourceDDWideningDenotation.RawWideningImplementation

namespace RawHalfSpectrumImplementation

/-- Reuse an executable exact-check program for the direct fmax padding
initializer.  The actual source output need not call the widening function;
it only needs to emit the same checked raw contract from a zero disk. -/
def ofPrograms
    (padding : PT21SourceDDWideningDenotation.RawWideningProgram)
    (widening : PT21SourceDDWideningDenotation.RawWideningImplementation) :
    RawHalfSpectrumImplementation where
  paddingOutput := fun errorBits => padding.output zeroRawDisk errorBits
  paddingSafe := fun errorBits => padding.Safe zeroRawDisk errorBits
  paddingBinding := by
    intro errorBits hsafe
    exact (padding.toImplementation.binding zeroRawDisk errorBits hsafe)
  widening := widening

end RawHalfSpectrumImplementation

/-- Literal retained/padded raw base branch. -/
def rawHalfSpectrumBase {convolutionLength : ℕ}
    (implementation : RawHalfSpectrumImplementation)
    (retained : Fin (convolutionLength / 2) → RawDisk)
    (fmaxErrorBits : ℕ) (index : Fin (2 * convolutionLength + 1)) :
    RawDisk :=
  if hretained : index.val < convolutionLength / 2 then
    retained (retainedIndex index hretained)
  else implementation.paddingOutput fmaxErrorBits

/-- Literal raw sequence of base, fhat, Taylor, transform, and parity steps. -/
def rawHalfSpectrum {convolutionLength : ℕ}
    (implementation : RawHalfSpectrumImplementation)
    (retained : Fin (convolutionLength / 2) → RawDisk)
    (fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits : ℕ)
    (index : Fin (2 * convolutionLength + 1)) : RawDisk :=
  let base := rawHalfSpectrumBase implementation retained fmaxErrorBits index
  let fhat := implementation.widening.output base fhatSumErrorBits
  let taylor := implementation.widening.output fhat taylorErrorBits
  let transformed := implementation.widening.output taylor transformErrorBits
  rawParity index.val transformed

/-- Exact source-domain guards for one symbolic worker. -/
def HalfSpectrumSafe {convolutionLength : ℕ}
    (implementation : RawHalfSpectrumImplementation)
    (retained : Fin (convolutionLength / 2) → RawDisk)
    (fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits : ℕ) :
    Prop :=
  ∀ index : Fin (2 * convolutionLength + 1),
    (¬ index.val < convolutionLength / 2 →
      implementation.paddingSafe fmaxErrorBits) ∧
    implementation.widening.Safe
      (rawHalfSpectrumBase implementation retained fmaxErrorBits index)
      fhatSumErrorBits ∧
    implementation.widening.Safe
      (implementation.widening.output
        (rawHalfSpectrumBase implementation retained fmaxErrorBits index)
        fhatSumErrorBits)
      taylorErrorBits ∧
    implementation.widening.Safe
      (implementation.widening.output
        (implementation.widening.output
          (rawHalfSpectrumBase implementation retained fmaxErrorBits index)
          fhatSumErrorBits)
        taylorErrorBits)
      transformErrorBits

/-- Complete raw half-spectrum worker denotation.  All four perturbation
hypotheses are the genuine finite/analytic estimates expected by the source;
the static code proof supplies only decoding and primitive safety. -/
theorem rawHalfSpectrum_contains {convolutionLength : ℕ}
    {implementation : RawHalfSpectrumImplementation}
    {retainedRaw : Fin (convolutionLength / 2) → RawDisk}
    {retainedDisks : Fin (convolutionLength / 2) → ComplexDisk}
    {exactRetained : Fin (convolutionLength / 2) → ℂ}
    {paddingDelta fhatSumDelta taylorDelta transformDelta :
      Fin (2 * convolutionLength + 1) → ℂ}
    {fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits : ℕ}
    {fmaxError fhatSumError taylorError transformError : ℚ}
    (hsafe : HalfSpectrumSafe implementation retainedRaw
      fmaxErrorBits fhatSumErrorBits taylorErrorBits transformErrorBits)
    (hretainedDecode : ∀ index,
      (retainedRaw index).decode = some (retainedDisks index))
    (hretained : ∀ index,
      (retainedDisks index).ContainsComplex (exactRetained index))
    (hfmaxDecode : Binary64.decodeFinite fmaxErrorBits = some fmaxError)
    (hfhatDecode : Binary64.decodeFinite fhatSumErrorBits = some fhatSumError)
    (htaylorDecode : Binary64.decodeFinite taylorErrorBits = some taylorError)
    (htransformDecode : Binary64.decodeFinite transformErrorBits =
      some transformError)
    (hpadding : ∀ index, CoordinateBounded (paddingDelta index) fmaxError)
    (hfhat : ∀ index,
      CoordinateBounded (fhatSumDelta index) fhatSumError)
    (htaylor : ∀ index,
      CoordinateBounded (taylorDelta index) taylorError)
    (htransform : ∀ index,
      CoordinateBounded (transformDelta index) transformError) :
    ∀ index,
      ∃ output : ComplexDisk,
        (rawHalfSpectrum implementation retainedRaw fmaxErrorBits
          fhatSumErrorBits taylorErrorBits transformErrorBits index).decode =
            some output ∧
        output.ContainsComplex
          (exactHalfSpectrum exactRetained paddingDelta fhatSumDelta
            taylorDelta transformDelta index) := by
  intro index
  rcases hsafe index with
    ⟨hpaddingSafe, hfhatSafe, htaylorSafe, htransformSafe⟩
  have hbase : ∃ baseDisk : ComplexDisk,
      (rawHalfSpectrumBase implementation retainedRaw fmaxErrorBits index).decode =
        some baseDisk ∧
      baseDisk.ContainsComplex
        (exactHalfSpectrumBase exactRetained paddingDelta index) := by
    by_cases hretainedIndex : index.val < convolutionLength / 2
    · exact ⟨retainedDisks (retainedIndex index hretainedIndex),
        by simpa [rawHalfSpectrumBase, exactHalfSpectrumBase,
          hretainedIndex] using
            hretainedDecode (retainedIndex index hretainedIndex),
        by simpa [exactHalfSpectrumBase, hretainedIndex] using
            hretained (retainedIndex index hretainedIndex)⟩
    · have hpaddingBinding :=
        implementation.paddingBinding fmaxErrorBits
          (hpaddingSafe hretainedIndex)
      rcases hpaddingBinding.output_contains zeroRawDisk_decode hfmaxDecode
          zeroDisk_contains_zero (hpadding index) with
        ⟨baseDisk, hbaseDecode, hbaseContains⟩
      refine ⟨baseDisk, ?_, ?_⟩
      · simpa [rawHalfSpectrumBase, hretainedIndex] using hbaseDecode
      · simpa [exactHalfSpectrumBase, hretainedIndex] using hbaseContains
  rcases hbase with ⟨baseDisk, hbaseDecode, hbaseContains⟩
  let baseRaw :=
    rawHalfSpectrumBase implementation retainedRaw fmaxErrorBits index
  let fhatRaw := implementation.widening.output baseRaw fhatSumErrorBits
  have hfhatBinding : PT21SourceDDWideningDenotation.CallBinding
      baseRaw fhatRaw fhatSumErrorBits :=
    implementation.widening.binding _ _ hfhatSafe
  rcases hfhatBinding.output_contains hbaseDecode hfhatDecode hbaseContains
      (hfhat index) with ⟨fhatDisk, hfhatOutputDecode, hfhatContains⟩
  let taylorRaw := implementation.widening.output fhatRaw taylorErrorBits
  have htaylorBinding : PT21SourceDDWideningDenotation.CallBinding
      fhatRaw taylorRaw taylorErrorBits :=
    implementation.widening.binding _ _ htaylorSafe
  rcases htaylorBinding.output_contains hfhatOutputDecode htaylorDecode
      hfhatContains (htaylor index) with
    ⟨taylorDisk, htaylorOutputDecode, htaylorContains⟩
  let transformRaw :=
    implementation.widening.output taylorRaw transformErrorBits
  have htransformBinding :
      PT21SourceDDWideningDenotation.CallBinding
        taylorRaw transformRaw transformErrorBits :=
    implementation.widening.binding _ _ htransformSafe
  rcases htransformBinding.output_contains htaylorOutputDecode
      htransformDecode htaylorContains (htransform index) with
    ⟨transformDisk, htransformOutputDecode, htransformContains⟩
  rcases rawParity_contains (index := index.val) htransformOutputDecode
      htransformContains with ⟨output, houtputDecode, houtputContains⟩
  refine ⟨output, ?_, ?_⟩
  · simpa [rawHalfSpectrum, baseRaw, fhatRaw, taylorRaw, transformRaw]
      using houtputDecode
  · simpa [exactHalfSpectrum] using houtputContains

end SparkInterval.Zeta.PT21SourceDDHalfSpectrumDenotation

end
