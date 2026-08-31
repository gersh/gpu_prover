/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceBitReverseLayoutDenotation
import SparkInterval.Zeta.PT21SourceDDRadix2Denotation
import SparkInterval.Zeta.PT21SourceDDRadix2Correctness

/-!
# Raw DD bit-reverse scatter refinement

This module closes the layout handoff required by the raw radix-2 theorem:
the CUDA `__brev` scatter of a decoded five-word state realizes the exact
`bitReversed` mathematical state.  The proof is symbolic and allocates no
production transform.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDBitReverseDenotation

open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceBitReverseLayoutDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDRadix2Correctness
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceGridLayoutDenotation

/-- Exact raw destination state of the source bit-reverse scatter. -/
def rawBitReversed {logLength : ℕ} (input : RawState logLength) :
    RawState logLength :=
  ⟨scatter (bitReversePermutation logLength) input.value⟩

/-- Raw layout scattering commutes with decoding and realizes the exact
bit-reversed input state. -/
theorem rawBitReversed_realizes {logLength : ℕ}
    {input : RawState logLength} {exact : ExactState logLength}
    (hinput : StateRealization input exact) :
    StateRealization (rawBitReversed input) (bitReversed exact) := by
  rcases hinput with ⟨decoded, hdecode, hcontains⟩
  let output : DiskState logLength :=
    ⟨scatter (bitReversePermutation logLength) decoded.value⟩
  refine ⟨output, ?_, ?_⟩
  · intro destination
    simpa [rawBitReversed, output] using
      scatter_decode
        SparkInterval.Certified.ComplexDisk.DD.RawDisk.decode
        (bitReversePermutation logLength) input.value decoded.value
        hdecode destination
  · intro destination
    have hvalue := hcontains (bitReverseIndex destination)
    have hreverseLt :=
      reverseBits_lt_two_pow logLength destination.val
    simpa [output, scatter, bitReversePermutation, bitReverseIndex,
      bitReversed, finIndex, Nat.mod_eq_of_lt hreverseLt] using hvalue

/-- The CUDA word expression and the raw state permutation select the same
destination, under the source's explicit 32-bit guard. -/
theorem rawBitReversed_destination_eq_cuda {logLength : ℕ}
    (hpositive : 0 < logLength) (hwidth : logLength ≤ 32)
    (position : Fin (2 ^ logLength)) :
    (bitReversePermutation logLength position).val =
      cudaBrevShift logLength position.val := by
  simpa [bitReversePermutation, bitReverseIndex] using
    (cudaBrevShift_eq_reverseBits hpositive hwidth position.isLt).symm

/-! ## Natural-order input to direct DFT -/

theorem rawPositiveFFT_of_natural_realizes {logLength : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → SparkInterval.Certified.ComplexDisk}
    {input : RawState logLength} {source : ExactState logLength}
    (hsafe : RunSafe implementation rootRaw rootCenterNormBits logLength 0
      (rawBitReversed input))
    (hinput : StateRealization input source)
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength)
      rootDisks positiveTwiddle) :
    StateRealization
      (rawPositiveFFT implementation rootRaw rootCenterNormBits
        (rawBitReversed input))
      (positiveDFTState source) :=
  rawPositiveFFT_realizes_positiveDFT hsafe
    (rawBitReversed_realizes hinput) hrootDecode hroots

theorem rawNegativeFFT_of_natural_realizes {logLength : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → SparkInterval.Certified.ComplexDisk}
    {input : RawState logLength} {source : ExactState logLength}
    (hsafe : RunSafe implementation rootRaw rootCenterNormBits logLength 0
      (rawBitReversed input))
    (hinput : StateRealization input source)
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength)
      rootDisks
        SparkInterval.Zeta.PT21SourceRadix2Denotation.negativeTwiddle) :
    StateRealization
      (rawNegativeFFT implementation rootRaw rootCenterNormBits
        (rawBitReversed input))
      (negativeDFTState source) :=
  rawNegativeFFT_realizes_negativeDFT hsafe
    (rawBitReversed_realizes hinput) hrootDecode hroots

end SparkInterval.Zeta.PT21SourceDDBitReverseDenotation

end
