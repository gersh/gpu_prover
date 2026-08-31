/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Dirichlet.FactoredSmallQDFTCorrectness
import SparkInterval.Zeta.PT21SourceDDRadix2Denotation
import SparkInterval.Zeta.PT21SourceRadix2Denotation

/-!
# Decoded DD radix-2 output to direct DFT

This small adapter composes the raw-word stage-loop refinement with the
already-proved algebraic radix-2 identities.  It is the final static
arithmetic step for a transform: decoded output disks contain the direct
positive or negative DFT, while the actual transform remains external.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDRadix2Correctness

open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.WindowedRadix2
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation

/-- Exact state of direct positive DFT values. -/
noncomputable def positiveDFTState {logLength : ℕ}
    (source : ExactState logLength) : ExactState logLength :=
  ⟨positiveDFT source⟩

/-- Exact state of direct negative DFT values. -/
noncomputable def negativeDFTState {logLength : ℕ}
    (source : ExactState logLength) : ExactState logLength :=
  ⟨negativeDFT source⟩

/-- Raw positive-root source loop. -/
def rawPositiveFFT {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ)
    (input : RawState logLength) :
    RawState logLength :=
  runRawStages implementation rootRaw rootCenterNormBits logLength 0 input

/-- Raw negative-root source loop. -/
def rawNegativeFFT {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ)
    (input : RawState logLength) :
    RawState logLength :=
  runRawStages implementation rootRaw rootCenterNormBits logLength 0 input

/-- Decoded raw positive FFT output contains the direct positive DFT. -/
theorem rawPositiveFFT_realizes_positiveDFT {logLength : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → SparkInterval.Certified.ComplexDisk}
    {input : RawState logLength} {source : ExactState logLength}
    (hsafe : RunSafe implementation rootRaw rootCenterNormBits
      logLength 0 input)
    (hinput : StateRealization input (bitReversed source))
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength)
      rootDisks positiveTwiddle) :
    StateRealization
      (rawPositiveFFT implementation rootRaw rootCenterNormBits input)
      (positiveDFTState source) := by
  rcases runRawStages_realizes (implementation := implementation)
      (rootRaw := rootRaw) (twiddles := positiveTwiddle)
      (rootCenterNormBits := rootCenterNormBits)
      (count := logLength) (stage := 0) (by omega) hsafe hinput
      hrootDecode hroots with
    ⟨decoded, hdecode, hcontains⟩
  refine ⟨decoded, hdecode, ?_⟩
  intro frequency
  have hvalue := hcontains frequency
  change (decoded.value frequency).ContainsComplex
    (positiveDFT source frequency)
  rw [← radix2CorrectFor source frequency]
  exact hvalue

/-- Decoded raw negative FFT output contains the direct negative DFT. -/
theorem rawNegativeFFT_realizes_negativeDFT {logLength : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → SparkInterval.Certified.ComplexDisk}
    {input : RawState logLength} {source : ExactState logLength}
    (hsafe : RunSafe implementation rootRaw rootCenterNormBits
      logLength 0 input)
    (hinput : StateRealization input (bitReversed source))
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength) rootDisks
      SparkInterval.Zeta.PT21SourceRadix2Denotation.negativeTwiddle) :
    StateRealization
      (rawNegativeFFT implementation rootRaw rootCenterNormBits input)
      (negativeDFTState source) := by
  rcases runRawStages_realizes (implementation := implementation)
      (rootRaw := rootRaw)
      (rootCenterNormBits := rootCenterNormBits)
      (twiddles :=
        SparkInterval.Zeta.PT21SourceRadix2Denotation.negativeTwiddle)
      (count := logLength) (stage := 0) (by omega) hsafe hinput
      hrootDecode hroots with
    ⟨decoded, hdecode, hcontains⟩
  refine ⟨decoded, hdecode, ?_⟩
  intro frequency
  have hvalue := hcontains frequency
  change (decoded.value frequency).ContainsComplex
    (negativeDFT source frequency)
  rw [← SparkInterval.Zeta.PT21SourceRadix2Denotation.negativeRun_value_eq_negativeDFT
    source frequency]
  exact hvalue

end SparkInterval.Zeta.PT21SourceDDRadix2Correctness

end
