/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDiskPrimitives
import SparkInterval.Zeta.WindowedRadix2

/-!
# Trace-free source denotation for the PT21 radix-2 evaluator

The checked `FactoredSmallQDFT.Certificate` route is useful when an untrusted
producer supplies a butterfly trace.  The PT21 production evaluator has a
different trust shape: a fixed compiled program executes the same primitive
disk operations billions of times, and its static source/ISA proof should be
reused rather than serializing a proof record for every butterfly.

This module gives that route.  `DiskPrimitives` is the small universal Hoare
contract owed once by the compiled add/subtract/multiply implementations.
`runStages` is the literal source-shaped radix-2 loop over those primitives.
The proofs below are symbolic inductions over the loop count and establish
containment of the already-proved exact positive and negative DFTs.  They do
not evaluate a transform, allocate a source-sized state, or ask a receipt to
carry a trace.

For the CUDA producer, CompCert does not compile the device kernel; a future
machine refinement must connect the reviewed device primitive semantics to
`DiskPrimitives`.  That is a static program theorem, not per-run evidence.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceRadix2Denotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.WindowedRadix2

/-- One source-shaped disk butterfly stage, indexed in natural output order.
No certificate table is materialized: both output slots recompute the same
source indices and select their respective branch. -/
def diskStage {logLength : ℕ} (ops : DiskPrimitives)
    (stage : ℕ) (twiddleDisks : ℕ → ℕ → ComplexDisk)
    (current : DiskState logLength) : DiskState logLength :=
  ⟨fun index =>
    let group := groupAt stage index.val
    let offset := offsetAt stage index.val
    let left := current.value
      (finIndex logLength (scheduledLeft stage group offset))
    let right := current.value
      (finIndex logLength (scheduledRight stage group offset))
    let product := ops.mul right (twiddleDisks stage offset)
    if isLeftOutput stage index.val then
      ops.add left product
    else
      ops.sub left product⟩

/-- A single source stage preserves containment of the exact stage equation.
The stage and root guards are explicit. -/
theorem diskStage_contains_exactStage {logLength stage : ℕ}
    {ops : DiskPrimitives} {twiddleDisks : ℕ → ℕ → ComplexDisk}
    {twiddles : ℕ → ℕ → ℂ}
    {current : DiskState logLength} {exact : ExactState logLength}
    (hstage : stage < logLength)
    (hcurrent : StateContains current exact)
    (htwiddles : TwiddlesContain (logLength := logLength)
      twiddleDisks twiddles) :
    StateContains (diskStage ops stage twiddleDisks current)
      (exactStage stage twiddles exact) := by
  intro index
  let group := groupAt stage index.val
  let offset := offsetAt stage index.val
  let leftIndex := finIndex logLength (scheduledLeft stage group offset)
  let rightIndex := finIndex logLength (scheduledRight stage group offset)
  have hoffset : offset < halfLength stage := by
    exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hproduct :
      (ops.mul (current.value rightIndex) (twiddleDisks stage offset)).ContainsComplex
        (exact.value rightIndex * twiddles stage offset) :=
    ops.mul_contains (hcurrent rightIndex)
      (htwiddles stage hstage offset hoffset)
  by_cases hleft : isLeftOutput stage index.val = true
  · simpa [diskStage, exactStage, group, offset, leftIndex, rightIndex,
        hleft, ButterflyCertificate.exactLeft] using
      ops.add_contains (hcurrent leftIndex) hproduct
  · have hright : isLeftOutput stage index.val = false :=
      Bool.eq_false_of_not_eq_true hleft
    simpa [diskStage, exactStage, group, offset, leftIndex, rightIndex,
        hright, ButterflyCertificate.exactRight] using
      ops.sub_contains (hcurrent leftIndex) hproduct

/-- Literal recursive source loop for a consecutive suffix of radix-2 stages.
Its recursion direction matches `FactoredSmallQDFT.runExactStages`. -/
def runStages {logLength : ℕ} (ops : DiskPrimitives)
    (twiddleDisks : ℕ → ℕ → ComplexDisk) :
    ℕ → ℕ → DiskState logLength → DiskState logLength
  | 0, _, current => current
  | count + 1, stage, current =>
      runStages ops twiddleDisks count (stage + 1)
        (diskStage ops stage twiddleDisks current)

/-- The source loop preserves containment for every admitted consecutive
stage range.  This is a symbolic proof over `count`; it never unfolds a
production value table. -/
theorem runStages_contains_exact {logLength count stage : ℕ}
    {ops : DiskPrimitives} {twiddleDisks : ℕ → ℕ → ComplexDisk}
    {twiddles : ℕ → ℕ → ℂ}
    {current : DiskState logLength} {exact : ExactState logLength}
    (hrange : stage + count ≤ logLength)
    (hcurrent : StateContains current exact)
    (htwiddles : TwiddlesContain (logLength := logLength)
      twiddleDisks twiddles) :
    StateContains (runStages ops twiddleDisks count stage current)
      (runExactStages twiddles count stage exact) := by
  induction count generalizing stage current exact with
  | zero => simpa [runStages, runExactStages] using hcurrent
  | succ count induction =>
      have hstage : stage < logLength := by omega
      have hnextRange : stage + 1 + count ≤ logLength := by omega
      have hnext := diskStage_contains_exactStage (ops := ops)
        hstage hcurrent htwiddles
      simpa only [runStages, runExactStages] using
        induction hnextRange hnext

/-- Complete positive-sign source FFT from an already bit-reversed disk
state. -/
def positiveFFT {logLength : ℕ} (ops : DiskPrimitives)
    (positiveTwiddleDisks : ℕ → ℕ → ComplexDisk)
    (input : DiskState logLength) : DiskState logLength :=
  runStages ops positiveTwiddleDisks logLength 0 input

/-- The trace-free positive source loop encloses the direct positive DFT. -/
theorem positiveFFT_contains_positiveDFT {logLength : ℕ}
    {ops : DiskPrimitives}
    {positiveTwiddleDisks : ℕ → ℕ → ComplexDisk}
    {input : DiskState logLength} {source : ExactState logLength}
    (hinput : StateContains input (bitReversed source))
    (hroots : TwiddlesContain (logLength := logLength)
      positiveTwiddleDisks positiveTwiddle) :
    ∀ frequency,
      (positiveFFT ops positiveTwiddleDisks input).value frequency
        |>.ContainsComplex (positiveDFT source frequency) := by
  have hstaged := runStages_contains_exact
    (ops := ops) (twiddleDisks := positiveTwiddleDisks)
    (twiddles := positiveTwiddle) (count := logLength) (stage := 0)
    (by omega) hinput hroots
  intro frequency
  have hvalue := hstaged frequency
  change
    ((runStages ops positiveTwiddleDisks logLength 0 input).value frequency)
      |>.ContainsComplex (positiveDFT source frequency)
  rw [← radix2CorrectFor source frequency]
  exact hvalue

/-! ## Negative-root exact graph

The larger CUDA-layout module also proves this identity, but the source FFT
only needs the following small conjugation argument.  Keeping it local avoids
loading the complete Bluestein grid/layout development into this arithmetic
module. -/

/-- Negative roots are exact conjugates of the positive root table. -/
noncomputable def negativeTwiddle (stageExponent offset : ℕ) : ℂ :=
  starRingEnd ℂ (positiveTwiddle stageExponent offset)

private theorem conjugateExactState_involutive {logLength : ℕ}
    (state : ExactState logLength) :
    conjugateExactState (conjugateExactState state) = state := by
  cases state with
  | mk value =>
      apply congrArg ExactState.mk
      funext index
      simp [conjugateExactState]

private theorem bitReversed_conjugate {logLength : ℕ}
    (state : ExactState logLength) :
    bitReversed (conjugateExactState state) =
      conjugateExactState (bitReversed state) := by
  rfl

private theorem conjugate_exactStage_negativeTwiddle
    {logLength stage : ℕ} (state : ExactState logLength) :
    conjugateExactState (exactStage stage negativeTwiddle state) =
      exactStage stage positiveTwiddle (conjugateExactState state) := by
  apply congrArg ExactState.mk
  funext index
  simp only [conjugateExactState, exactStage]
  split <;>
    simp [negativeTwiddle, ButterflyCertificate.exactLeft,
      ButterflyCertificate.exactRight]

private theorem runExactStages_negative_eq_conjugate_positive
    {logLength count stage : ℕ} (state : ExactState logLength) :
    runExactStages negativeTwiddle count stage state =
      conjugateExactState
        (runExactStages positiveTwiddle count stage
          (conjugateExactState state)) := by
  induction count generalizing stage state with
  | zero =>
      simp [runExactStages, conjugateExactState_involutive]
  | succ count induction =>
      rw [runExactStages, runExactStages]
      rw [induction]
      rw [← conjugate_exactStage_negativeTwiddle]

theorem negativeRun_value_eq_negativeDFT {logLength : ℕ}
    (source : ExactState logLength) (frequency : Fin (2 ^ logLength)) :
    (runExactStages negativeTwiddle logLength 0
      (bitReversed source)).value frequency = negativeDFT source frequency := by
  rw [runExactStages_negative_eq_conjugate_positive]
  have hinput : conjugateExactState (bitReversed source) =
      bitReversed (conjugateExactState source) :=
    (bitReversed_conjugate source).symm
  rw [hinput]
  change starRingEnd ℂ
      ((runExactStages positiveTwiddle logLength 0
        (bitReversed (conjugateExactState source))).value frequency) = _
  rw [negativeDFT_eq_conjugate_positiveDFT]
  congr 1
  exact radix2CorrectFor (conjugateExactState source) frequency

/-- Complete negative-sign source FFT using the source's direct conjugate
root table. -/
def negativeFFT {logLength : ℕ} (ops : DiskPrimitives)
    (negativeTwiddleDisks : ℕ → ℕ → ComplexDisk)
    (input : DiskState logLength) : DiskState logLength :=
  runStages ops negativeTwiddleDisks logLength 0 input

/-- The trace-free negative source loop encloses the direct negative DFT. -/
theorem negativeFFT_contains_negativeDFT {logLength : ℕ}
    {ops : DiskPrimitives}
    {negativeTwiddleDisks : ℕ → ℕ → ComplexDisk}
    {input : DiskState logLength} {source : ExactState logLength}
    (hinput : StateContains input (bitReversed source))
    (hroots : TwiddlesContain (logLength := logLength)
      negativeTwiddleDisks negativeTwiddle) :
    ∀ frequency,
      (negativeFFT ops negativeTwiddleDisks input).value frequency
        |>.ContainsComplex (negativeDFT source frequency) := by
  have hstaged := runStages_contains_exact
    (ops := ops) (twiddleDisks := negativeTwiddleDisks)
    (twiddles := negativeTwiddle) (count := logLength) (stage := 0)
    (by omega) hinput hroots
  intro frequency
  have hvalue := hstaged frequency
  have hexact := negativeRun_value_eq_negativeDFT source frequency
  rwa [hexact] at hvalue

/-! ## PT21 production-size specializations

These declarations merely instantiate the symbolic theorem.  They do not
construct `2^15` or `2^16` values in the kernel. -/

theorem rowPositive_contains_positiveDFT
    {ops : DiskPrimitives}
    {positiveTwiddleDisks : ℕ → ℕ → ComplexDisk}
    {input : DiskState 15} {source : ExactState 15}
    (hinput : StateContains input (bitReversed source))
    (hroots : TwiddlesContain (logLength := 15)
      positiveTwiddleDisks positiveTwiddle) :
    ∀ frequency,
      (positiveFFT ops positiveTwiddleDisks input).value frequency
        |>.ContainsComplex (positiveDFT source frequency) :=
  positiveFFT_contains_positiveDFT hinput hroots

theorem rowNegative_contains_negativeDFT
    {ops : DiskPrimitives}
    {negativeTwiddleDisks : ℕ → ℕ → ComplexDisk}
    {input : DiskState 15} {source : ExactState 15}
    (hinput : StateContains input (bitReversed source))
    (hroots : TwiddlesContain (logLength := 15)
      negativeTwiddleDisks negativeTwiddle) :
    ∀ frequency,
      (negativeFFT ops negativeTwiddleDisks input).value frequency
        |>.ContainsComplex (negativeDFT source frequency) :=
  negativeFFT_contains_negativeDFT hinput hroots

theorem finalPositive_contains_positiveDFT
    {ops : DiskPrimitives}
    {positiveTwiddleDisks : ℕ → ℕ → ComplexDisk}
    {input : DiskState 16} {source : ExactState 16}
    (hinput : StateContains input (bitReversed source))
    (hroots : TwiddlesContain (logLength := 16)
      positiveTwiddleDisks positiveTwiddle) :
    ∀ frequency,
      (positiveFFT ops positiveTwiddleDisks input).value frequency
        |>.ContainsComplex (positiveDFT source frequency) :=
  positiveFFT_contains_positiveDFT hinput hroots


end SparkInterval.Zeta.PT21SourceRadix2Denotation

end
