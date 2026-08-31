/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Dirichlet.FactoredSmallQDFT
import SparkInterval.Zeta.PT21SourceDDButterflyDenotation

/-!
# Trace-free decoded DD radix-2 source loop

This module lifts the statically checked five-word DD butterfly to the literal
radix-2 stage and recursive stage loop.  The proof chooses decoded output
disks only as logical witnesses; it does not evaluate a transform, allocate a
production state, or retain a per-butterfly certificate trace.

The result is a direct raw-word refinement: if the input and root words decode
to disks containing the exact stage inputs, then the raw output words decode
to disks containing `runExactStages`.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDRadix2Denotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDButterflyDenotation

/-- One raw five-word DD transform line. -/
structure RawState (logLength : ℕ) where
  value : Fin (2 ^ logLength) → RawDisk

/-- Pointwise exact decoding of a raw transform state. -/
def StateDecodes {logLength : ℕ}
    (raw : RawState logLength) (decoded : DiskState logLength) : Prop :=
  ∀ index, (raw.value index).decode = some (decoded.value index)

/-- A raw state decodes to disks containing one exact complex state. -/
def StateRealization {logLength : ℕ}
    (raw : RawState logLength) (exact : ExactState logLength) : Prop :=
  ∃ decoded : DiskState logLength,
    StateDecodes raw decoded ∧ StateContains decoded exact

/-- Literal source stage over raw DD words. -/
def rawStage {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (stage : ℕ) (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ)
    (current : RawState logLength) : RawState logLength :=
  ⟨fun index =>
    let group := groupAt stage index.val
    let offset := offsetAt stage index.val
    let left := current.value
      (finIndex logLength (scheduledLeft stage group offset))
    let right := current.value
      (finIndex logLength (scheduledRight stage group offset))
    if isLeftOutput stage index.val then
      implementation.leftOutput left right (rootRaw stage offset)
        (rootCenterNormBits stage offset)
    else
      implementation.rightOutput left right (rootRaw stage offset)
        (rootCenterNormBits stage offset)⟩

/-- Finite-domain guard for every actual butterfly called by one source
stage.  It excludes only malformed/overflowing raw primitive regimes; a
source bound or fail-closed machine proof must establish it for the live
state. -/
def StageSafe {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (stage : ℕ) (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ)
    (current : RawState logLength) : Prop :=
  ∀ index : Fin (2 ^ logLength),
    let group := groupAt stage index.val
    let offset := offsetAt stage index.val
    implementation.Safe
      (current.value
        (finIndex logLength (scheduledLeft stage group offset)))
      (current.value
        (finIndex logLength (scheduledRight stage group offset)))
      (rootRaw stage offset) (rootCenterNormBits stage offset)

/-- One raw source stage realizes the exact butterfly equations. -/
theorem rawStage_realizes_exactStage {logLength stage : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → ComplexDisk}
    {twiddles : ℕ → ℕ → ℂ}
    {current : RawState logLength} {exact : ExactState logLength}
    (hstage : stage < logLength)
    (hsafe : StageSafe implementation stage rootRaw rootCenterNormBits current)
    (hcurrent : StateRealization current exact)
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength) rootDisks twiddles) :
    StateRealization
      (rawStage implementation stage rootRaw rootCenterNormBits current)
      (exactStage stage twiddles exact) := by
  rcases hcurrent with ⟨currentDisks, hcurrentDecode, hcurrentContains⟩
  have hcell : ∀ index : Fin (2 ^ logLength), ∃ output : ComplexDisk,
      ((rawStage implementation stage rootRaw rootCenterNormBits current).value
        index).decode =
        some output ∧
      output.ContainsComplex ((exactStage stage twiddles exact).value index) := by
    intro index
    let group := groupAt stage index.val
    let offset := offsetAt stage index.val
    let leftIndex := finIndex logLength (scheduledLeft stage group offset)
    let rightIndex := finIndex logLength (scheduledRight stage group offset)
    have hoffset : offset < halfLength stage := by
      exact Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hbutterfly :=
      (implementation.binding
        (current.value leftIndex) (current.value rightIndex)
        (rootRaw stage offset) (rootCenterNormBits stage offset)
        (hsafe index)).outputs_contain
        (hcurrentDecode leftIndex) (hcurrentDecode rightIndex)
        (hrootDecode stage offset)
        (hcurrentContains leftIndex) (hcurrentContains rightIndex)
        (hroots stage hstage offset hoffset)
    rcases hbutterfly with
      ⟨leftDisk, rightDisk, hleftDecode, hrightDecode,
        hleftContains, hrightContains⟩
    by_cases hleft : isLeftOutput stage index.val = true
    · refine ⟨leftDisk, ?_, ?_⟩
      · simpa [rawStage, group, offset, leftIndex, rightIndex, hleft]
          using hleftDecode
      · simpa [exactStage, group, offset, leftIndex, rightIndex, hleft,
          ButterflyCertificate.exactLeft] using hleftContains
    · have hright : isLeftOutput stage index.val = false :=
        Bool.eq_false_of_not_eq_true hleft
      refine ⟨rightDisk, ?_, ?_⟩
      · simpa [rawStage, group, offset, leftIndex, rightIndex, hright]
          using hrightDecode
      · simpa [exactStage, group, offset, leftIndex, rightIndex, hright,
          ButterflyCertificate.exactRight] using hrightContains
  choose output hdecode hcontains using hcell
  exact ⟨⟨output⟩, hdecode, hcontains⟩

/-- Literal recursive raw stage loop. -/
def runRawStages {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ) :
    ℕ → ℕ → RawState logLength → RawState logLength
  | 0, _, current => current
  | count + 1, stage, current =>
      runRawStages implementation rootRaw rootCenterNormBits count (stage + 1)
        (rawStage implementation stage rootRaw rootCenterNormBits current)

/-- Safety of exactly the consecutive source stages executed by
`runRawStages`.  This predicate is symbolic in the live states and carries no
operation trace. -/
def RunSafe {logLength : ℕ}
    (implementation : RawButterflyImplementation)
    (rootRaw : ℕ → ℕ → RawDisk)
    (rootCenterNormBits : ℕ → ℕ → ℕ) :
    ℕ → ℕ → RawState logLength → Prop
  | 0, _, _ => True
  | count + 1, stage, current =>
      StageSafe implementation stage rootRaw rootCenterNormBits current ∧
      RunSafe implementation rootRaw rootCenterNormBits count (stage + 1)
        (rawStage implementation stage rootRaw rootCenterNormBits current)

/-- Symbolic induction over the source stage count. -/
theorem runRawStages_realizes {logLength count stage : ℕ}
    {implementation : RawButterflyImplementation}
    {rootRaw : ℕ → ℕ → RawDisk}
    {rootCenterNormBits : ℕ → ℕ → ℕ}
    {rootDisks : ℕ → ℕ → ComplexDisk}
    {twiddles : ℕ → ℕ → ℂ}
    {current : RawState logLength} {exact : ExactState logLength}
    (hrange : stage + count ≤ logLength)
    (hsafe : RunSafe implementation rootRaw rootCenterNormBits
      count stage current)
    (hcurrent : StateRealization current exact)
    (hrootDecode : ∀ stage offset,
      (rootRaw stage offset).decode = some (rootDisks stage offset))
    (hroots : TwiddlesContain (logLength := logLength) rootDisks twiddles) :
    StateRealization
      (runRawStages implementation rootRaw rootCenterNormBits
        count stage current)
      (runExactStages twiddles count stage exact) := by
  induction count generalizing stage current exact with
  | zero => simpa [runRawStages, runExactStages] using hcurrent
  | succ count induction =>
      have hstage : stage < logLength := by omega
      have hnextRange : stage + 1 + count ≤ logLength := by omega
      rcases hsafe with ⟨hstageSafe, hnextSafe⟩
      have hnext := rawStage_realizes_exactStage
        (implementation := implementation)
        (rootCenterNormBits := rootCenterNormBits)
        hstage hstageSafe hcurrent
        hrootDecode hroots
      simpa only [runRawStages, runExactStages] using
        induction hnextRange hnextSafe hnext

end SparkInterval.Zeta.PT21SourceDDRadix2Denotation

end
