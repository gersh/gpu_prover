/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21BlockArtifactWire
import SparkInterval.Zeta.PT21BlockAnalyticDenotation
import SparkInterval.Zeta.PT21CanonicalSemanticCampaign

/-!
# Streaming-shaped PT21 shard artifact finalizer

This module lifts the canonical per-block byte decoder to one canonical PT21
shard.  The envelope is deliberately simple enough for a CompCert/C
implementation and for streaming execution:

* eight-byte magic `PT21LSH1` (distinct from the pre-existing commitment-only
  `PT21SHD1/PT21SFT1` native archive);
* little-endian `u32` version, shard index, artifact count, and reserved zero;
* exactly `artifactCount` frames, each a little-endian `u32` length followed
  by one canonical v2 block artifact; and
* exact EOF after the last frame.

The checker requires the canonical shard's exact clipped block count and
consecutive block indices.  Its proof is symbolic in the list and block
index.  It never evaluates the production campaign or constructs a
three-billion-element Lean value.

`SignedShardRun` isolates the future physical run proposition.  Given one
returned `true` and typed analytic realizations of the parsed artifacts, it
proves the canonical shard's `ShardRun`.  Thus a future CompCert/Phala chain
has a reusable one-signature-per-shard target; the remaining semantic input is
precisely the Hardy-Z/Turing realization, not the finite-RH conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21ShardArtifactFinalizer

open SparkInterval.Execution
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open PT21CanonicalSemanticCampaign

abbrev BlockArtifact := PT21ArtifactBinding.BlockArtifact
abbrev BlockRealization := PT21BlockSemanticDenotation.AnalyticRealization
abbrev BlockFiniteRunDenotation :=
  PT21BlockAnalyticDenotation.FiniteRunDenotation
abbrev BlockSourceFiniteRunDenotation :=
  PT21BlockAnalyticDenotation.SourceFiniteRunDenotation

def formatVersion : Nat := 1
def headerBytes : Nat := 24
def shardMagic : List UInt8 :=
  [0x50, 0x54, 0x32, 0x31, 0x4c, 0x53, 0x48, 0x31]

def firstBlockNat (shard : Nat) : Nat :=
  shard * blocksPerShard

def endBlockNat (shard : Nat) : Nat :=
  min PT21Ladder.sourceBlockCount (firstBlockNat shard + blocksPerShard)

def expectedBlockCount (shard : Nat) : Nat :=
  endBlockNat shard - firstBlockNat shard

def readLE (width : Nat) (raw : ByteArray) (offset : Nat) : Option Nat :=
  if offset + width ≤ raw.size then
    some ((List.range width).foldl
      (fun value index =>
        value + (raw.get! (offset + index)).toNat * 256 ^ index) 0)
  else none

def readU32LE (raw : ByteArray) (offset : Nat) : Option Nat :=
  readLE 4 raw offset

private def parseFrameAt (raw : ByteArray) (offset : Nat) :
    Option (BlockArtifact × Nat) := do
  let length ← readU32LE raw offset
  if 0 < length ∧ length ≤ PT21BlockArtifactWire.maximumArtifactBytes then
    pure ()
  else none
  let start := offset + 4
  let finish := start + length
  if finish ≤ raw.size then pure () else none
  let artifact ← PT21BlockArtifactWire.parse (raw.extract start finish)
  pure (artifact, finish)

private def parseFrames (raw : ByteArray) : Nat → Nat → Option (List BlockArtifact)
  | offset, 0 =>
      if offset = raw.size then some [] else none
  | offset, count + 1 => do
      let (artifact, finish) ← parseFrameAt raw offset
      let rest ← parseFrames raw finish count
      pure (artifact :: rest)

structure ShardArtifact where
  shard : Nat
  artifacts : List BlockArtifact

structure ShardHeader where
  shard : Nat
  count : Nat
  shard_lt : shard < PT21Ladder.sourceShardCount
  count_le : count ≤ blocksPerShard

/-- Parse only the fixed shard header.  A streaming implementation can retain
these two machine words and then consume one bounded block frame at a time. -/
def parseHeader (raw : ByteArray) : Option ShardHeader := do
  if headerBytes ≤ raw.size then pure () else none
  if raw.extract 0 8 = shardMagic.toByteArray then pure () else none
  let version ← readU32LE raw 8
  if version = formatVersion then pure () else none
  let shard ← readU32LE raw 12
  if hshard : shard < PT21Ladder.sourceShardCount then
    let count ← readU32LE raw 16
    if hcount : count ≤ blocksPerShard then
      let reserved ← readU32LE raw 20
      if reserved = 0 then pure () else none
      pure { shard, count, shard_lt := hshard, count_le := hcount }
    else none
  else none

/-- Total exact-EOF decoder for one length-framed shard envelope. -/
def parse (raw : ByteArray) : Option ShardArtifact := do
  let header ← parseHeader raw
  let artifacts ← parseFrames raw headerBytes header.count
  pure { shard := header.shard, artifacts }

/-- The fixed header and the theorem-facing full parser cannot disagree about
the shard index.  This small projection is useful to a streaming operational
producer: it can compare the requested index using only the header, while
`streamCheckBytes_sound` later supplies the existential parsed shard. -/
theorem shard_eq_of_parseHeader_parse
    {raw : ByteArray} {header : ShardHeader} {shard : ShardArtifact}
    (hheader : parseHeader raw = some header)
    (hparse : parse raw = some shard) :
    shard.shard = header.shard := by
  cases hframes : parseFrames raw headerBytes header.count with
  | none =>
      simp [parse, hheader, hframes] at hparse
  | some artifacts =>
      have hsame : ({ shard := header.shard, artifacts } : ShardArtifact) =
          shard := Option.some.inj (by
            simpa [parse, hheader, hframes] using hparse)
      exact congrArg ShardArtifact.shard hsame |>.symm

/-- Full per-block source check retained by the shard finalizer.  In addition
to the structural PT21 checks, this replays the literal scalar formulas; the
expensive rational evaluation therefore happens in the compiled computation,
not in a Lean proof. -/
def blockSourceCheck (artifact : BlockArtifact) : Bool :=
  artifact.check &&
    PT21SourceScalarDenotation.check artifact.lowerTuringWindow.input &&
    PT21SourceScalarDenotation.check artifact.upperTuringWindow.input

theorem blockSourceCheck_components {artifact : BlockArtifact}
    (hcheck : blockSourceCheck artifact = true) :
    artifact.check = true ∧
      PT21SourceScalarDenotation.check
          artifact.lowerTuringWindow.input = true ∧
      PT21SourceScalarDenotation.check
          artifact.upperTuringWindow.input = true := by
  simp only [blockSourceCheck, Bool.and_eq_true] at hcheck
  exact ⟨hcheck.1.1, hcheck.1.2, hcheck.2⟩

def checkOrderedFrom : Nat → List BlockArtifact → Bool
  | _, [] => true
  | block, artifact :: rest =>
      decide (artifact.block = block) && blockSourceCheck artifact &&
        checkOrderedFrom (block + 1) rest

namespace ShardArtifact

def IsValid (shard : ShardArtifact) : Prop :=
  shard.shard < PT21Ladder.sourceShardCount ∧
    shard.artifacts.length = expectedBlockCount shard.shard ∧
    checkOrderedFrom (firstBlockNat shard.shard) shard.artifacts = true

instance (shard : ShardArtifact) : Decidable shard.IsValid := by
  unfold IsValid
  infer_instance

def check (shard : ShardArtifact) : Bool :=
  decide shard.IsValid

@[simp] theorem check_eq_true (shard : ShardArtifact) :
    shard.check = true ↔ shard.IsValid := by
  simp [check]

end ShardArtifact

def ValidatedBytes (raw : ByteArray) : Prop :=
  ∃ shard : ShardArtifact, parse raw = some shard ∧ shard.IsValid

def checkBytes (raw : ByteArray) : Bool :=
  match parse raw with
  | none => false
  | some shard => shard.check

theorem checkBytes_sound {raw : ByteArray} (hcheck : checkBytes raw = true) :
    ValidatedBytes raw := by
  unfold checkBytes at hcheck
  cases hparse : parse raw with
  | none => simp [hparse] at hcheck
  | some shard =>
      exact ⟨shard, hparse,
        (ShardArtifact.check_eq_true shard).mp (by simpa [hparse] using hcheck)⟩

/-! ## Memory-bounded source checker

`parse` above is the convenient theorem-facing decoder: it retains the typed
artifact list so later proofs can name an arbitrary block.  The executable
finalizer must not allocate that whole list.  `checkFramesTail` performs the
same frame and block checks in a tail-recursive pass, retaining only the
current bounded block artifact and four natural-number counters. -/

private def checkFramesTail (raw : ByteArray) : Nat → Nat → Nat → Bool
  | offset, 0, _ => decide (offset = raw.size)
  | offset, count + 1, block =>
      match parseFrameAt raw offset with
      | none => false
      | some (artifact, finish) =>
          decide (artifact.block = block) && blockSourceCheck artifact &&
            checkFramesTail raw finish count (block + 1)

private theorem checkFramesTail_sound (raw : ByteArray) :
    ∀ (count offset block : Nat),
      checkFramesTail raw offset count block = true →
      ∃ artifacts,
        parseFrames raw offset count = some artifacts ∧
          artifacts.length = count ∧
          checkOrderedFrom block artifacts = true := by
  intro count
  induction count with
  | zero =>
      intro offset block hcheck
      have heof : offset = raw.size := by
        simpa [checkFramesTail] using of_decide_eq_true hcheck
      exact ⟨[], by simp [parseFrames, heof], rfl, rfl⟩
  | succ count induction =>
      intro offset block hcheck
      simp only [checkFramesTail] at hcheck
      cases hframe : parseFrameAt raw offset with
      | none => simp [hframe] at hcheck
      | some frame =>
          rcases frame with ⟨artifact, finish⟩
          simp only [hframe, Bool.and_eq_true] at hcheck
          obtain ⟨artifacts, hparse, hlength, hordered⟩ :=
            induction finish (block + 1) hcheck.2
          refine ⟨artifact :: artifacts, ?_, by simp [hlength], ?_⟩
          · simp [parseFrames, hframe, hparse]
          · simp only [checkOrderedFrom, Bool.and_eq_true]
            exact ⟨hcheck.1, hordered⟩

/-- Tail-recursive one-frame-at-a-time acceptance check.  Unlike `checkBytes`,
this definition does not construct the shard's artifact list. -/
def streamCheckBytes (raw : ByteArray) : Bool :=
  match parseHeader raw with
  | none => false
  | some header =>
      decide (header.count = expectedBlockCount header.shard) &&
        checkFramesTail raw headerBytes header.count
          (firstBlockNat header.shard)

/-- Successful streaming acceptance has exactly the same theorem-facing
meaning as successful list-decoder acceptance.  The list is constructed only
inside this proof, never by the executable `streamCheckBytes`. -/
theorem streamCheckBytes_sound {raw : ByteArray}
    (hcheck : streamCheckBytes raw = true) :
    ValidatedBytes raw := by
  unfold streamCheckBytes at hcheck
  cases hheader : parseHeader raw with
  | none => simp [hheader] at hcheck
  | some header =>
      simp only [hheader, Bool.and_eq_true] at hcheck
      have hcount : header.count = expectedBlockCount header.shard :=
        of_decide_eq_true hcheck.1
      obtain ⟨artifacts, hframes, hlength, hordered⟩ :=
        checkFramesTail_sound raw header.count headerBytes
          (firstBlockNat header.shard) hcheck.2
      let shard : ShardArtifact := { shard := header.shard, artifacts }
      refine ⟨shard, ?_, ?_⟩
      · simp [parse, hheader, hframes, shard]
      · exact ⟨header.shard_lt,
          by simpa [shard, hcount] using hlength, by simpa [shard] using hordered⟩

theorem checkOrderedFrom_get :
    ∀ (first : Nat) (artifacts : List BlockArtifact),
      checkOrderedFrom first artifacts = true →
      ∀ j : Fin artifacts.length,
        (artifacts.get j).block = first + j.val ∧
          blockSourceCheck (artifacts.get j) = true := by
  intro first artifacts
  induction artifacts generalizing first with
  | nil =>
      intro _ j
      exact Fin.elim0 j
  | cons artifact rest induction =>
      intro hcheck j
      simp only [checkOrderedFrom, Bool.and_eq_true] at hcheck
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [List.get_cons_zero]
        simp only [Fin.val_zero, Nat.add_zero]
        exact ⟨of_decide_eq_true hcheck.1.1, hcheck.1.2⟩
      · have htail := induction (first + 1) hcheck.2 j
        constructor
        · change (rest.get j).block = first + (j.val + 1)
          rw [htail.1]
          omega
        · change blockSourceCheck (rest.get j) = true
          exact htail.2

/-- Exact block lookup in an accepted consecutive shard. -/
theorem artifact_for_block
    (shard : ShardArtifact) (hvalid : shard.IsValid)
    (block : Nat)
    (hblock : firstBlockNat shard.shard ≤ block ∧
      block < endBlockNat shard.shard) :
    ∃ artifact ∈ shard.artifacts,
      artifact.block = block ∧ artifact.check = true := by
  let offset := block - firstBlockNat shard.shard
  have hoffset : offset < shard.artifacts.length := by
    rw [hvalid.2.1]
    unfold expectedBlockCount offset
    omega
  let j : Fin shard.artifacts.length := ⟨offset, hoffset⟩
  have hget := checkOrderedFrom_get (firstBlockNat shard.shard)
    shard.artifacts hvalid.2.2 j
  refine ⟨shard.artifacts.get j, List.get_mem shard.artifacts j, ?_,
    (blockSourceCheck_components hget.2).1⟩
  rw [hget.1]
  dsimp [j, offset]
  omega

/-- The non-finite semantic data associated with every parsed block.  This is
kept separate from `ShardArtifact.IsValid`: the Boolean finalizer does not and
cannot infer real-function enclosure or analytic Turing theorems from JSON
syntax. -/
structure AnalyticRealization (shard : ShardArtifact) : Type where
  block : ∀ artifact ∈ shard.artifacts, BlockRealization artifact

/-- Source-shaped per-block denotations for one shard.  Unlike
`AnalyticRealization`, these fields contain no final one-sided count theorem;
that theorem is derived uniformly from the shared counting bridge. -/
structure FiniteRunDenotation
    (shard : ShardArtifact) (theta : ℝ → ℝ) : Type where
  block : ∀ artifact ∈ shard.artifacts,
    BlockFiniteRunDenotation artifact theta

/-- What remains per accepted shard after the executable scalar replay has
been incorporated: the evaluator's endpoint intervals denote genuine Hardy
Z values.  No scalar realization or endpoint-count conclusion is stored. -/
structure EndpointEvaluatorDenotation (shard : ShardArtifact) : Type where
  block : ∀ artifact ∈ shard.artifacts,
    artifact.EndpointRealization
      PT21BlockAnalyticDenotation.rotatedZetaRe

/-- Every artifact retained by an accepted consecutive shard has passed its
own complete block checker. -/
theorem artifact_check_of_mem
    (shard : ShardArtifact) (hvalid : shard.IsValid)
    (artifact : BlockArtifact) (hartifact : artifact ∈ shard.artifacts) :
    artifact.check = true := by
  obtain ⟨j, hget⟩ := List.get_of_mem hartifact
  have hchecked := (checkOrderedFrom_get (firstBlockNat shard.shard)
    shard.artifacts hvalid.2.2 j).2
  exact (blockSourceCheck_components (by simpa only [hget] using hchecked)).1

/-- Scalar replay acceptance is a consequence of shard validity, not a
theorem-valued field supplied by a receipt. -/
theorem artifact_scalar_checks_of_mem
    (shard : ShardArtifact) (hvalid : shard.IsValid)
    (artifact : BlockArtifact) (hartifact : artifact ∈ shard.artifacts) :
    PT21SourceScalarDenotation.check
          artifact.lowerTuringWindow.input = true ∧
      PT21SourceScalarDenotation.check
          artifact.upperTuringWindow.input = true := by
  obtain ⟨j, hget⟩ := List.get_of_mem hartifact
  have hchecked := (checkOrderedFrom_get (firstBlockNat shard.shard)
    shard.artifacts hvalid.2.2 j).2
  exact (blockSourceCheck_components (by
    simpa only [hget] using hchecked)).2

/-- The strengthened source checker plus one global phase theorem converts
endpoint evaluator meaning into the complete finite shard denotation. -/
def EndpointEvaluatorDenotation.toFiniteRunDenotation
    {shard : ShardArtifact} {theta : ℝ → ℝ}
    (run : EndpointEvaluatorDenotation shard) (hvalid : shard.IsValid)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta) :
    FiniteRunDenotation shard theta where
  block := fun artifact hartifact =>
    let scalarChecks := artifact_scalar_checks_of_mem
      shard hvalid artifact hartifact
    let sourceRun : BlockSourceFiniteRunDenotation artifact := {
      endpoints := run.block artifact hartifact
      lowerScalarCheck := scalarChecks.1
      upperScalarCheck := scalarChecks.2
    }
    sourceRun.toFiniteRunDenotation
      (artifact_check_of_mem shard hvalid artifact hartifact) phase

/-- One global positive-count law converts all source-shaped block
denotations in a shard to the legacy fully analytic realization interface. -/
def FiniteRunDenotation.toAnalyticRealization
    {shard : ShardArtifact} {theta S : ℝ → ℝ}
    (run : FiniteRunDenotation shard theta) (hvalid : shard.IsValid)
    (bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    AnalyticRealization shard where
  block := fun artifact hartifact =>
    (run.block artifact hartifact).toAnalyticRealization
      (artifact_check_of_mem shard hvalid artifact hartifact) bridge

/-- A checked consecutive shard and per-block analytic realizations prove
every `BlockCriticalLine` proposition in the shard's natural interval. -/
theorem blockCriticalLine_of_checkedShard
    (shard : ShardArtifact) (hvalid : shard.IsValid)
    (realization : AnalyticRealization shard)
    (block : Nat)
    (hblock : firstBlockNat shard.shard ≤ block ∧
      block < endBlockNat shard.shard) :
    PT21Ladder.BlockCriticalLine block := by
  obtain ⟨artifact, hartifact, hblockEq, hcheck⟩ :=
    artifact_for_block shard hvalid block hblock
  have hclaim := PT21BlockSemanticDenotation.blockCriticalLine
    artifact hcheck (realization.block artifact hartifact)
  simpa only [hblockEq] using hclaim

/-- Source-shaped finite denotations plus one reusable analytic counting law
prove every block in an accepted shard. -/
theorem blockCriticalLine_of_checkedShardFiniteRun
    {theta S : ℝ → ℝ}
    (shard : ShardArtifact) (hvalid : shard.IsValid)
    (run : FiniteRunDenotation shard theta)
    (bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S)
    (block : Nat)
    (hblock : firstBlockNat shard.shard ≤ block ∧
      block < endBlockNat shard.shard) :
    PT21Ladder.BlockCriticalLine block :=
  blockCriticalLine_of_checkedShard shard hvalid
    (run.toAnalyticRealization hvalid bridge) block hblock

/-! ## Deterministic shard finalizer -/

def checkerId : String :=
  "sparkinterval.zeta.pt21.shard-artifacts.length-framed-source-scalars-v2"

def resultBytes : ByteArray := "true".toUTF8

def Accepts (inputBytes outputBytes : ByteArray) : Prop :=
  outputBytes = resultBytes ∧ ValidatedBytes inputBytes

def nativeChecker : NativeCheckerSemantics where
  checkerId := checkerId
  accepts := Accepts

def program : Program where
  contractId := checkerId
  run := fun inputBytes =>
    if streamCheckBytes inputBytes then .returned resultBytes else .rejected 1

theorem program_refines : RefinesNativeChecker program nativeChecker := by
  constructor
  · rfl
  · intro inputBytes outputBytes hreturned
    simp only [Program.successBehavior, program] at hreturned
    split at hreturned
    · rename_i hcheck
      cases hreturned
      exact ⟨rfl, streamCheckBytes_sound hcheck⟩
    · contradiction

def certificate : Certificate nativeChecker := ⟨program, program_refines⟩

/-! ## One signed run per canonical shard -/

/-- Exact future signed-run payload for canonical shard `i`.

`returned` is the sole field intended to come from the CompCert/ELF/Phala
execution chain.  The other fields are source-denotation theorems: the parsed
header is the intended shard, and the parsed analytic artifacts realize the
genuine Hardy-Z/Turing semantics. -/
structure SignedShardRun (i : Fin PT21Ladder.sourceShardCount) : Type where
  inputBytes : ByteArray
  returned : program.run inputBytes = .returned resultBytes
  shardIndex : ∀ shard, parse inputBytes = some shard → shard.shard = i.val
  realization : ∀ shard, parse inputBytes = some shard → AnalyticRealization shard

namespace SignedShardRun

theorem shardRun {i : Fin PT21Ladder.sourceShardCount}
    (run : SignedShardRun i) :
    PT21CanonicalSemanticCampaign.ShardRun i := by
  have haccepted := (certificate.accepts run.returned).2
  obtain ⟨shard, hparse, hvalid⟩ := haccepted
  have hindex := run.shardIndex shard hparse
  have hrealization := run.realization shard hparse
  intro block howns
  apply blockCriticalLine_of_checkedShard shard hvalid hrealization block
  simpa [PT21CanonicalSemanticCampaign.Owns,
    PT21CanonicalSemanticCampaign.firstBlock,
    PT21CanonicalSemanticCampaign.endBlock,
    firstBlockNat, endBlockNat, hindex] using howns

end SignedShardRun

/-! ## Source-shaped signed shard route -/

/-- Exact physical shard run paired only with finite source denotations.
The global Riemann--von Mangoldt/Trudgian law is intentionally not duplicated
in every shard. -/
structure SignedFiniteShardRun
    (i : Fin PT21Ladder.sourceShardCount) (theta : ℝ → ℝ) : Type where
  inputBytes : ByteArray
  returned : program.run inputBytes = .returned resultBytes
  shardIndex : ∀ shard, parse inputBytes = some shard → shard.shard = i.val
  denotation : ∀ shard, parse inputBytes = some shard →
    FiniteRunDenotation shard theta

namespace SignedFiniteShardRun

theorem shardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta S : ℝ → ℝ}
    (run : SignedFiniteShardRun i theta)
    (bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i := by
  have haccepted := (certificate.accepts run.returned).2
  obtain ⟨shard, hparse, hvalid⟩ := haccepted
  have hindex := run.shardIndex shard hparse
  have hdenotation := run.denotation shard hparse
  intro block howns
  apply blockCriticalLine_of_checkedShardFiniteRun
    shard hvalid hdenotation bridge block
  simpa [PT21CanonicalSemanticCampaign.Owns,
    PT21CanonicalSemanticCampaign.firstBlock,
    PT21CanonicalSemanticCampaign.endBlock,
    firstBlockNat, endBlockNat, hindex] using howns

end SignedFiniteShardRun

/-- Complete source-scale campaign with exactly 2,830 independently signed
shard runs.  No artifact list is assembled across shard boundaries. -/
structure SignedArtifactCampaign : Type where
  prefixRun : PT21CanonicalSemanticCampaign.PrefixRun
  shard : ∀ i : Fin PT21Ladder.sourceShardCount, SignedShardRun i

theorem toSignedCampaign (campaign : SignedArtifactCampaign) :
    PT21CanonicalSemanticCampaign.SignedCampaign := {
  prefixRun := campaign.prefixRun
  shardRun := fun i => (campaign.shard i).shardRun
}

theorem registeredSourceClaim (campaign : SignedArtifactCampaign) :
    SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics.SourceClaim :=
  PT21CanonicalSemanticCampaign.registeredSourceClaim_of_signedCampaign
    (toSignedCampaign campaign)

/-- Complete source-scale campaign whose per-shard fields are only physical
finalizer success and finite endpoint/scalar denotations. -/
structure SignedFiniteArtifactCampaign : Type where
  theta : ℝ → ℝ
  S : ℝ → ℝ
  bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S
  prefixRun : PT21CanonicalSemanticCampaign.PrefixRun
  shard : ∀ i : Fin PT21Ladder.sourceShardCount,
    SignedFiniteShardRun i theta

theorem SignedFiniteArtifactCampaign.toSignedCampaign
    (campaign : SignedFiniteArtifactCampaign) :
    PT21CanonicalSemanticCampaign.SignedCampaign := {
  prefixRun := campaign.prefixRun
  shardRun := fun i => (campaign.shard i).shardRun campaign.bridge
}

theorem registeredSourceClaim_of_finiteCampaign
    (campaign : SignedFiniteArtifactCampaign) :
    SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics.SourceClaim :=
  PT21CanonicalSemanticCampaign.registeredSourceClaim_of_signedCampaign
    campaign.toSignedCampaign

end SparkInterval.Zeta.PT21ShardArtifactFinalizer

end
