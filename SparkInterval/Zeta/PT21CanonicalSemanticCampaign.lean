/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics
import SparkInterval.Zeta.PT21LadderGeometry
import SparkInterval.Zeta.PT21LadderSemantics

/-!
# Canonical source-scale semantic sharding for PT21

The PT21 ladder fixes `2,966,443,783` consecutive source blocks and the
production scheduler fixes `2^20` blocks per shard.  This module turns those
constants into an indexed, gap-free semantic campaign without constructing a
three-billion-element list.

Only the two results that genuinely require external computation remain as
propositions:

* the public prefix below `10^10`; and
* one semantic result for each of the `2,830` canonical shards.

The shard proposition is deliberately the exact per-block semantic result,
not merely an arithmetic ladder summary.  The existing compiled artifact
checker still needs a source-program proof connecting accepted PT21 artifacts
and their Hardy-Z/Turing realizations to this proposition.  This file neither
asserts that missing proof nor hides it in a digest assumption.

No receipt, generated trace, production artifact, axiom, `sorry`, or
`native_decide` occurs here.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21CanonicalSemanticCampaign

open SparkInterval.Zeta.PT21Ladder

/-- Literal production capacity of one PT21 shard. -/
def blocksPerShard : Nat := 1_048_576

theorem blocksPerShard_eq_geometry :
    blocksPerShard =
      PT21Ladder.blocksPerUnit * PT21Ladder.unitsPerShard := by
  norm_num [blocksPerShard, PT21Ladder.blocksPerUnit,
    PT21Ladder.unitsPerShard]

/-- First source block owned by canonical shard `i`. -/
def firstBlock (i : Fin PT21Ladder.sourceShardCount) : Nat :=
  i.val * blocksPerShard

/-- Exclusive endpoint of canonical shard `i`, clipped at the exact source
block count. -/
def endBlock (i : Fin PT21Ladder.sourceShardCount) : Nat :=
  min PT21Ladder.sourceBlockCount (firstBlock i + blocksPerShard)

/-- Exact half-open ownership relation for the static scheduler. -/
def Owns (i : Fin PT21Ladder.sourceShardCount) (block : Nat) : Prop :=
  firstBlock i ≤ block ∧ block < endBlock i

theorem blocksPerShard_pos : 0 < blocksPerShard := by
  norm_num [blocksPerShard]

theorem sourceBlockCount_le_capacity :
    PT21Ladder.sourceBlockCount ≤
      PT21Ladder.sourceShardCount * blocksPerShard := by
  norm_num [PT21Ladder.sourceBlockCount, PT21Ladder.sourceShardCount,
    blocksPerShard]

/-- Every source block belongs to its quotient shard.  The proof is symbolic
in the block index and does not enumerate the production interval. -/
theorem exists_owner (block : Nat)
    (hblock : block < PT21Ladder.sourceBlockCount) :
    ∃ i : Fin PT21Ladder.sourceShardCount, Owns i block := by
  let quotient := block / blocksPerShard
  have hquotient : quotient < PT21Ladder.sourceShardCount := by
    apply Nat.div_lt_of_lt_mul
    exact hblock.trans_le sourceBlockCount_le_capacity
  let i : Fin PT21Ladder.sourceShardCount := ⟨quotient, hquotient⟩
  refine ⟨i, ?_, ?_⟩
  · change quotient * blocksPerShard ≤ block
    exact Nat.div_mul_le_self block blocksPerShard
  · change block < min PT21Ladder.sourceBlockCount
        (quotient * blocksPerShard + blocksPerShard)
    apply lt_min hblock
    have hmod := Nat.mod_lt block blocksPerShard_pos
    have hdecompose :
        block % blocksPerShard + blocksPerShard * quotient = block := by
      simpa [quotient] using Nat.mod_add_div block blocksPerShard
    have hcomm :
        blocksPerShard * quotient = quotient * blocksPerShard :=
      Nat.mul_comm _ _
    omega

/-- Distinct canonical shards cannot own the same block. -/
theorem owner_unique {left right : Fin PT21Ladder.sourceShardCount}
    {block : Nat} (hleft : Owns left block) (hright : Owns right block) :
    left = right := by
  apply Fin.ext
  have hcapacity := blocksPerShard_pos
  unfold Owns firstBlock endBlock at hleft hright
  have hleftUpper : block < (left.val + 1) * blocksPerShard := by
    have := hleft.2.trans_le (min_le_right _ _)
    change block < left.val * blocksPerShard + blocksPerShard at this
    simpa [Nat.add_mul] using this
  have hrightUpper : block < (right.val + 1) * blocksPerShard := by
    have := hright.2.trans_le (min_le_right _ _)
    change block < right.val * blocksPerShard + blocksPerShard at this
    simpa [Nat.add_mul] using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (left.val + 1) * blocksPerShard ≤
        right.val * blocksPerShard := by
      exact Nat.mul_le_mul_right blocksPerShard (Nat.succ_le_iff.mpr hlt)
    exact (not_lt_of_ge (hstep.trans hright.1)) hleftUpper
  · have hstep : (right.val + 1) * blocksPerShard ≤
        left.val * blocksPerShard := by
      exact Nat.mul_le_mul_right blocksPerShard (Nat.succ_le_iff.mpr hgt)
    exact (not_lt_of_ge (hstep.trans hleft.1)) hrightUpper

/-- The independently computed prefix result required by the exact source
campaign. -/
abbrev PrefixRun : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    0 < s.im → s.im ≤ ((PT21Ladder.sourceLower : Nat) : ℝ) →
      s.re = (1 : ℝ) / 2

/-- Exact semantic output required from one canonical source-scale shard. -/
def ShardRun (i : Fin PT21Ladder.sourceShardCount) : Prop :=
  ∀ block : Nat, Owns i block → PT21Ladder.BlockCriticalLine block

/-- The complete static PT21 campaign.  Only its indexed external run
propositions are uninhabited here. -/
structure SignedCampaign : Prop where
  prefixRun : PrefixRun
  shardRun : ∀ i : Fin PT21Ladder.sourceShardCount, ShardRun i

/-- Gap-free canonical shard results supply every one of the exact source
block propositions expected by the semantic ladder. -/
theorem blockClaims_of_signedCampaign (campaign : SignedCampaign) :
    ∀ block : Nat, block < PT21Ladder.sourceBlockCount →
      PT21Ladder.BlockCriticalLine block := by
  intro block hblock
  obtain ⟨i, hi⟩ := exists_owner block hblock
  exact campaign.shardRun i block hi

/-- Exact source proposition from the canonical source-scale campaign. -/
theorem sourceClaim_of_signedCampaign (campaign : SignedCampaign) :
    PT21Ladder.SourceClaim :=
  PT21Ladder.sourceClaim_of_ladder campaign.prefixRun
    (blockClaims_of_signedCampaign campaign)

/-- The ladder proposition is definitionally the source proposition consumed
by the registered ternary-Goldbach atom. -/
theorem sourceClaim_iff_registeredSourceClaim :
    PT21Ladder.SourceClaim ↔
      SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics.SourceClaim := by
  rfl

/-- Declaration-shaped registered source result from the canonical sharded
campaign. -/
theorem registeredSourceClaim_of_signedCampaign
    (campaign : SignedCampaign) :
    SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics.SourceClaim :=
  sourceClaim_iff_registeredSourceClaim.mp
    (sourceClaim_of_signedCampaign campaign)

end SparkInterval.Zeta.PT21CanonicalSemanticCampaign

end
