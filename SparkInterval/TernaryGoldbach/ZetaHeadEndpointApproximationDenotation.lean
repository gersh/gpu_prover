/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadEnrichedEvaluatorDenotation
import SparkInterval.Zeta.PT21EndpointApproximationDenotation

/-!
# Approximation-ball endpoint denotation for the Platt head

The finite endpoint evaluator does not compute Mathlib's `riemannZeta` by
definitional reduction.  It computes a finite expression and widens the
result by an analytic remainder.  This module makes that split explicit for
the enriched atom02 source:

* `EndpointApproximationSourceDenotation` is the source/compiler theorem.  It
  says that every interval used by an accepted result contains the complete
  approximation ball at the exact requested ordinate.
* `AnalyticBridge` is one reusable analytic theorem identifying that ball
  with the genuine rotated zeta value.
* `toEndpointSourceDenotation` composes them, by ordinary Lean reasoning, into
  the endpoint theorem consumed by the causal evaluator.

The fixed 22,491-row head is partitioned into 176 consecutive shards of at
most 128 rows.  `ShardedEndpointApproximationSourceDenotation` lets the finite
source refinement be supplied one shard at a time; its composition theorem
does not evaluate any table row or endpoint primitive.

No receipt, fixture, transform, or endpoint value is evaluated here.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadEndpointApproximationDenotation

open SparkInterval.Certificate
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadEnrichedEvaluatorDenotation
open ZetaHeadFiniteEvaluatorAdapter
open ZetaHeadOperationalProducerDenotation
open ZetaHeadUpperTuringSourceDenotation

/-- The exact finite expression and analytic radius used by the endpoint
implementation.  This is shared with the PT21 block route so a future common
Riemann--Siegel evaluator can reuse the same source denotation. -/
abbrev Approximation :=
  PT21EndpointApproximationDenotation.Approximation

/-- The analytic theorem owed once by the chosen approximation formula.  It
contains no artifact, output bytes, run result, or source interval. -/
structure AnalyticBridge (approximation : Approximation) : Prop where
  error_nonneg : ∀ t, 0 ≤ approximation.error t
  rotatedZeta_remainder : ∀ t,
    |rotatedZetaRe t - approximation.value t| ≤ approximation.error t

/-- A decoded rational interval contains both ends of the complete
approximation ball at one exact rational ordinate. -/
def EnclosesApproximationAt (interval : RatInterval)
    (approximation : Approximation) (ordinate : ℚ) : Prop :=
  interval.ContainsReal
      (approximation.value (ordinate : ℝ) -
        approximation.error (ordinate : ℝ)) ∧
    interval.ContainsReal
      (approximation.value (ordinate : ℝ) +
        approximation.error (ordinate : ℝ))

/-- Convexity of a rational interval transports approximation-ball
containment to the genuine rotated zeta value. -/
theorem EnclosesApproximationAt.containsRotatedZeta
    {interval : RatInterval} {approximation : Approximation}
    {ordinate : ℚ}
    (finite : EnclosesApproximationAt interval approximation ordinate)
    (analytic : AnalyticBridge approximation) :
    interval.ContainsReal (rotatedZetaRe (ordinate : ℝ)) := by
  rcases finite with ⟨hlower, hupper⟩
  rcases abs_le.mp (analytic.rotatedZeta_remainder (ordinate : ℝ)) with
    ⟨htargetLower, htargetUpper⟩
  constructor
  · exact hlower.1.trans (by linarith)
  · exact (by linarith :
        rotatedZetaRe (ordinate : ℝ) ≤
          approximation.value (ordinate : ℝ) +
            approximation.error (ordinate : ℝ))
      |>.trans hupper.2

/-- Finite approximation-ball meaning of the exact 44,982 fixed-table
endpoint requests. -/
structure EndpointTableApproximationDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (approximation : Approximation) : Prop where
  lower : ∀ index,
    EnclosesApproximationAt
      (primitive (table.entries index).toCell.lower) approximation
      (table.entries index).toCell.lower
  upper : ∀ index,
    EnclosesApproximationAt
      (primitive (table.entries index).toCell.upper) approximation
      (table.entries index).toCell.upper

/-- Finite approximation-ball meaning of the right-flank endpoints in one
accepted enriched result. -/
structure FlankApproximationDenotation
    (primitive : EndpointPrimitive) (result : Result)
    (approximation : Approximation) : Prop where
  encloses : ∀ index,
    EnclosesApproximationAt
        (result.flank.family.entries index).lowerValue approximation
        (result.flank.family.entries index).lower ∧
      EnclosesApproximationAt
        (result.flank.family.entries index).upperValue approximation
        (result.flank.family.entries index).upper

/-- Complete finite endpoint theorem for every successful output of the exact
generator.  It is a universal source theorem, not evidence chosen by a run. -/
structure EndpointApproximationSourceDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator)
    (approximation : Approximation) : Prop where
  produced : ∀ {result : Result},
    generate () = some result →
    result.FiniteAccepted table primitive →
    EndpointTableApproximationDenotation table primitive approximation ∧
      FlankApproximationDenotation primitive result approximation

namespace EndpointApproximationSourceDenotation

/-- Finite source containment plus the reusable analytic remainder gives the
exact endpoint denotation expected by the causal evaluator. -/
theorem toEndpointSourceDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {generate : Generator}
    {approximation : Approximation}
    (finite : EndpointApproximationSourceDenotation table primitive generate
      approximation)
    (analytic : AnalyticBridge approximation) :
    EndpointSourceDenotation table primitive generate where
  produced := by
    intro result hgenerate haccepted
    rcases finite.produced hgenerate haccepted with ⟨head, flank⟩
    refine {
      head := ⟨fun index ↦
          EnclosesApproximationAt.containsRotatedZeta
            (head.lower index) analytic,
        fun index ↦ EnclosesApproximationAt.containsRotatedZeta
          (head.upper index) analytic⟩
      flank := ?_
    }
    constructor
    intro index
    rw [RationalBracket.EnclosesEndpoints,
      ← ZetaHeadOperationalProducerDenotation.rotatedZetaRe_eq_hardyZ]
    exact ⟨EnclosesApproximationAt.containsRotatedZeta
        (flank.encloses index).1 analytic,
      EnclosesApproximationAt.containsRotatedZeta
        (flank.encloses index).2 analytic⟩

end EndpointApproximationSourceDenotation

/-! ## Fixed contiguous source shards -/

/-- Maximum number of head rows computed by one canonical shard. -/
def headShardRows : Nat := 128

/-- Exact number of canonical shards covering 22,491 rows. -/
def headShardCount : Nat := 176

@[simp] theorem headShardRows_eq : headShardRows = 128 := rfl

@[simp] theorem headShardCount_eq : headShardCount = 176 := rfl

/-- Canonical contiguous shard containing one fixed-table row. -/
def headShardOfIndex
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    Fin headShardCount :=
  ⟨index.val / headShardRows, by
    rw [Nat.div_lt_iff_lt_mul (by norm_num [headShardRows])]
    exact index.isLt.trans (by
      norm_num [headShardCount, headShardRows,
        ZetaHeadSourceSemantics.sourceCount])⟩

/-- One source shard's finite approximation-ball theorem.  The equality
premise pins membership to the canonical `index / 128` partition. -/
structure HeadShardDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator)
    (approximation : Approximation)
    (shard : Fin headShardCount) : Prop where
  produced : ∀ {result : Result},
    generate () = some result →
    result.FiniteAccepted table primitive →
    ∀ index, headShardOfIndex index = shard →
      EnclosesApproximationAt
          (primitive (table.entries index).toCell.lower) approximation
          (table.entries index).toCell.lower ∧
        EnclosesApproximationAt
          (primitive (table.entries index).toCell.upper) approximation
          (table.entries index).toCell.upper

/-- Right-flank source theorem kept separate from the 176 independent head
shards.  Its size depends on the checked upper-Turing result. -/
structure FlankSourceDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator)
    (approximation : Approximation) : Prop where
  produced : ∀ {result : Result},
    generate () = some result →
    result.FiniteAccepted table primitive →
    FlankApproximationDenotation primitive result approximation

/-- Shardable finite endpoint contract.  Each head shard may be refined and
compiled independently; the small right flank is a separate source theorem.
No accepted run or signature is stored in this structure. -/
structure ShardedEndpointApproximationSourceDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator)
    (approximation : Approximation) : Prop where
  head : ∀ shard : Fin headShardCount,
    HeadShardDenotation table primitive generate approximation shard
  flank : FlankSourceDenotation table primitive generate approximation

namespace ShardedEndpointApproximationSourceDenotation

/-- The 176 source shards assemble symbolically to the complete finite
endpoint theorem. -/
theorem toEndpointApproximationSourceDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {generate : Generator}
    {approximation : Approximation}
    (sharded : ShardedEndpointApproximationSourceDenotation table primitive
      generate approximation) :
    EndpointApproximationSourceDenotation table primitive generate
      approximation where
  produced := by
    intro result hgenerate haccepted
    refine ⟨⟨?_, ?_⟩, sharded.flank.produced hgenerate haccepted⟩
    · intro index
      exact (sharded.head (headShardOfIndex index)).produced hgenerate
        haccepted index rfl |>.1
    · intro index
      exact (sharded.head (headShardOfIndex index)).produced hgenerate
        haccepted index rfl |>.2

/-- Direct composition of shard-local finite source proofs with the global
analytic remainder. -/
theorem toEndpointSourceDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {generate : Generator}
    {approximation : Approximation}
    (sharded : ShardedEndpointApproximationSourceDenotation table primitive
      generate approximation)
    (analytic : AnalyticBridge approximation) :
    EndpointSourceDenotation table primitive generate :=
  sharded.toEndpointApproximationSourceDenotation
    |>.toEndpointSourceDenotation analytic

end ShardedEndpointApproximationSourceDenotation

/-! ## Static causal source package -/

/-- Preferred endpoint package for a concrete finite evaluator.  The large
finite source proof is shard-local; the two remaining analytic components are
global reusable theorems. -/
structure ApproximationScopedStatic
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Generator
  primitive : EndpointPrimitive
  approximation : Approximation
  finite : ShardedEndpointApproximationSourceDenotation table primitive
    generate approximation
  analytic : AnalyticBridge approximation
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace ApproximationScopedStatic

/-- Forget only the approximation split, retaining the exact generator and
endpoint primitive. -/
def toSourceScoped
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : ApproximationScopedStatic table) :
    SourceScopedStatic table where
  generate := source.generate
  primitive := source.primitive
  endpoints := source.finite.toEndpointSourceDenotation source.analytic
  theta := source.theta
  S := source.S
  phase := source.phase
  counting := source.counting

/-- Exact deterministic source program consumed by the existing
CompCert/ELF/attestation chain. -/
def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : ApproximationScopedStatic table) :
    SourceProgram table expectedCommitment :=
  source.toSourceScoped.sourceProgram

end ApproximationScopedStatic

end SparkInterval.TernaryGoldbach.ZetaHeadEndpointApproximationDenotation

end
