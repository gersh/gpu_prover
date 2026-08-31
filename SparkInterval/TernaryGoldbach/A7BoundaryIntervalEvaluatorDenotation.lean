/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDisk
import SparkInterval.TernaryGoldbach.A7BoundaryCertificate

/-!
# Direct interval-evaluator denotation for the A.7 boundary certificate

The retained seven-field A.7 transcript stores only a lower bound for
`‖riemannZeta s‖` and an upper bound for `‖rawG s‖²`.  Those fields are not
enough to replay the interval evaluation.  This file specifies the richer,
shardable output required from a replacement evaluator.

There are deliberately two independent proof layers.

* `AnalyticBridge` proves that a finite formula approximates Mathlib's
  `riemannZeta` and `rawG` on each leaf.  It is a static theorem about the
  chosen Euler--Maclaurin/reflection formula.
* `SourceDenotation` proves that every output of the deterministic finite
  evaluator encloses that formula.  This is the source/CompCert refinement
  obligation for the executable that has not yet been supplied.

The executable checker sees only rational data.  Its zeta test uses a
checked lower bound for the norm of the zeta-disk centre.  Its `rawG` test
uses a checked upper bound for the norm of the *directly evaluated rawG-disk
centre*.  In particular, it never replaces a correlated zeta/derivative
evaluation with independent component brackets.

No retained row, receipt, or production evaluator is executed here.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorDenotation

open Complex
open SparkInterval.Certified
open A7BoundaryCertificate
open A7BoundarySourceSemantics

/-! ## Finite formula and its analytic remainder -/

/-- The exact finite expressions evaluated on one dyadic boundary leaf,
together with rational uniform error budgets.  Only the two rational error
functions occur in the executable checker; the complex-valued functions are
the mathematical denotation of the implementation. -/
structure Approximation where
  zeta : DyadicLeaf → ℂ → ℂ
  rawG : DyadicLeaf → ℂ → ℂ
  zetaError : DyadicLeaf → ℚ
  rawGError : DyadicLeaf → ℚ

/-- Static analytic theorem connecting the chosen finite formula to
Mathlib's functions.  This contains no run, bytes, signature, or output
witness. -/
structure AnalyticBridge (approximation : Approximation) : Prop where
  zetaError_nonneg : ∀ leaf, 0 ≤ approximation.zetaError leaf
  rawGError_nonneg : ∀ leaf, 0 ≤ approximation.rawGError leaf
  zeta_remainder : ∀ leaf s, leaf.InputContains s →
    ‖riemannZeta s - approximation.zeta leaf s‖ ≤
      (approximation.zetaError leaf : ℝ)
  rawG_remainder : ∀ leaf s, leaf.InputContains s →
    ‖A7BoundarySourceSemantics.rawG s - approximation.rawG leaf s‖ ≤
      (approximation.rawGError leaf : ℝ)

/-- Certificate-scoped analytic theorem.  This is the operationally precise
interface: signed shards and `AnalyticRealization` use only leaves literally
stored in the checked certificate.  Quantifying over arbitrary malformed
`DyadicLeaf` values would incorrectly require an Euler--Maclaurin formula to
work outside either of its half-plane regimes. -/
structure CertificateAnalyticBridge (certificate : Certificate)
    (approximation : Approximation) : Prop where
  zetaError_nonneg : ∀ leaf, leaf ∈ certificate.leaves →
    0 ≤ approximation.zetaError leaf
  rawGError_nonneg : ∀ leaf, leaf ∈ certificate.leaves →
    0 ≤ approximation.rawGError leaf
  zeta_remainder : ∀ leaf, leaf ∈ certificate.leaves →
    ∀ s, leaf.InputContains s →
      ‖riemannZeta s - approximation.zeta leaf s‖ ≤
        (approximation.zetaError leaf : ℝ)
  rawG_remainder : ∀ leaf, leaf ∈ certificate.leaves →
    ∀ s, leaf.InputContains s →
      ‖A7BoundarySourceSemantics.rawG s - approximation.rawG leaf s‖ ≤
        (approximation.rawGError leaf : ℝ)

namespace AnalyticBridge

/-- Every global bridge restricts to a checked certificate. -/
def onCertificate {approximation : Approximation}
    (analytic : AnalyticBridge approximation) (certificate : Certificate) :
    CertificateAnalyticBridge certificate approximation where
  zetaError_nonneg := fun leaf _ => analytic.zetaError_nonneg leaf
  rawGError_nonneg := fun leaf _ => analytic.rawGError_nonneg leaf
  zeta_remainder := fun leaf _ s hs => analytic.zeta_remainder leaf s hs
  rawG_remainder := fun leaf _ s hs => analytic.rawG_remainder leaf s hs

end AnalyticBridge

/-! ## Exact rational output record -/

/-- Stable identity of a retained dyadic leaf.  Bounds are taken from the
pinned certificate rather than duplicated in the evaluator output. -/
structure LeafKey where
  edgeId : ℕ
  depth : ℕ
  index : ℕ
  deriving Repr, DecidableEq, BEq

namespace LeafKey

def ofLeaf (leaf : DyadicLeaf) : LeafKey :=
  ⟨leaf.edgeId, leaf.depth, leaf.index⟩

end LeafKey

/-- One rich evaluator output row.  `zetaDisk` encloses the finite zeta
formula and `rawGDisk` encloses the finite *correlated rawG formula* over the
whole leaf.  The two norm witnesses avoid square roots in the checker. -/
structure LeafWitness where
  key : LeafKey
  zetaDisk : ComplexDisk
  zetaCenterNormLower : ℚ
  rawGDisk : ComplexDisk
  rawGCenterNormUpper : ℚ
  deriving Repr, DecidableEq, BEq

namespace LeafWitness

/-- Exact rational acceptance predicate for one output row. -/
def Accepted (approximation : Approximation) (leaf : DyadicLeaf)
    (witness : LeafWitness) : Prop :=
  witness.key = LeafKey.ofLeaf leaf ∧
    0 ≤ approximation.zetaError leaf ∧
    0 ≤ approximation.rawGError leaf ∧
    0 ≤ witness.zetaDisk.radius ∧
    0 ≤ witness.rawGDisk.radius ∧
    0 ≤ witness.zetaCenterNormLower ∧
    witness.zetaCenterNormLower ^ 2 ≤
      witness.zetaDisk.centerNormSq ∧
    0 ≤ witness.rawGCenterNormUpper ∧
    witness.rawGDisk.centerNormSq ≤
      witness.rawGCenterNormUpper ^ 2 ∧
    leaf.zetaAbsLower + witness.zetaDisk.radius +
        approximation.zetaError leaf ≤ witness.zetaCenterNormLower ∧
    (witness.rawGCenterNormUpper + witness.rawGDisk.radius +
        approximation.rawGError leaf) ^ 2 ≤ leaf.normSqUpper

instance instDecidableAccepted (approximation : Approximation)
    (leaf : DyadicLeaf) (witness : LeafWitness) :
    Decidable (witness.Accepted approximation leaf) := by
  unfold Accepted
  infer_instance

/-- Executable exact checker for a decoded row. -/
def check (approximation : Approximation) (leaf : DyadicLeaf)
    (witness : LeafWitness) : Bool :=
  decide (witness.Accepted approximation leaf)

theorem check_sound {approximation : Approximation} {leaf : DyadicLeaf}
    {witness : LeafWitness} (hcheck : witness.check approximation leaf = true) :
    witness.Accepted approximation leaf :=
  of_decide_eq_true hcheck

theorem check_complete {approximation : Approximation} {leaf : DyadicLeaf}
    {witness : LeafWitness}
    (haccepted : witness.Accepted approximation leaf) :
    witness.check approximation leaf = true :=
  decide_eq_true haccepted

private theorem center_norm_lower
    {disk : ComplexDisk} {lower : ℚ}
    (hlower : 0 ≤ lower) (hsquare : lower ^ 2 ≤ disk.centerNormSq) :
    (lower : ℝ) ≤ ‖disk.center‖ := by
  have hlowerR : (0 : ℝ) ≤ (lower : ℝ) := by exact_mod_cast hlower
  have hsquareR : (lower : ℝ) ^ 2 ≤ ‖disk.center‖ ^ 2 := by
    rw [ComplexDisk.center_norm_sq]
    exact_mod_cast hsquare
  nlinarith [norm_nonneg disk.center]

private theorem center_norm_upper
    {disk : ComplexDisk} {upper : ℚ}
    (hupper : 0 ≤ upper) (hsquare : disk.centerNormSq ≤ upper ^ 2) :
    ‖disk.center‖ ≤ (upper : ℝ) := by
  have hupperR : (0 : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hupper
  have hsquareR : ‖disk.center‖ ^ 2 ≤ (upper : ℝ) ^ 2 := by
    rw [ComplexDisk.center_norm_sq]
    exact_mod_cast hsquare
  nlinarith [norm_nonneg disk.center]

private theorem distance_to_center_le
    {target finite center : ℂ} {analyticError diskRadius : ℝ}
    (hanalytic : ‖target - finite‖ ≤ analyticError)
    (hfinite : ‖finite - center‖ ≤ diskRadius) :
    ‖target - center‖ ≤ analyticError + diskRadius := by
  calc
    ‖target - center‖ = ‖(target - finite) + (finite - center)‖ := by
      congr 1
      ring
    _ ≤ ‖target - finite‖ + ‖finite - center‖ := norm_add_le _ _
    _ ≤ analyticError + diskRadius := add_le_add hanalytic hfinite

/-- A checked direct zeta disk plus the two denotations proves the retained
leaf's exact zeta lower bound. -/
theorem zetaAbsLower
    {approximation : Approximation} {leaf : DyadicLeaf}
    {witness : LeafWitness} {s : ℂ}
    (haccepted : witness.Accepted approximation leaf)
    (hfinite : witness.zetaDisk.ContainsComplex
      (approximation.zeta leaf s))
    (hanalytic : ‖riemannZeta s - approximation.zeta leaf s‖ ≤
      (approximation.zetaError leaf : ℝ)) :
    (leaf.zetaAbsLower : ℝ) ≤ ‖riemannZeta s‖ := by
  rcases haccepted with
    ⟨_, _, _, hzetaRadius, _, hzetaNorm, hzetaNormSq, _, _,
      hzetaBudget, _⟩
  have hcenterLower :
      (witness.zetaCenterNormLower : ℝ) ≤ ‖witness.zetaDisk.center‖ :=
    center_norm_lower hzetaNorm hzetaNormSq
  have hdistance :
      ‖riemannZeta s - witness.zetaDisk.center‖ ≤
        (approximation.zetaError leaf : ℝ) +
          (witness.zetaDisk.radius : ℝ) :=
    distance_to_center_le hanalytic hfinite
  have hreverse :
      ‖witness.zetaDisk.center‖ - ‖riemannZeta s‖ ≤
        ‖riemannZeta s - witness.zetaDisk.center‖ := by
    have h := norm_sub_norm_le witness.zetaDisk.center (riemannZeta s)
    simpa [norm_sub_rev] using h
  have hbudgetR :
      (leaf.zetaAbsLower : ℝ) + (witness.zetaDisk.radius : ℝ) +
          (approximation.zetaError leaf : ℝ) ≤
        (witness.zetaCenterNormLower : ℝ) := by
    exact_mod_cast hzetaBudget
  linarith

/-- A checked direct rawG disk plus the two denotations proves the retained
leaf's exact squared-norm upper bound. -/
theorem rawGNormSqUpper
    {approximation : Approximation} {leaf : DyadicLeaf}
    {witness : LeafWitness} {s : ℂ}
    (haccepted : witness.Accepted approximation leaf)
    (hfinite : witness.rawGDisk.ContainsComplex
      (approximation.rawG leaf s))
    (hanalytic :
      ‖A7BoundarySourceSemantics.rawG s - approximation.rawG leaf s‖ ≤
        (approximation.rawGError leaf : ℝ)) :
    ‖A7BoundarySourceSemantics.rawG s‖ ^ 2 ≤
      (leaf.normSqUpper : ℝ) := by
  rcases haccepted with
    ⟨_, _, hrawError, _, hrawRadius, _, _, hrawNorm, hrawNormSq, _,
      hrawBudget⟩
  have hcenterUpper :
      ‖witness.rawGDisk.center‖ ≤
        (witness.rawGCenterNormUpper : ℝ) :=
    center_norm_upper hrawNorm hrawNormSq
  have hdistance :
      ‖A7BoundarySourceSemantics.rawG s - witness.rawGDisk.center‖ ≤
        (approximation.rawGError leaf : ℝ) +
          (witness.rawGDisk.radius : ℝ) :=
    distance_to_center_le hanalytic hfinite
  have hnorm :
      ‖A7BoundarySourceSemantics.rawG s‖ ≤
        ‖witness.rawGDisk.center‖ +
          ‖A7BoundarySourceSemantics.rawG s - witness.rawGDisk.center‖ := by
    calc
      ‖A7BoundarySourceSemantics.rawG s‖ =
          ‖witness.rawGDisk.center +
            (A7BoundarySourceSemantics.rawG s - witness.rawGDisk.center)‖ := by
              congr 1
              ring
      _ ≤ _ := norm_add_le _ _
  have hbudgetR :
      ((witness.rawGCenterNormUpper : ℝ) +
        (witness.rawGDisk.radius : ℝ) +
        (approximation.rawGError leaf : ℝ)) ^ 2 ≤
          (leaf.normSqUpper : ℝ) := by
    exact_mod_cast hrawBudget
  have htotalNonneg :
      0 ≤ (witness.rawGCenterNormUpper : ℝ) +
        (witness.rawGDisk.radius : ℝ) +
        (approximation.rawGError leaf : ℝ) := by
    have herror : (0 : ℝ) ≤ (approximation.rawGError leaf : ℝ) := by
      exact_mod_cast hrawError
    have hradius : (0 : ℝ) ≤ (witness.rawGDisk.radius : ℝ) := by
      exact_mod_cast hrawRadius
    have hcenter : (0 : ℝ) ≤
        (witness.rawGCenterNormUpper : ℝ) := by
      exact_mod_cast hrawNorm
    positivity
  have hnormTotal :
      ‖A7BoundarySourceSemantics.rawG s‖ ≤
        (witness.rawGCenterNormUpper : ℝ) +
          (witness.rawGDisk.radius : ℝ) +
          (approximation.rawGError leaf : ℝ) := by
    linarith
  nlinarith [norm_nonneg (A7BoundarySourceSemantics.rawG s)]

end LeafWitness

/-! ## Deterministic checked evaluator and its source denotation -/

/-- Mathematical interface of the deterministic finite source evaluator. -/
abbrev Evaluator := DyadicLeaf → Option LeafWitness

/-- The executable wrapper rejects any generated row that fails the exact
rational checker. -/
def checkedEvaluate (approximation : Approximation) (evaluate : Evaluator)
    (leaf : DyadicLeaf) : Option LeafWitness := do
  let witness ← evaluate leaf
  if witness.check approximation leaf then
    some witness
  else
    none

theorem checkedEvaluate_sound
    {approximation : Approximation} {evaluate : Evaluator}
    {leaf : DyadicLeaf} {witness : LeafWitness}
    (hsuccess : checkedEvaluate approximation evaluate leaf = some witness) :
    evaluate leaf = some witness ∧ witness.Accepted approximation leaf := by
  cases hevaluate : evaluate leaf with
  | none => simp [checkedEvaluate, hevaluate] at hsuccess
  | some generated =>
      by_cases hcheck : generated.check approximation leaf = true
      · simp [checkedEvaluate, hevaluate, hcheck] at hsuccess
        subst witness
        exact ⟨rfl, LeafWitness.check_sound hcheck⟩
      · simp [checkedEvaluate, hevaluate, hcheck] at hsuccess

/-- Generic constructor kept separate from large instantiated leaf terms. -/
theorem checkedEvaluate_of_generated_accepted
    {approximation : Approximation} {evaluate : Evaluator}
    {leaf : DyadicLeaf} {witness : LeafWitness}
    (hgenerated : evaluate leaf = some witness)
    (haccepted : witness.Accepted approximation leaf) :
    checkedEvaluate approximation evaluate leaf = some witness := by
  simp [checkedEvaluate, hgenerated, LeafWitness.check_complete haccepted]

/-- Source/CompCert refinement obligation for the missing finite evaluator.
It says only that each generated disk encloses the exact finite formula; it
does not assume a fact about Mathlib zeta or `rawG`. -/
structure SourceDenotation (approximation : Approximation)
    (evaluate : Evaluator) : Prop where
  produced : ∀ {leaf witness}, evaluate leaf = some witness →
    ∀ s, leaf.InputContains s →
      witness.zetaDisk.ContainsComplex (approximation.zeta leaf s) ∧
        witness.rawGDisk.ContainsComplex (approximation.rawG leaf s)

/-! ## Shardable successful-run interface -/

/-- A bounded contiguous request into the pinned certificate leaf list. -/
structure ShardRequest where
  offset : ℕ
  count : ℕ
  deriving Repr, DecidableEq, BEq

def maximumShardLeaves : ℕ := 128

namespace ShardRequest

def WellFormed (certificate : Certificate) (request : ShardRequest) : Prop :=
  0 < request.count ∧
    request.count ≤ maximumShardLeaves ∧
    request.offset + request.count ≤ certificate.leaves.length

def Includes (request : ShardRequest) (index : ℕ) : Prop :=
  request.offset ≤ index ∧ index < request.offset + request.count

instance instDecidableWellFormed (certificate : Certificate)
    (request : ShardRequest) : Decidable (request.WellFormed certificate) := by
  unfold WellFormed
  infer_instance

instance instDecidableIncludes (request : ShardRequest) (index : ℕ) :
    Decidable (request.Includes index) := by
  unfold Includes
  infer_instance

end ShardRequest

/-- Successful outputs for every leaf in one bounded contiguous shard.  A
future receipt adapter supplies this record from one accepted CompCert run. -/
structure SuccessfulShard (certificate : Certificate)
    (approximation : Approximation) (evaluate : Evaluator)
    (request : ShardRequest) : Prop where
  wellFormed : request.WellFormed certificate
  successful : ∀ index : Fin certificate.leaves.length,
    request.Includes index.val →
      ∃ witness, checkedEvaluate approximation evaluate
        (certificate.leaves.get index) = some witness

/-- A finite list of independently runnable shards covers all retained
leaves and each shard succeeded. -/
structure CompleteShardedRuns (certificate : Certificate)
    (approximation : Approximation) (evaluate : Evaluator) : Type where
  requests : List ShardRequest
  cover : ∀ index : Fin certificate.leaves.length,
    ∃ request, request ∈ requests ∧ request.Includes index.val
  successful : ∀ request, request ∈ requests →
    SuccessfulShard certificate approximation evaluate request

namespace CompleteShardedRuns

theorem successful_leaf
    {certificate : Certificate} {approximation : Approximation}
    {evaluate : Evaluator}
    (runs : CompleteShardedRuns certificate approximation evaluate)
    {leaf : DyadicLeaf} (hmem : leaf ∈ certificate.leaves) :
    ∃ witness, checkedEvaluate approximation evaluate leaf = some witness := by
  obtain ⟨index, hget⟩ := List.get_of_mem hmem
  obtain ⟨request, hrequest, hincludes⟩ := runs.cover index
  obtain ⟨witness, hwitness⟩ :=
    (runs.successful request hrequest).successful index hincludes
  exact ⟨witness, hget ▸ hwitness⟩

end CompleteShardedRuns

/-! ## Composition to the exact live atom04 proposition -/

/-- Static analytic denotation, source/compiler denotation, and successful
bounded shards give exactly the `AnalyticRealization` consumed by the live
A.7 certificate theorem. -/
theorem analyticRealization_of_sharded_runs
    {certificate : Certificate} {approximation : Approximation}
    {evaluate : Evaluator}
    (analytic : AnalyticBridge approximation)
    (source : SourceDenotation approximation evaluate)
    (runs : CompleteShardedRuns certificate approximation evaluate) :
    AnalyticRealization certificate where
  zetaAbsLower := by
    intro leaf hmem _ s hcontains
    obtain ⟨witness, hsuccess⟩ := runs.successful_leaf hmem
    obtain ⟨hgenerated, haccepted⟩ := checkedEvaluate_sound hsuccess
    exact LeafWitness.zetaAbsLower haccepted
      (source.produced hgenerated s hcontains).1
      (analytic.zeta_remainder leaf s hcontains)
  rawGNormSqUpper := by
    intro leaf hmem _ s hcontains _ _ _
    obtain ⟨witness, hsuccess⟩ := runs.successful_leaf hmem
    obtain ⟨hgenerated, haccepted⟩ := checkedEvaluate_sound hsuccess
    exact LeafWitness.rawGNormSqUpper haccepted
      (source.produced hgenerated s hcontains).2
      (analytic.rawG_remainder leaf s hcontains)

/-- Certificate-scoped version used by concrete deployments. -/
theorem analyticRealization_of_sharded_runs_on
    {certificate : Certificate} {approximation : Approximation}
    {evaluate : Evaluator}
    (analytic : CertificateAnalyticBridge certificate approximation)
    (source : SourceDenotation approximation evaluate)
    (runs : CompleteShardedRuns certificate approximation evaluate) :
    AnalyticRealization certificate where
  zetaAbsLower := by
    intro leaf hmem _ s hcontains
    obtain ⟨witness, hsuccess⟩ := runs.successful_leaf hmem
    obtain ⟨hgenerated, haccepted⟩ := checkedEvaluate_sound hsuccess
    exact LeafWitness.zetaAbsLower haccepted
      (source.produced hgenerated s hcontains).1
      (analytic.zeta_remainder leaf hmem s hcontains)
  rawGNormSqUpper := by
    intro leaf hmem _ s hcontains _ _ _
    obtain ⟨witness, hsuccess⟩ := runs.successful_leaf hmem
    obtain ⟨hgenerated, haccepted⟩ := checkedEvaluate_sound hsuccess
    exact LeafWitness.rawGNormSqUpper haccepted
      (source.produced hgenerated s hcontains).2
      (analytic.rawG_remainder leaf hmem s hcontains)

end SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorDenotation

end
