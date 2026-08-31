/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.HardyZ
import SparkInterval.Zeta.PT21ArtifactBinding
import SparkInterval.Zeta.PT21LadderSemantics
import SparkInterval.Zeta.SymmetricCount
import SparkInterval.Zeta.TuringMethod

/-!
# Semantic denotation of one accepted PT21 block artifact

The compact PT21 wire checker proves exact finite geometry, strict touching
Hardy-Z brackets, multiplicity-preserving event accounting, and the rational
arithmetic used by the two one-sided Turing calls.  This module proves the
remaining *generic mathematical composition*: when those endpoint intervals
really enclose the genuine Hardy Z function and the two Turing inequalities
really apply to the actual positive-ordinate zeta multiplicity counts, the
accepted artifact proves the corresponding `PT21Ladder.BlockCriticalLine`.

The proof does not assume zero simplicity.  It compares the number of
distinct critical-line roots selected from the touching brackets with the
sum of their analytic multiplicities.  Equality with the Turing count leaves
no multiplicity slot for an additional off-line zero.

The endpoint and Turing realizations remain explicit typed inputs.  A finite
byte parser can recover rational intervals and run Boolean checks, but it
cannot manufacture the analytic theorem that an external interval evaluator
encloses `hardyZ` or that Platt's one-sided formula bounds Mathlib's zeta-zero
count.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21BlockSemanticDenotation

open Set
open PT21ArtifactBinding

/-- Natural-valued analytic multiplicity of a zeta zero.  The surrounding
finite zeta sets contain only genuine zeros away from the pole, so the value
is finite and positive there. -/
def multiplicityNat (z : ℂ) : Nat :=
  (zetaZeroMultiplicity z).toNat

/-- The conventional positive-ordinate zeta multiplicity count through a
closed height. -/
def positiveMultiplicityCount (height : ℝ) : Nat :=
  ∑ z ∈ positiveZetaZerosFinset height, multiplicityNat z

/-- Zeta zeros in the half-open positive-height interval `(lower, upper]`,
with the closed critical strip retained in the ambient upper rectangle. -/
def blockZeros (lower upper : ℝ) : Finset ℂ :=
  (positiveZetaZerosFinset upper).filter fun z => lower < z.im

/-- Total analytic multiplicity in one half-open positive-height block. -/
def blockMultiplicityCount (lower upper : ℝ) : Nat :=
  ∑ z ∈ blockZeros lower upper, multiplicityNat z

theorem multiplicityNat_pos {z : ℂ}
    (hz : z ∈ riemannZetaZeros) : 0 < multiplicityNat z := by
  have hfinite : zetaZeroMultiplicity z ≠ ⊤ := by
    have hne : z ≠ 1 := by
      intro h
      subst z
      exact riemannZeta_one_ne_zero (mem_riemannZetaZeros.mp hz)
    exact analyticOrderAt_riemannZeta_ne_top hne
  have hone : (1 : ℕ∞) ≤ zetaZeroMultiplicity z :=
    one_le_zetaZeroMultiplicity hz
  have hnat := ENat.toNat_le_toNat hone hfinite
  exact lt_of_lt_of_le Nat.zero_lt_one hnat

theorem positiveZetaZerosFinset_mono {lower upper : ℝ}
    (hle : lower ≤ upper) :
    positiveZetaZerosFinset lower ⊆ positiveZetaZerosFinset upper := by
  intro z hz
  rw [mem_positiveZetaZerosFinset] at hz ⊢
  exact ⟨⟨criticalRectangle_mono hle hz.1.1, hz.1.2⟩, hz.2⟩

theorem mem_sdiff_positiveZetaZerosFinset_iff
    {lower upper : ℝ} {z : ℂ} (hlower : 0 ≤ lower)
    (hle : lower ≤ upper) :
    z ∈ positiveZetaZerosFinset upper \ positiveZetaZerosFinset lower ↔
      z ∈ blockZeros lower upper := by
  classical
  simp only [Finset.mem_sdiff, mem_positiveZetaZerosFinset,
    blockZeros, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hzUpper, hpos⟩, hzLower⟩
    refine ⟨⟨hzUpper, hpos⟩, ?_⟩
    by_contra hnot
    apply hzLower
    refine ⟨⟨?_, hzUpper.2⟩, hpos⟩
    have hzRectangle := hzUpper.1
    rw [mem_criticalRectangle] at hzRectangle ⊢
    exact ⟨hzRectangle.1, hzRectangle.2.1, by linarith [hlower, hpos],
      le_of_not_gt hnot⟩
  · rintro ⟨⟨hzUpper, hpos⟩, hblock⟩
    refine ⟨⟨hzUpper, hpos⟩, ?_⟩
    intro hzLower
    exact (not_lt_of_ge (mem_criticalRectangle.mp hzLower.1.1).2.2.2) hblock

theorem blockMultiplicityCount_add_positiveMultiplicityCount
    {lower upper : ℝ} (hlower : 0 ≤ lower) (hle : lower ≤ upper) :
    blockMultiplicityCount lower upper + positiveMultiplicityCount lower =
      positiveMultiplicityCount upper := by
  classical
  have hsubset := positiveZetaZerosFinset_mono hle
  have hsum := Finset.sum_sdiff (f := multiplicityNat) hsubset
  rw [show positiveZetaZerosFinset upper \ positiveZetaZerosFinset lower =
      blockZeros lower upper by
    ext z
    exact mem_sdiff_positiveZetaZerosFinset_iff hlower hle]
    at hsum
  simpa [blockMultiplicityCount, positiveMultiplicityCount] using hsum

theorem blockMultiplicityCount_eq_of_endpoint_gap
    {lower upper : ℝ} {slots : Nat}
    (hlower : 0 ≤ lower) (hle : lower ≤ upper)
    (hgap : positiveMultiplicityCount lower + slots =
      positiveMultiplicityCount upper) :
    blockMultiplicityCount lower upper = slots := by
  have hsplit := blockMultiplicityCount_add_positiveMultiplicityCount
    hlower hle
  omega

/-- Any finite injective family of genuine Hardy-Z roots in `(lower,upper]`
consumes at least one slot apiece in the actual positive-ordinate analytic
multiplicity count.  This reusable form is used by the flank staircases; it
does not assume that any root is simple. -/
theorem card_add_positiveMultiplicityCount_le_of_roots
    {ι : Type*} [Fintype ι]
    {lower upper : ℝ} (hlower0 : 0 ≤ lower)
    (hlowerUpper : lower ≤ upper)
    (root : ι → ℝ) (hinjective : Function.Injective root)
    (hzero : ∀ i, hardyZ (root i) = 0)
    (hlower : ∀ i, lower < root i)
    (hupper : ∀ i, root i ≤ upper) :
    Fintype.card ι + positiveMultiplicityCount lower ≤
      positiveMultiplicityCount upper := by
  classical
  let rootPoint : ι → ℂ := fun i => criticalPoint (root i)
  have hrootMem (i : ι) : rootPoint i ∈ blockZeros lower upper := by
    have hupper0 : 0 ≤ upper := hlower0.trans hlowerUpper
    have hzeta : riemannZeta (rootPoint i) = 0 :=
      (hardyZ_eq_zero_iff (root i)).mp (hzero i)
    rw [blockZeros, Finset.mem_filter, mem_positiveZetaZerosFinset]
    refine ⟨⟨⟨?_, mem_riemannZetaZeros.mpr hzeta⟩, ?_⟩, ?_⟩
    · rw [mem_criticalRectangle]
      simp only [rootPoint, criticalPoint_re, criticalPoint_im]
      exact ⟨by norm_num, by norm_num,
        by linarith [hlower0, hlower i], hupper i⟩
    · simpa only [rootPoint, criticalPoint_im] using
        (hlower0.trans_lt (hlower i))
    · simpa only [rootPoint, criticalPoint_im] using hlower i
  let embedded : ι → {z : ℂ // z ∈ blockZeros lower upper} :=
    fun i => ⟨rootPoint i, hrootMem i⟩
  have hembedded : Function.Injective embedded := by
    intro i j hij
    apply hinjective
    have hvalues : rootPoint i = rootPoint j := congrArg Subtype.val hij
    have himaginary := congrArg Complex.im hvalues
    simpa only [rootPoint, criticalPoint_im] using himaginary
  have hcard : Fintype.card ι ≤ (blockZeros lower upper).card := by
    have := Fintype.card_le_of_injective embedded hembedded
    simpa only [Fintype.card_coe] using this
  have hmultiplicity : (blockZeros lower upper).card ≤
      blockMultiplicityCount lower upper := by
    calc
      (blockZeros lower upper).card =
          ∑ _z ∈ blockZeros lower upper, 1 := by simp
      _ ≤ ∑ z ∈ blockZeros lower upper, multiplicityNat z := by
        apply Finset.sum_le_sum
        intro z hz
        apply multiplicityNat_pos
        exact (mem_positiveZetaZerosFinset.mp
          (Finset.mem_filter.mp hz).1).1.2
      _ = blockMultiplicityCount lower upper := rfl
  have hsplit := blockMultiplicityCount_add_positiveMultiplicityCount
    hlower0 hlowerUpper
  omega

/-! ## Distinct bracket roots exhaust one exact multiplicity-count block -/

/-- Every checked touching Hardy-Z bracket contributes a distinct positive
zeta zero in the containing half-open block, hence at least one analytic
multiplicity slot. -/
theorem slots_le_blockMultiplicityCount_of_touchingFamily
    {lower upper : ℝ} {slots : Nat}
    (hlower0 : 0 ≤ lower)
    (family : TouchingRationalBracketFamily slots)
    (hcheck : family.check = true)
    (hencloses : ∀ i, (family.entries i).EnclosesEndpoints hardyZ)
    (hfamilyLower : ∀ i, lower ≤ ((family.entries i).lower : ℝ))
    (hfamilyUpper : ∀ i, ((family.entries i).upper : ℝ) ≤ upper) :
    slots ≤ blockMultiplicityCount lower upper := by
  classical
  obtain ⟨certificate, hendpoints⟩ :=
    family.exists_touchingZeroCertificate hcheck hencloses
  let selection := Classical.choice
    (certificate.exists_rootSelection
      ((hardyZModel upper).continuousOnTouchingBrackets certificate))
  let rootPoint : Fin slots → ℂ := fun i =>
    criticalPoint (selection.point i)
  have hrootLower (i : Fin slots) : lower < selection.point i := by
    exact (hfamilyLower i).trans_lt (by
      rw [← (hendpoints i).1]
      exact (selection.mem_interior i).1)
  have hrootUpper (i : Fin slots) : selection.point i ≤ upper := by
    exact (selection.mem_interior i).2.le.trans (by
      rw [(hendpoints i).2]
      exact hfamilyUpper i)
  have hrootZero (i : Fin slots) : riemannZeta (rootPoint i) = 0 := by
    have hupper0 : 0 ≤ upper := by
      linarith [hlower0, hrootLower i, hrootUpper i]
    have hdomain : selection.point i ∈ heightDomain upper := by
      rw [heightDomain]
      exact ⟨by linarith [hupper0, hlower0, hrootLower i], hrootUpper i⟩
    exact ((hardyZModel upper).zero_iff hdomain).mp (selection.is_zero i)
  have hrootMem (i : Fin slots) : rootPoint i ∈ blockZeros lower upper := by
    rw [blockZeros, Finset.mem_filter, mem_positiveZetaZerosFinset]
    refine ⟨⟨⟨?_, mem_riemannZetaZeros.mpr (hrootZero i)⟩, ?_⟩, ?_⟩
    · rw [mem_criticalRectangle]
      simp only [rootPoint, criticalPoint_re, criticalPoint_im]
      have hupper0 : 0 ≤ upper := by
        linarith [hlower0, hrootLower i, hrootUpper i]
      exact ⟨by norm_num, by norm_num,
        by linarith [hupper0, hlower0, hrootLower i], hrootUpper i⟩
    · simpa only [rootPoint, criticalPoint_im] using
        (hlower0.trans_lt (hrootLower i))
    · simpa only [rootPoint, criticalPoint_im] using hrootLower i
  let root : Fin slots → {z : ℂ // z ∈ blockZeros lower upper} :=
    fun i => ⟨rootPoint i, hrootMem i⟩
  have hrootInjective : Function.Injective root := by
    intro i j hij
    apply selection.injective
    have hvalues : rootPoint i = rootPoint j := congrArg Subtype.val hij
    have himaginary := congrArg Complex.im hvalues
    simpa only [rootPoint, criticalPoint_im] using himaginary
  have hcardLower : slots ≤ (blockZeros lower upper).card := by
    have hcard := Fintype.card_le_of_injective root hrootInjective
    simpa only [Fintype.card_fin, Fintype.card_coe] using hcard
  apply hcardLower.trans
  calc
    (blockZeros lower upper).card =
        ∑ _z ∈ blockZeros lower upper, 1 := by simp
    _ ≤ ∑ z ∈ blockZeros lower upper, multiplicityNat z := by
      apply Finset.sum_le_sum
      intro z hz
      apply multiplicityNat_pos
      exact (mem_positiveZetaZerosFinset.mp
        (Finset.mem_filter.mp hz).1).1.2
    _ = blockMultiplicityCount lower upper := rfl

/-- A checked touching family inside `(lower, upper]`, together with the
actual positive zeta multiplicity-count gap, forces every zeta zero in that
half-open block onto the critical line.

The family contains distinct roots because strict sign changes put each root
in an open bracket interior, even when closed endpoints touch.  Each root has
analytic multiplicity at least one.  If the total multiplicity increment is
exactly the number of brackets, the injection from brackets to block zeros is
therefore a bijection. -/
theorem criticalLine_on_block_of_touchingFamily
    {lower upper : ℝ} {slots : Nat}
    (hlower0 : 0 ≤ lower) (hlowerUpper : lower ≤ upper)
    (family : TouchingRationalBracketFamily slots)
    (hcheck : family.check = true)
    (hencloses : ∀ i, (family.entries i).EnclosesEndpoints hardyZ)
    (hfamilyLower : ∀ i, lower ≤ ((family.entries i).lower : ℝ))
    (hfamilyUpper : ∀ i, ((family.entries i).upper : ℝ) ≤ upper)
    (hgap : positiveMultiplicityCount lower + slots =
      positiveMultiplicityCount upper) :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
      lower < s.im → s.im ≤ upper → s.re = (1 : ℝ) / 2 := by
  classical
  obtain ⟨certificate, hendpoints⟩ :=
    family.exists_touchingZeroCertificate hcheck hencloses
  let selection := Classical.choice
    (certificate.exists_rootSelection
      ((hardyZModel upper).continuousOnTouchingBrackets certificate))
  let rootPoint : Fin slots → ℂ := fun i =>
    criticalPoint (selection.point i)
  have hrootLower (i : Fin slots) : lower < selection.point i := by
    exact (hfamilyLower i).trans_lt (by
      rw [← (hendpoints i).1]
      exact (selection.mem_interior i).1)
  have hrootUpper (i : Fin slots) : selection.point i ≤ upper := by
    exact (selection.mem_interior i).2.le.trans (by
      rw [(hendpoints i).2]
      exact hfamilyUpper i)
  have hupper0 : 0 ≤ upper := hlower0.trans hlowerUpper
  have hrootDomain (i : Fin slots) :
      selection.point i ∈ heightDomain upper := by
    rw [heightDomain]
    exact ⟨by linarith [hlower0, hrootLower i], hrootUpper i⟩
  have hrootZero (i : Fin slots) : riemannZeta (rootPoint i) = 0 := by
    exact ((hardyZModel upper).zero_iff (hrootDomain i)).mp
      (selection.is_zero i)
  have hrootMem (i : Fin slots) : rootPoint i ∈ blockZeros lower upper := by
    rw [blockZeros, Finset.mem_filter, mem_positiveZetaZerosFinset]
    refine ⟨⟨⟨?_, mem_riemannZetaZeros.mpr (hrootZero i)⟩, ?_⟩, ?_⟩
    · rw [mem_criticalRectangle]
      simp only [rootPoint, criticalPoint_re, criticalPoint_im]
      constructor
      · norm_num
      constructor
      · norm_num
      constructor
      · linarith [hlower0, hrootLower i]
      · exact hrootUpper i
    · simpa only [rootPoint, criticalPoint_im] using
        (hlower0.trans_lt (hrootLower i))
    · simpa only [rootPoint, criticalPoint_im] using hrootLower i
  let root : Fin slots → {z : ℂ // z ∈ blockZeros lower upper} :=
    fun i => ⟨rootPoint i, hrootMem i⟩
  have hrootInjective : Function.Injective root := by
    intro i j hij
    apply selection.injective
    have hvalues : rootPoint i = rootPoint j :=
      congrArg Subtype.val hij
    have himaginary := congrArg Complex.im hvalues
    simpa only [rootPoint, criticalPoint_im] using himaginary
  have hcardLower : slots ≤ (blockZeros lower upper).card := by
    have hcard := Fintype.card_le_of_injective root hrootInjective
    simpa only [Fintype.card_fin, Fintype.card_coe] using hcard
  have hblockCount : blockMultiplicityCount lower upper = slots :=
    blockMultiplicityCount_eq_of_endpoint_gap hlower0 hlowerUpper hgap
  have hcardUpper : (blockZeros lower upper).card ≤ slots := by
    calc
      (blockZeros lower upper).card =
          ∑ _z ∈ blockZeros lower upper, 1 := by simp
      _ ≤ ∑ z ∈ blockZeros lower upper, multiplicityNat z := by
        apply Finset.sum_le_sum
        intro z hz
        apply multiplicityNat_pos
        exact (mem_positiveZetaZerosFinset.mp
          (Finset.mem_filter.mp hz).1).1.2
      _ = slots := hblockCount
  have hcard : Fintype.card (Fin slots) =
      Fintype.card {z : ℂ // z ∈ blockZeros lower upper} := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    exact Nat.le_antisymm hcardLower hcardUpper
  have hrootSurjective : Function.Surjective root :=
    ((Fintype.bijective_iff_injective_and_card root).2
      ⟨hrootInjective, hcard⟩).2
  intro s hzero hre0 hre1 himLower himUpper
  have hsBlock : s ∈ blockZeros lower upper := by
    rw [blockZeros, Finset.mem_filter, mem_positiveZetaZerosFinset]
    refine ⟨⟨⟨?_, mem_riemannZetaZeros.mpr hzero⟩, ?_⟩, himLower⟩
    · rw [mem_criticalRectangle]
      exact ⟨hre0.le, hre1.le, by linarith [hlower0, himLower], himUpper⟩
    · exact hlower0.trans_lt himLower
  obtain ⟨i, hi⟩ := hrootSurjective ⟨s, hsBlock⟩
  have hpoint : rootPoint i = s := congrArg Subtype.val hi
  rw [← hpoint]
  simp [rootPoint, criticalPoint]

/-! ## Exact `BlockArtifact` composition -/

theorem sampleOrdinate_mono (artifact : BlockArtifact)
    {left right : ℚ} (hle : left ≤ right) :
    artifact.sampleOrdinate left ≤ artifact.sampleOrdinate right := by
  unfold BlockArtifact.sampleOrdinate
  gcongr
  norm_num [PT21ArtifactBinding.sourceSpacing]

/-- Every bracket of an accepted named stream lies in that stream's exact
physical lattice range. -/
theorem streamFamily_bounds (artifact : BlockArtifact)
    (kind : StreamKind) (stream : Stream)
    (hstream : stream.checkRecords kind = true) :
    ∀ i : Fin stream.brackets.length,
      ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) ≤
          ((artifact.bracketFamily stream).entries i).lower ∧
        ((artifact.bracketFamily stream).entries i).upper ≤
          ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) := by
  intro i
  have hbounds := Stream.record_offset_bounds_of_checkRecords
    kind stream hstream (stream.brackets.get i)
      (List.get_mem stream.brackets i)
  constructor
  · exact_mod_cast sampleOrdinate_mono artifact hbounds.1
  · exact_mod_cast sampleOrdinate_mono artifact hbounds.2.2

/-- The accepted main-stream range check puts every bracket inside the exact
physical block `[heightLower,heightUpper]`. -/
theorem mainFamily_bounds (artifact : BlockArtifact)
    (hcheck : artifact.check = true) :
    ∀ i,
      ((artifact.heightLower : Nat) : ℝ) ≤
          ((artifact.mainBracketFamily.entries i).lower : ℝ) ∧
        ((artifact.mainBracketFamily.entries i).upper : ℝ) ≤
          ((artifact.heightUpper : Nat) : ℝ) := by
  have hmain : artifact.main.checkRecords .main = true := by
    simp only [BlockArtifact.check, Bool.and_eq_true] at hcheck
    tauto
  have hranges := artifact.source_range_coordinates hcheck
  intro i
  have hbounds := streamFamily_bounds artifact .main artifact.main hmain i
  constructor
  · rw [hranges.1] at hbounds
    exact hbounds.1
  · rw [hranges.2.1] at hbounds
    exact hbounds.2

/-- Exact typed analytic inputs still owed by the PT21 evaluator/Turing
producer for one already parsed and finitely checked artifact.  None of the
fields is the desired critical-line conclusion.

`endpoints` identifies every rational interval with the genuine `hardyZ`.
`lowerValues` and `upperValues` realize the four real inputs to the exact
rational one-sided formulas.  `analytic` is the one-sided Turing theorem,
bound specifically to this module's actual positive-ordinate analytic
multiplicity counts at the two physical block endpoints. -/
structure AnalyticRealization (artifact : BlockArtifact) : Type where
  endpoints : artifact.EndpointRealization hardyZ
  lowerValues : artifact.pairedTuring.lowerWindow.input.Realization
  upperValues : artifact.pairedTuring.upperWindow.input.Realization
  analytic : artifact.pairedTuring.AnalyticTuringBounds
    lowerValues upperValues
    (positiveMultiplicityCount artifact.heightLower)
    (positiveMultiplicityCount artifact.heightUpper)

/-- The Hardy-Z endpoint realization itself supplies the main-stream
multiplicity-slot lower bound required by the paired Turing theorem. -/
theorem mainMultiplicitySlotLowerBound
    (artifact : BlockArtifact) (hcheck : artifact.check = true)
    (realization : AnalyticRealization artifact) :
    artifact.pairedTuring.MainMultiplicitySlotLowerBound
      (positiveMultiplicityCount artifact.heightLower)
      (positiveMultiplicityCount artifact.heightUpper) := by
  have hgeometry := artifact.geometry_of_check hcheck
  have hheight : artifact.heightLower ≤ artifact.heightUpper := by
    rw [hgeometry.2.2.1]
    unfold PT21ArtifactBinding.sourceBlockStep
    omega
  have hbounds := mainFamily_bounds artifact hcheck
  have hslots : artifact.main.brackets.length ≤
      blockMultiplicityCount artifact.heightLower artifact.heightUpper := by
    apply slots_le_blockMultiplicityCount_of_touchingFamily
      (lower := artifact.heightLower) (upper := artifact.heightUpper)
      (slots := artifact.main.brackets.length)
      (by positivity) artifact.mainBracketFamily
      (artifact.checked_components hcheck).1
      realization.endpoints.mainFamilyEncloses
    · exact fun i => (hbounds i).1
    · exact fun i => (hbounds i).2
  have hsplit := blockMultiplicityCount_add_positiveMultiplicityCount
    (lower := (artifact.heightLower : ℝ))
    (upper := (artifact.heightUpper : ℝ)) (by positivity)
      (by exact_mod_cast hheight)
  constructor
  change positiveMultiplicityCount artifact.heightLower +
      artifact.main.brackets.length ≤
    positiveMultiplicityCount artifact.heightUpper
  omega

/-- Checked rational rounding plus the exact endpoint/Turing realizations
identify both actual analytic endpoint counts and their block increment. -/
theorem exact_actual_endpoint_counts
    (artifact : BlockArtifact) (hcheck : artifact.check = true)
    (realization : AnalyticRealization artifact) :
    positiveMultiplicityCount artifact.heightLower =
        artifact.turing.lower.count ∧
      positiveMultiplicityCount artifact.heightUpper =
        artifact.turing.upper.count ∧
      positiveMultiplicityCount artifact.heightLower +
          artifact.main.brackets.length =
        positiveMultiplicityCount artifact.heightUpper := by
  exact artifact.exactEndpointCounts hcheck realization.lowerValues
    realization.upperValues realization.analytic
      (mainMultiplicitySlotLowerBound artifact hcheck realization)

/-- One accepted exact-rational artifact plus its genuine Hardy-Z and
one-sided Turing realizations proves the literal ladder block proposition. -/
theorem blockCriticalLine
    (artifact : BlockArtifact) (hcheck : artifact.check = true)
    (realization : AnalyticRealization artifact) :
    PT21Ladder.BlockCriticalLine artifact.block := by
  have hgeometry := artifact.geometry_of_check hcheck
  have hbounds := mainFamily_bounds artifact hcheck
  have hheight : artifact.heightLower ≤ artifact.heightUpper := by
    rw [hgeometry.2.2.1]
    unfold PT21ArtifactBinding.sourceBlockStep
    omega
  have hgap := (exact_actual_endpoint_counts artifact hcheck realization).2.2
  have hlocal := criticalLine_on_block_of_touchingFamily
    (lower := (artifact.heightLower : ℝ))
    (upper := (artifact.heightUpper : ℝ))
    (slots := artifact.main.brackets.length)
    (by positivity) (by exact_mod_cast hheight)
    artifact.mainBracketFamily (artifact.checked_components hcheck).1
    realization.endpoints.mainFamilyEncloses
    (fun i => (hbounds i).1) (fun i => (hbounds i).2) hgap
  have hlower : artifact.heightLower =
      PT21Ladder.blockLower artifact.block := by
    rw [hgeometry.2.1]
    rfl
  have hupper : artifact.heightUpper =
      PT21Ladder.blockLower (artifact.block + 1) := by
    rw [hgeometry.2.2.1, hgeometry.2.1]
    unfold BlockArtifact.expectedHeightLower
    unfold PT21Ladder.blockLower
    unfold PT21ArtifactBinding.sourceLower
      PT21ArtifactBinding.sourceBlockStep
      PT21Ladder.sourceLower PT21Ladder.sourceBlockStep
    omega
  unfold PT21Ladder.BlockCriticalLine
  simpa only [← hlower, ← hupper] using hlocal

end SparkInterval.Zeta.PT21BlockSemanticDenotation

end
