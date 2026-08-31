/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21OneSidedTuringDenotation
import SparkInterval.Zeta.TuringGoodHeights

/-!
# Hardy-Z flank brackets denote the conservative PT21 Turing staircases

This module proves that genuine roots selected from the accepted left/right
flank brackets justify exactly the signed `Nleft_int` and `Nright_int`
weights used by the source.  The proof uses one root per strict bracket;
multiplicity-two events therefore contribute two distinct roots and never
assume zero simplicity.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21FlankStaircaseDenotation

open MeasureTheory Set
open PT21ArtifactBinding
open PT21BlockSemanticDenotation
open PT21OneSidedTuringDenotation

/-- Integral of the reverse step used by `turing_min`.  The possible mismatch
at the single point `gamma` is null and hence irrelevant to the interval
integral. -/
theorem intervalIntegral_reverseStep
    {a b gamma multiplicity : ℝ} (hab : a ≤ b)
    (hgamma : gamma ∈ Icc a b) :
    (∫ t in a..b, (if t < gamma then multiplicity else 0)) =
      multiplicity * (gamma - a) := by
  rcases hab.eq_or_lt with habEq | habLt
  · subst b
    have hga : gamma = a := le_antisymm hgamma.2 hgamma.1
    subst gamma
    simp
  have hcongr :
      (∫ t in a..b, (if t < gamma then multiplicity else 0)) =
        ∫ t in a..b,
          (multiplicity - (if gamma < t then multiplicity else 0)) := by
    apply intervalIntegral_congr_of_countable_exceptional
    exact (Set.countable_singleton gamma).mono (by
      intro t ht
      simp only [Set.mem_setOf_eq] at ht
      have htgamma : t = gamma := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply ht
          rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]
          ring
        · apply ht
          rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]
          ring
      simpa only [Set.mem_singleton_iff] using htgamma)
  have hb : a + (b - a) = b := by ring
  have hstepIntegrable : IntervalIntegrable
      (fun t : ℝ => if gamma < t then multiplicity else 0) volume a b := by
    simpa only [hb] using
      (intervalIntegrable_step (t0 := a) (h := b - a) gamma multiplicity)
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    hstepIntegrable,
    intervalIntegral.integral_const, smul_eq_mul]
  have hstep := intervalIntegral_step (t0 := a) (h := b - a)
    gamma multiplicity (sub_pos.mpr habLt)
      (by simpa only [hb] using hgamma)
  rw [hb] at hstep
  rw [hstep]
  ring

/-- Reverse steps are interval integrable on every finite interval. -/
theorem intervalIntegrable_reverseStep
    {a b gamma multiplicity : ℝ} (hab : a ≤ b)
    (_hgamma : gamma ∈ Icc a b) :
    IntervalIntegrable
      (fun t : ℝ => if t < gamma then multiplicity else 0) volume a b := by
  rw [intervalIntegrable_iff]
  have hconst := (intervalIntegrable_const (μ := volume) (a := a) (b := b)
    (c := multiplicity)).def'
  have hindicator := hconst.indicator (t := Iio gamma) measurableSet_Iio
  have heq : (Iio gamma).indicator (fun _t : ℝ => multiplicity) =
      fun t : ℝ => if t < gamma then multiplicity else 0 := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Iio]
  rw [← heq]
  exact hindicator

/-- A finite set of genuine roots, together with conservative left/right
thresholds around each root, proves both integral staircase inequalities. -/
theorem flankIntegralInequalities_of_roots
    {slots : Nat} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (root leftThreshold rightThreshold : Fin slots → ℝ)
    (hinjective : Function.Injective root)
    (hzero : ∀ i, hardyZ (root i) = 0)
    (hrootRange : ∀ i, a < root i ∧ root i ≤ b)
    (hthreshold : ∀ i,
      a ≤ leftThreshold i ∧ leftThreshold i ≤ root i ∧
        root i ≤ rightThreshold i ∧ rightThreshold i ≤ b) :
    (∫ t in a..b, positiveCountReal t) +
          ∑ i, (leftThreshold i - a) ≤
        (b - a) * positiveCountReal b ∧
      (b - a) * positiveCountReal a +
          ∑ i, (b - rightThreshold i) ≤
        ∫ t in a..b, positiveCountReal t := by
  classical
  have habLe : a ≤ b := hab.le
  have hcountMono : Monotone positiveCountReal := positiveCountReal_monotone
  have hlowerPoint : ∀ t ∈ Icc a b,
      positiveCountReal t +
          ∑ i, (if t < leftThreshold i then (1 : ℝ) else 0) ≤
        positiveCountReal b := by
    intro t ht
    let selected := {i : Fin slots // t < leftThreshold i}
    have hselected :=
      card_add_positiveMultiplicityCount_le_of_roots
        (ι := selected) (lower := t) (upper := b)
        (ha0.trans ht.1) ht.2
        (fun i => root i.val)
        (fun _ _ h => Subtype.ext (hinjective h))
        (fun i => hzero i.val)
        (fun i => (i.property.trans_le (hthreshold i.val).2.1))
        (fun i => (hrootRange i.val).2)
    have hcard : Fintype.card selected =
        ∑ i : Fin slots,
          if t < leftThreshold i then 1 else 0 := by
      rw [Fintype.card_subtype]
      simp
    rw [hcard] at hselected
    have hreal :
        ((∑ i : Fin slots,
            if t < leftThreshold i then 1 else 0 : Nat) : ℝ) +
            (positiveMultiplicityCount t : ℝ) ≤
          (positiveMultiplicityCount b : ℝ) := by
      exact_mod_cast hselected
    simpa only [positiveCountReal, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, add_comm] using hreal
  have hupperPoint : ∀ t ∈ Icc a b,
      positiveCountReal a +
          ∑ i, (if rightThreshold i < t then (1 : ℝ) else 0) ≤
        positiveCountReal t := by
    intro t ht
    let selected := {i : Fin slots // rightThreshold i < t}
    have hselected :=
      card_add_positiveMultiplicityCount_le_of_roots
        (ι := selected) (lower := a) (upper := t)
        ha0 ht.1
        (fun i => root i.val)
        (fun _ _ h => Subtype.ext (hinjective h))
        (fun i => hzero i.val)
        (fun i => (hrootRange i.val).1)
        (fun i => (hthreshold i.val).2.2.1.trans (i.property.le))
    have hcard : Fintype.card selected =
        ∑ i : Fin slots,
          if rightThreshold i < t then 1 else 0 := by
      rw [Fintype.card_subtype]
      simp
    rw [hcard] at hselected
    have hreal :
        ((∑ i : Fin slots,
            if rightThreshold i < t then 1 else 0 : Nat) : ℝ) +
            (positiveMultiplicityCount a : ℝ) ≤
          (positiveMultiplicityCount t : ℝ) := by
      exact_mod_cast hselected
    simpa only [positiveCountReal, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, add_comm] using hreal
  constructor
  · have hsumIntegrable : IntervalIntegrable
        (fun t : ℝ => ∑ i,
          (if t < leftThreshold i then (1 : ℝ) else 0)) volume a b := by
      have hsum := IntervalIntegrable.sum Finset.univ (fun i _ =>
        intervalIntegrable_reverseStep (multiplicity := (1 : ℝ)) habLe
          ⟨(hthreshold i).1, (hthreshold i).2.1.trans
            ((hrootRange i).2)⟩)
      apply hsum.congr
      intro t _
      simp only [Finset.sum_apply]
    have hreverseIntegrable (i : Fin slots) : IntervalIntegrable
        (fun t : ℝ => if t < leftThreshold i then (1 : ℝ) else 0)
        volume a b := by
      exact intervalIntegrable_reverseStep habLe
        ⟨(hthreshold i).1, (hthreshold i).2.1.trans (hrootRange i).2⟩
    have hleftIntegrable :=
      hcountMono.intervalIntegrable.add hsumIntegrable
    have hconstIntegrable : IntervalIntegrable
        (fun _t : ℝ => positiveCountReal b) volume a b :=
      intervalIntegrable_const
    have hint := intervalIntegral.integral_mono_on habLe hleftIntegrable
      hconstIntegrable hlowerPoint
    rw [intervalIntegral.integral_add hcountMono.intervalIntegrable
      hsumIntegrable,
      intervalIntegral.integral_finsetSum] at hint
    · have hsumIntegral :
          (∑ i : Fin slots,
            ∫ t in a..b,
              (if t < leftThreshold i then (1 : ℝ) else 0)) =
            ∑ i : Fin slots, (leftThreshold i - a) := by
          apply Finset.sum_congr rfl
          intro i _
          simpa using intervalIntegral_reverseStep
            (multiplicity := (1 : ℝ)) habLe
            ⟨(hthreshold i).1,
              (hthreshold i).2.1.trans (hrootRange i).2⟩
      rw [hsumIntegral] at hint
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      simpa [mul_comm] using hint
    · intro i _
      exact hreverseIntegrable i
  · have hstair := intervalIntegral_staircase
      (N := positiveCountReal) (t0 := a) (h := b - a)
      rightThreshold (fun _ => 1) (sub_pos.mpr hab)
      (fun i => (hthreshold i).2.2.2 |> fun hright =>
        ⟨(hthreshold i).1.trans
            ((hthreshold i).2.1.trans (hthreshold i).2.2.1),
          by simpa using hright⟩)
    have hstairIntegrable := intervalIntegrable_staircase
      (N := positiveCountReal) (t0 := a) (h := b - a)
      rightThreshold (fun _ => 1)
    have hint := intervalIntegral.integral_mono_on habLe
      (by simpa [show a + (b - a) = b by ring] using hstairIntegrable)
      hcountMono.intervalIntegrable hupperPoint
    rw [show a + (b - a) = b by ring] at hstair
    rw [hstair] at hint
    simpa using hint

/-! ## Exact source-event specialization -/

/-- A checked named stream whose endpoint intervals denote `hardyZ` proves
the two conservative integral staircases with *exactly* the source event
weights.  In particular, a multiplicity-two event contributes two distinct
selected roots and two copies of its outer conservative cell; no simplicity
claim is introduced here. -/
theorem streamFlankIntegralInequalities
    (artifact : BlockArtifact) (kind : StreamKind) (stream : Stream)
    (hstream : stream.checkRecords kind = true)
    (hfamily : (artifact.bracketFamily stream).check = true)
    (hencloses : ∀ i,
      (artifact.bracketFamily stream).entries i |>.EnclosesEndpoints hardyZ)
    (ha0 : 0 ≤
      ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ)) :
    (let a := ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ)
     let b := ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ)
     let bounds := expandedEventBounds stream.events
     ( ∫ t in a..b, positiveCountReal t) +
          (((((bounds.map fun cell =>
            cell.1 - (kind.lowerSample : ℚ)).sum * sourceSpacing : ℚ)) : ℝ)) ≤
        (b - a) * positiveCountReal b ∧
       (b - a) * positiveCountReal a +
          (((((bounds.map fun cell =>
            (kind.upperSample : ℚ) - cell.2).sum * sourceSpacing : ℚ)) : ℝ)) ≤
        ∫ t in a..b, positiveCountReal t) := by
  classical
  dsimp only
  let bounds := expandedEventBounds stream.events
  have hrelation := Stream.brackets_forall₂_expandedEventBounds
    kind stream hstream
  have hlength : stream.brackets.length = bounds.length := by
    exact hrelation.length_eq
  obtain ⟨certificate, hendpoints⟩ :=
    (artifact.bracketFamily stream).exists_touchingZeroCertificate
      hfamily hencloses
  let selection := Classical.choice
    (certificate.exists_rootSelection (fun _ => continuous_hardyZ.continuousOn))
  let eventIndex : Fin stream.brackets.length → Fin bounds.length :=
    Fin.cast hlength
  let leftThreshold : Fin stream.brackets.length → ℝ := fun i =>
    ((artifact.sampleOrdinate (bounds.get (eventIndex i)).1 : ℚ) : ℝ)
  let rightThreshold : Fin stream.brackets.length → ℝ := fun i =>
    ((artifact.sampleOrdinate (bounds.get (eventIndex i)).2 : ℚ) : ℝ)
  have hrelationAt (i : Fin stream.brackets.length) :
      (bounds.get (eventIndex i)).1 ≤
          (stream.brackets.get i).lowerOffset ∧
        (stream.brackets.get i).upperOffset ≤
          (bounds.get (eventIndex i)).2 := by
    exact hrelation.get i.isLt (by
      rw [← hlength]
      exact i.isLt)
  have hcellRange (i : Fin stream.brackets.length) :
      (kind.lowerSample : ℚ) ≤ (bounds.get (eventIndex i)).1 ∧
        (bounds.get (eventIndex i)).1 <
            (bounds.get (eventIndex i)).2 ∧
        (bounds.get (eventIndex i)).2 ≤
            (kind.upperSample : ℚ) := by
    apply Stream.expandedEventBounds_range_of_checkRecords
      kind stream hstream
    exact List.get_mem bounds (eventIndex i)
  have habQ : artifact.sampleOrdinate kind.lowerSample <
      artifact.sampleOrdinate kind.upperSample := by
    cases kind <;>
      norm_num [BlockArtifact.sampleOrdinate, StreamKind.lowerSample,
        StreamKind.upperSample, sourceSpacing] <;> linarith
  have hab :
      ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) <
        ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) := by
    exact_mod_cast habQ
  have hthreshold (i : Fin stream.brackets.length) :
      ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) ≤
          leftThreshold i ∧
        leftThreshold i ≤ selection.point i ∧
        selection.point i ≤ rightThreshold i ∧
        rightThreshold i ≤
          ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) := by
    have hleftRangeQ := sampleOrdinate_mono artifact (hcellRange i).1
    have hleftBracketQ := sampleOrdinate_mono artifact (hrelationAt i).1
    have hrightBracketQ := sampleOrdinate_mono artifact (hrelationAt i).2
    have hrightRangeQ := sampleOrdinate_mono artifact (hcellRange i).2.2
    have hleftRange :
        ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) ≤
          leftThreshold i := by
      change ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) ≤
        ((artifact.sampleOrdinate (bounds.get (eventIndex i)).1 : ℚ) : ℝ)
      exact_mod_cast hleftRangeQ
    have hleftBracket : leftThreshold i ≤
        (((artifact.bracketFamily stream).entries i).lower : ℝ) := by
      change
        ((artifact.sampleOrdinate (bounds.get (eventIndex i)).1 : ℚ) : ℝ) ≤
          ((artifact.sampleOrdinate
            (stream.brackets.get i).lowerOffset : ℚ) : ℝ)
      exact_mod_cast hleftBracketQ
    have hrightBracket :
        (((artifact.bracketFamily stream).entries i).upper : ℝ) ≤
          rightThreshold i := by
      change
        ((artifact.sampleOrdinate
            (stream.brackets.get i).upperOffset : ℚ) : ℝ) ≤
          ((artifact.sampleOrdinate
            (bounds.get (eventIndex i)).2 : ℚ) : ℝ)
      exact_mod_cast hrightBracketQ
    have hrightRange : rightThreshold i ≤
        ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) := by
      change
        ((artifact.sampleOrdinate (bounds.get (eventIndex i)).2 : ℚ) : ℝ) ≤
          ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ)
      exact_mod_cast hrightRangeQ
    have hleftRoot : leftThreshold i < selection.point i := by
      apply hleftBracket.trans_lt
      rw [← (hendpoints i).1]
      exact (selection.mem_interior i).1
    have hrootRight : selection.point i < rightThreshold i := by
      apply (selection.mem_interior i).2.trans_le
      rw [(hendpoints i).2]
      exact hrightBracket
    exact ⟨hleftRange, hleftRoot.le, hrootRight.le, hrightRange⟩
  have hrootRange (i : Fin stream.brackets.length) :
      ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) <
          selection.point i ∧
        selection.point i ≤
          ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) := by
    exact ⟨(hthreshold i).1.trans_lt (by
      have hleftBracket : leftThreshold i ≤
          (((artifact.bracketFamily stream).entries i).lower : ℝ) := by
        change
          ((artifact.sampleOrdinate
              (bounds.get (eventIndex i)).1 : ℚ) : ℝ) ≤
            ((artifact.sampleOrdinate
              (stream.brackets.get i).lowerOffset : ℚ) : ℝ)
        exact_mod_cast sampleOrdinate_mono artifact (hrelationAt i).1
      exact hleftBracket.trans_lt (by
        rw [← (hendpoints i).1]
        exact (selection.mem_interior i).1)),
      (hthreshold i).2.2.1.trans (hthreshold i).2.2.2⟩
  have hraw := flankIntegralInequalities_of_roots ha0 hab
    selection.point leftThreshold rightThreshold selection.injective
    selection.is_zero hrootRange hthreshold
  have hsumByBounds (g : ℚ × ℚ → ℚ) :
      (∑ i : Fin stream.brackets.length,
          g (bounds.get (eventIndex i))) = (bounds.map g).sum := by
    calc
      (∑ i : Fin stream.brackets.length,
          g (bounds.get (eventIndex i))) =
          ∑ j : Fin bounds.length, g (bounds.get j) := by
            exact Equiv.sum_comp
              (Fin.castOrderIso hlength).toEquiv
                (fun j => g (bounds.get j))
      _ = (List.ofFn (fun j : Fin bounds.length =>
            g (bounds.get j))).sum := List.sum_ofFn.symm
      _ = (bounds.map g).sum := by
        change (List.ofFn (g ∘ bounds.get)).sum = (bounds.map g).sum
        rw [← List.map_ofFn, List.ofFn_get]
  have hleftTerm (i : Fin stream.brackets.length) :
      leftThreshold i -
          ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ) =
        ((((bounds.get (eventIndex i)).1 -
            (kind.lowerSample : ℚ)) * sourceSpacing : ℚ) : ℝ) := by
    unfold leftThreshold BlockArtifact.sampleOrdinate
    norm_cast
    ring
  have hrightTerm (i : Fin stream.brackets.length) :
      ((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) -
          rightThreshold i =
        ((((kind.upperSample : ℚ) -
            (bounds.get (eventIndex i)).2) * sourceSpacing : ℚ) : ℝ) := by
    unfold rightThreshold BlockArtifact.sampleOrdinate
    norm_cast
    ring
  have hleftSum :
      ∑ i : Fin stream.brackets.length,
          (leftThreshold i -
            ((artifact.sampleOrdinate kind.lowerSample : ℚ) : ℝ)) =
        (((((bounds.map fun cell =>
          cell.1 - (kind.lowerSample : ℚ)).sum * sourceSpacing : ℚ)) : ℝ)) := by
    rw [Finset.sum_congr rfl (fun i _ => hleftTerm i)]
    have hq :
        (∑ i : Fin stream.brackets.length,
            ((bounds.get (eventIndex i)).1 -
              (kind.lowerSample : ℚ)) * sourceSpacing) =
          (bounds.map (fun cell =>
              cell.1 - (kind.lowerSample : ℚ))).sum * sourceSpacing := by
      rw [← Finset.sum_mul,
        hsumByBounds (fun cell =>
          cell.1 - (kind.lowerSample : ℚ))]
    exact_mod_cast hq
  have hrightSum :
      ∑ i : Fin stream.brackets.length,
          (((artifact.sampleOrdinate kind.upperSample : ℚ) : ℝ) -
            rightThreshold i) =
        (((((bounds.map fun cell =>
          (kind.upperSample : ℚ) - cell.2).sum * sourceSpacing : ℚ)) : ℝ)) := by
    rw [Finset.sum_congr rfl (fun i _ => hrightTerm i)]
    have hq :
        (∑ i : Fin stream.brackets.length,
            ((kind.upperSample : ℚ) -
              (bounds.get (eventIndex i)).2) * sourceSpacing) =
          (bounds.map (fun cell =>
              (kind.upperSample : ℚ) - cell.2)).sum * sourceSpacing := by
      rw [← Finset.sum_mul,
        hsumByBounds (fun cell =>
          (kind.upperSample : ℚ) - cell.2)]
    exact_mod_cast hq
  rwa [hleftSum, hrightSum] at hraw

/-- The signed integer carried by the lower Turing input denotes exactly the
negative left-staircase area obtained from the accepted flank event cells. -/
theorem lowerFlankWeight_denotation
    (artifact : BlockArtifact)
    (hstream : artifact.leftFlank.checkRecords .leftFlank = true) :
    (((artifact.lowerTuringWindow.input.leftWeight : ℚ) *
          artifact.lowerTuringWindow.input.delta : ℚ) : ℝ) =
      -((((expandedEventBounds artifact.leftFlank.events).map fun cell =>
          cell.1 - (StreamKind.leftFlank.lowerSample : ℚ)).sum *
            sourceSpacing : ℚ) : ℝ) := by
  have hsum := Stream.expandedEventBounds_left_sum
    .leftFlank artifact.leftFlank hstream
  change
    ((((-(((artifact.leftFlank.events.map
          (IsolationEvent.toGrid .leftFlank)).map
            TuringGridEvent.leftMagnitude).sum : ℤ) : ℚ) *
        sourceSpacing : ℚ) : ℝ)) = _
  norm_num only [Int.cast_neg, Int.cast_natCast]
  rw [← hsum]
  norm_cast
  ring

/-- The signed integer carried by the upper Turing input denotes exactly the
right-staircase area obtained from the accepted flank event cells. -/
theorem upperFlankWeight_denotation
    (artifact : BlockArtifact)
    (hstream : artifact.rightFlank.checkRecords .rightFlank = true) :
    (((artifact.upperTuringWindow.input.rightWeight : ℚ) *
          artifact.upperTuringWindow.input.delta : ℚ) : ℝ) =
      ((((expandedEventBounds artifact.rightFlank.events).map fun cell =>
          (StreamKind.rightFlank.upperSample : ℚ) - cell.2).sum *
            sourceSpacing : ℚ) : ℝ) := by
  have hsum := Stream.expandedEventBounds_right_sum
    .rightFlank artifact.rightFlank hstream
  change
    (((((((artifact.rightFlank.events.map
          (IsolationEvent.toGrid .rightFlank)).map
            (TuringGridEvent.rightMagnitude
              StreamKind.rightFlank.spanSteps)).sum : ℤ) : ℚ) *
        sourceSpacing : ℚ) : ℝ)) = _
  norm_num only [Int.cast_natCast]
  rw [← hsum]

/-- The three checked Hardy-Z endpoint streams themselves supply all flank
staircase evidence needed by the one-sided Turing theorem.  There is no
separate trusted assertion that the source's signed weights bound an
integral: that fact is derived here from the same strict brackets. -/
theorem artifactFlankIntegralEvidence
    (artifact : BlockArtifact) (hcheck : artifact.check = true)
    (endpoints : artifact.EndpointRealization hardyZ) :
    FlankIntegralEvidence artifact.lowerTuringWindow.input
      artifact.upperTuringWindow.input := by
  have hleftStream :
      artifact.leftFlank.checkRecords .leftFlank = true := by
    simp only [BlockArtifact.check, Bool.and_eq_true] at hcheck
    tauto
  have hrightStream :
      artifact.rightFlank.checkRecords .rightFlank = true := by
    simp only [BlockArtifact.check, Bool.and_eq_true] at hcheck
    tauto
  have hcomponents := artifact.checked_components hcheck
  have hgeometry := artifact.geometry_of_check hcheck
  have hheightLower : 21 ≤ artifact.heightLower := by
    rw [hgeometry.2.1]
    unfold BlockArtifact.expectedHeightLower sourceLower
    omega
  rcases artifact.source_range_coordinates hcheck with
    ⟨_mainLower, _mainUpper, hleftLower, hleftUpper,
      hrightLower, hrightUpper⟩
  have hleftNonnegative :
      0 ≤ ((artifact.sampleOrdinate
        StreamKind.leftFlank.lowerSample : ℚ) : ℝ) := by
    rw [hleftLower]
    have hq : (0 : ℚ) ≤ (artifact.heightLower : ℚ) - 21 := by
      apply sub_nonneg.mpr
      exact_mod_cast hheightLower
    exact_mod_cast hq
  have hrightNonnegative :
      0 ≤ ((artifact.sampleOrdinate
        StreamKind.rightFlank.lowerSample : ℚ) : ℝ) := by
    rw [hrightLower]
    positivity
  have hleft := streamFlankIntegralInequalities artifact .leftFlank
    artifact.leftFlank hleftStream hcomponents.2.1
      (BlockArtifact.Stream.EnclosesEndpointRecords.familyEncloses
        endpoints.leftFlank)
      hleftNonnegative
  have hright := streamFlankIntegralInequalities artifact .rightFlank
    artifact.rightFlank hrightStream hcomponents.2.2.1
      (BlockArtifact.Stream.EnclosesEndpointRecords.familyEncloses
        endpoints.rightFlank)
      hrightNonnegative
  dsimp only at hleft hright
  rw [hleftLower, hleftUpper] at hleft
  rw [hrightLower, hrightUpper] at hright
  have hleftWeight := lowerFlankWeight_denotation artifact hleftStream
  have hrightWeight := upperFlankWeight_denotation artifact hrightStream
  constructor
  · change
      (∫ t in (((artifact.heightLower : ℚ) - 21 : ℚ) : ℝ)..
          (artifact.heightLower : ℝ), positiveCountReal t) -
          ((((artifact.lowerTuringWindow.input.leftWeight : ℤ) : ℚ) *
            artifact.lowerTuringWindow.input.delta : ℚ) : ℝ) ≤
        (((artifact.heightLower : ℚ) -
            ((artifact.heightLower : ℚ) - 21) : ℚ) : ℝ) *
          positiveCountReal (artifact.heightLower : ℝ)
    rw [hleftWeight]
    push_cast at hleft ⊢
    linarith [hleft.1]
  · change
      ((((artifact.heightUpper : ℚ) + 21 : ℚ) -
          artifact.heightUpper : ℚ) : ℝ) *
            positiveCountReal (artifact.heightUpper : ℝ) +
          ((((artifact.upperTuringWindow.input.rightWeight : ℤ) : ℚ) *
            artifact.upperTuringWindow.input.delta : ℚ) : ℝ) ≤
        ∫ t in (artifact.heightUpper : ℝ)..
          (((artifact.heightUpper : ℚ) + 21 : ℚ) : ℝ),
            positiveCountReal t
    rw [hrightWeight]
    push_cast at hright ⊢
    exact hright.2

end SparkInterval.Zeta.PT21FlankStaircaseDenotation

end
