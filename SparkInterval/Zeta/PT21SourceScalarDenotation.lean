/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.Exp
import SparkInterval.Certified.HighPrecisionPi
import SparkInterval.Zeta.PT21OneSidedTuringDenotation

/-!
# Verified source formulas for the PT21 Turing scalar packets

The PT21 source emits four Arb intervals for each 21-unit Turing window:
`pi`, `log_pi`, `St_int`, and the `im_int` approximation to the integrated
Gamma phase.  This module gives those literal source formulas an executable
exact-rational checker.

All elementary evaluations are re-certified from proved Taylor bounds:

* Machin's identity encloses pi;
* logarithms are checked by rational exponential witnesses;
* the large arctangent in `im_int1` is reduced to a small reciprocal; and
* exact interval arithmetic composes the literal `im_int1` expression.

The sole analytic input left visible is `PhaseApproximationBridge`: the
published Stirling remainder saying that the literal `im_int` approximation,
widened by `(b-a)/(3a)`, contains the integral of the chosen continuous
Riemann--Siegel phase after restoring its `-(t/2) log pi` term.  That is an
analytic theorem, not a finite-computation claim.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceScalarDenotation

universe u v w x

open MeasureTheory
open SparkInterval.Certificate
open SparkInterval.Certified
open PT21OneSidedTuringDenotation

/-! ## Exact source formulas -/

/-- Literal real expression computed by `zeta_arb/turing.c::im_int1`. -/
def sourceImInt1 (t : ℝ) : ℝ :=
  -(t / 4) * Real.arctan (4 * t) - (3 / 4) * t ^ 2 +
    Real.log (16 * t ^ 2 + 1) / 32 - 1 / 64 +
    (t ^ 2 + 1 / 16) * Real.log (t ^ 2 + 1 / 16) / 4

/-- Center of the literal source `im_int` enclosure. -/
def sourceImIntApprox (input : TuringWindowInput) : ℝ :=
  2 * (sourceImInt1 ((input.b : ℝ) / 2) -
    sourceImInt1 ((input.a : ℝ) / 2))

/-- Exact rational source remainder radius `(b-a)/(3a)`. -/
def sourceImIntError (input : TuringWindowInput) : ℚ :=
  (input.b - input.a) / (3 * input.a)

/-- The Gamma-phase integral required to turn the source's log-pi and
`im_int` fields into the integral of a continuous Riemann--Siegel phase. -/
def phaseGammaIntegral (theta : ℝ → ℝ) (input : TuringWindowInput) : ℝ :=
  (∫ t in (input.a : ℝ)..(input.b : ℝ), theta t) -
    (((-(input.a + input.b) / 4 : ℚ) : ℝ) * Real.log Real.pi *
      ((input.b - input.a : ℚ) : ℝ))

/-- The exact analytic Stirling/branch statement used by the source scalar
checker.  It is global and reusable across every PT21 block. -/
structure PhaseApproximationBridge (theta : ℝ → ℝ) : Prop where
  imInt : ∀ input : TuringWindowInput,
    (1 : ℚ) ≤ input.a → input.a < input.b →
    |phaseGammaIntegral theta input - sourceImIntApprox input| ≤
      (sourceImIntError input : ℝ)

/-! ## Small executable interval helpers -/

def intervalCovers (outer inner : RatInterval) : Bool :=
  decide (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi)

theorem intervalCovers_containsReal
    {outer inner : RatInterval} (hcover : intervalCovers outer inner = true)
    {x : ℝ} (hinner : inner.ContainsReal x) : outer.ContainsReal x := by
  rw [intervalCovers, decide_eq_true_eq] at hcover
  constructor
  · exact (Rat.cast_le.mpr hcover.1).trans hinner.1
  · exact hinner.2.trans (Rat.cast_le.mpr hcover.2)

/-- More accurate, still untrusted, logarithm guess than the generic short
guess.  Soundness comes only from the subsequent `logSearch` check. -/
def atanhLogPartial (terms : Nat) (u : ℚ) : ℚ :=
  2 * ∑ k ∈ Finset.range terms, u ^ (2 * k + 1) / ((2 * k + 1 : Nat) : ℚ)

def sourceLogGuess (terms : Nat) (x : ℚ) : ℚ :=
  if x ≤ 0 then 0
  else
    let e : ℤ := (Nat.log 2 x.num.toNat : ℤ) - (Nat.log 2 x.den : ℤ)
    let m : ℚ := x / (2 : ℚ) ^ e
    let u : ℚ := (m - 1) / (m + 1)
    (e : ℚ) * atanhLogPartial terms (1 / 3) + atanhLogPartial terms u

def sourceExpTerms : Nat := 96
def sourceLogScale : Nat := 6
def sourceLogPrecision : Nat := 256
def sourceLogGuessTerms : Nat := 96
def sourceLogFuel : Nat := 16
def sourceAtanTerms : Nat := 96

/-- Deterministic high-precision logarithm witness search. -/
def sourceLogInterval (x : ℚ) : Option RatInterval :=
  if 0 < x then
    logSearch sourceExpTerms sourceLogScale sourceLogPrecision x
      (sourceLogGuess sourceLogGuessTerms x) sourceLogFuel (1 / 2 ^ 128)
  else none

theorem sourceLogInterval_containsReal {x : ℚ} {I : RatInterval}
    (hx : 0 < x) (h : sourceLogInterval x = some I) :
    I.ContainsReal (Real.log (x : ℝ)) := by
  rw [sourceLogInterval, if_pos hx] at h
  exact logSearch_sound (by norm_num [sourceExpTerms]) hx _ _ h

/-- Logarithm of an already certified positive interval, by monotonicity. -/
def sourceLogOfInterval (input : RatInterval) : Option RatInterval := do
  let lower ← sourceLogInterval input.lo
  let upper ← sourceLogInterval input.hi
  pure ⟨lower.lo, upper.hi⟩

theorem sourceLogOfInterval_containsReal
    {input output : RatInterval} (hpositive : 0 < input.lo)
    (hresult : sourceLogOfInterval input = some output)
    {x : ℝ} (hx : input.ContainsReal x) :
    output.ContainsReal (Real.log x) := by
  unfold sourceLogOfInterval at hresult
  cases hlower : sourceLogInterval input.lo with
  | none => simp [hlower] at hresult
  | some lower =>
      cases hupper : sourceLogInterval input.hi with
      | none => simp [hlower, hupper] at hresult
      | some upper =>
          simp [hlower, hupper] at hresult
          subst output
          have hlowerReal := sourceLogInterval_containsReal hpositive hlower
          have hinputValid : input.lo ≤ input.hi := by
            exact_mod_cast hx.1.trans hx.2
          have hupperPositive : 0 < input.hi := hpositive.trans_le hinputValid
          have hupperReal := sourceLogInterval_containsReal hupperPositive hupper
          have hlowerPositiveReal : (0 : ℝ) < (input.lo : ℝ) := by
            exact_mod_cast hpositive
          have hxpositive : (0 : ℝ) < x :=
            hlowerPositiveReal.trans_le hx.1
          exact ⟨hlowerReal.1.trans (Real.log_le_log
              hlowerPositiveReal hx.1),
            (Real.log_le_log hxpositive hx.2).trans hupperReal.2⟩

/-- High-precision enclosure of `atan q` for the large positive arguments
occurring in `im_int1`. -/
def sourceAtanLarge (q : ℚ) : RatInterval :=
  ((RatInterval.point (1 / 2)).mul rootPiInterval).sub
    (atanSmall sourceAtanTerms (1 / q))

theorem sourceAtanLarge_containsReal {q : ℚ} (hq : 2 ≤ q) :
    (sourceAtanLarge q).ContainsReal (Real.arctan (q : ℝ)) := by
  have hqpos : (0 : ℚ) < q := lt_of_lt_of_le (by norm_num) hq
  have hinv : |1 / q| ≤ (1 / 2 : ℚ) := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hqpos]
    linarith
  have hsmall := atanSmall_containsReal (terms := sourceAtanTerms) hinv
  have hhalfPi := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (1 / 2 : ℚ))
    rootPiInterval_containsReal
  have hcombined := RatInterval.sub_containsReal hhalfPi hsmall
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hidentity : (((1 / 2 : ℚ) : ℝ) * Real.pi) -
      Real.arctan (((1 / q : ℚ) : ℝ)) = Real.arctan (q : ℝ) := by
    have harctan := Real.arctan_inv_of_pos hqposR
    have hhalf : (((1 / 2 : ℚ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
    have hinvCast : (((1 / q : ℚ) : ℝ)) = ((q : ℝ))⁻¹ := by
      push_cast
      simp only [div_eq_mul_inv, one_mul]
    rw [hhalf, hinvCast, harctan]
    ring
  rwa [hidentity] at hcombined

/-! ## Exact interval replay of `im_int1` -/

/-- Exact interval-arithmetic composition after the two logarithm enclosures
have been obtained. -/
def sourceImInt1Combine (t : ℚ) (logFirst logSecond : RatInterval) :
    RatInterval :=
  ((RatInterval.point (-t / 4)).mul (sourceAtanLarge (4 * t))).add
    (RatInterval.point (-(3 / 4) * t ^ 2)) |>.add
    ((RatInterval.point (1 / 32)).mul logFirst) |>.add
    (RatInterval.point (-1 / 64)) |>.add
    ((RatInterval.point (1 / 4)).mul
      ((RatInterval.point (t ^ 2 + 1 / 16)).mul logSecond))

def sourceImInt1Interval (t : ℚ) : Option RatInterval := do
  let logFirst ← sourceLogInterval (16 * t ^ 2 + 1)
  let logSecond ← sourceLogInterval (t ^ 2 + 1 / 16)
  pure (sourceImInt1Combine t logFirst logSecond)

theorem sourceImInt1Interval_containsReal
    {t : ℚ} (ht : 1 ≤ t) {output : RatInterval}
    (hresult : sourceImInt1Interval t = some output) :
    output.ContainsReal (sourceImInt1 (t : ℝ)) := by
  cases hfirst : sourceLogInterval (16 * t ^ 2 + 1) with
  | none => simp [sourceImInt1Interval, hfirst] at hresult
  | some logFirst =>
      cases hsecond : sourceLogInterval (t ^ 2 + 1 / 16) with
      | none =>
          have hsecond' :
              sourceLogInterval (t ^ 2 + (16 : ℚ)⁻¹) = none := by
            simpa [div_eq_mul_inv] using hsecond
          simp [sourceImInt1Interval, hfirst, hsecond'] at hresult
      | some logSecond =>
          have hsecond' :
              sourceLogInterval (t ^ 2 + (16 : ℚ)⁻¹) = some logSecond := by
            simpa [div_eq_mul_inv] using hsecond
          have houtput : sourceImInt1Combine t logFirst logSecond = output := by
            simpa [sourceImInt1Interval, hfirst, hsecond'] using hresult
          subst output
          have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
          have hfirstPos : (0 : ℚ) < 16 * t ^ 2 + 1 := by positivity
          have hsecondPos : (0 : ℚ) < t ^ 2 + 1 / 16 := by positivity
          have hlogFirst := sourceLogInterval_containsReal hfirstPos hfirst
          have hlogSecond := sourceLogInterval_containsReal hsecondPos hsecond
          have hatan := sourceAtanLarge_containsReal
            (q := 4 * t) (by nlinarith)
          have hterm1 := RatInterval.mul_containsReal
            (RatInterval.point_containsReal (-t / 4)) hatan
          have hterm2 := RatInterval.point_containsReal (-(3 / 4) * t ^ 2)
          have hterm3 := RatInterval.mul_containsReal
            (RatInterval.point_containsReal (1 / 32)) hlogFirst
          have hterm4 := RatInterval.point_containsReal (-1 / 64)
          have hterm5 := RatInterval.mul_containsReal
            (RatInterval.point_containsReal (1 / 4))
            (RatInterval.mul_containsReal
              (RatInterval.point_containsReal (t ^ 2 + 1 / 16)) hlogSecond)
          have hsum := RatInterval.add_containsReal
            (RatInterval.add_containsReal
              (RatInterval.add_containsReal
                (RatInterval.add_containsReal hterm1 hterm2) hterm3) hterm4)
            hterm5
          convert hsum using 1 <;>
            simp only [sourceImInt1Combine, sourceImInt1] <;> push_cast <;> ring

/-- Exact interval replay of the center of `im_int`. -/
def sourceImIntApproxInterval (input : TuringWindowInput) :
    Option RatInterval := do
  let lower ← sourceImInt1Interval (input.a / 2)
  let upper ← sourceImInt1Interval (input.b / 2)
  pure ((RatInterval.point 2).mul (upper.sub lower))

theorem sourceImIntApproxInterval_containsReal
    {input : TuringWindowInput} (ha : (2 : ℚ) ≤ input.a)
    (hab : input.a < input.b) {output : RatInterval}
    (hresult : sourceImIntApproxInterval input = some output) :
    output.ContainsReal (sourceImIntApprox input) := by
  cases hlower : sourceImInt1Interval (input.a / 2) with
  | none => simp [sourceImIntApproxInterval, hlower] at hresult
  | some lower =>
      cases hupper : sourceImInt1Interval (input.b / 2) with
      | none =>
          simp [sourceImIntApproxInterval, hlower, hupper] at hresult
      | some upper =>
          have houtput : (RatInterval.point 2).mul (upper.sub lower) =
              output := by
            simpa [sourceImIntApproxInterval, hlower, hupper] using hresult
          subst output
          have hhalfA : (1 : ℚ) ≤ input.a / 2 := by linarith
          have hhalfB : (1 : ℚ) ≤ input.b / 2 := by linarith
          have hlowerReal := sourceImInt1Interval_containsReal hhalfA hlower
          have hupperReal := sourceImInt1Interval_containsReal hhalfB hupper
          have hsub := RatInterval.sub_containsReal hupperReal hlowerReal
          have hmul := RatInterval.mul_containsReal
            (RatInterval.point_containsReal (2 : ℚ)) hsub
          convert hmul using 1 <;>
            simp only [sourceImIntApprox] <;> push_cast <;> ring

/-! ## Complete scalar-packet replay -/

structure DerivedIntervals where
  pi : RatInterval
  logPi : RatInterval
  sBound : RatInterval
  imApprox : RatInterval

/-- Generic three-way optional composition.  Its soundness theorem below is
proved once over variables, so instantiating it never normalizes a concrete
rational search while the kernel checks a denotation proof. -/
def optionZipWith3 {α β γ δ : Type*} (f : α → β → γ → δ)
    (oa : Option α) (ob : Option β) (oc : Option γ) : Option δ :=
  match oa with
  | none => none
  | some a =>
      match ob with
      | none => none
      | some b =>
          match oc with
          | none => none
          | some c => some (f a b c)

structure OptionZipWith3Success {α : Type u} {β : Type v}
    {γ : Type w} {δ : Type x}
    (f : α → β → γ → δ) (oa : Option α) (ob : Option β)
    (oc : Option γ) (output : δ) : Type (max u v w x) where
  a : α
  b : β
  c : γ
  oa_eq : oa = some a
  ob_eq : ob = some b
  oc_eq : oc = some c
  output_eq : output = f a b c

def optionZipWith3_eq_some {α β γ δ : Type*}
    {f : α → β → γ → δ} {oa : Option α} {ob : Option β}
    {oc : Option γ} {output : δ}
    (h : optionZipWith3 f oa ob oc = some output) :
    OptionZipWith3Success f oa ob oc output := by
  cases oa with
  | none => simp [optionZipWith3] at h
  | some a =>
      cases ob with
      | none => simp [optionZipWith3] at h
      | some b =>
          cases oc with
          | none => simp [optionZipWith3] at h
          | some c =>
              have hout : output = f a b c := by
                have heq : f a b c = output := Option.some.inj (by
                  simpa [optionZipWith3] using h)
                exact heq.symm
              exact ⟨a, b, c, rfl, rfl, rfl, hout⟩

def derive (input : TuringWindowInput) : Option DerivedIntervals :=
  optionZipWith3
    (fun logPi logB imApprox => {
      pi := rootPiInterval
      logPi := logPi
      sBound := (RatInterval.point (2067 / 1000)).add
        ((RatInterval.point (59 / 1000)).mul logB)
      imApprox := imApprox
    })
    (sourceLogOfInterval rootPiInterval)
    (sourceLogInterval input.b)
    (sourceImIntApproxInterval input)

def checkDerived (input : TuringWindowInput)
    (values : DerivedIntervals) : Bool :=
  intervalCovers input.pi values.pi &&
    intervalCovers input.logPi values.logPi &&
    intervalCovers input.sBound values.sBound &&
    intervalCovers input.imGammaIntegral
      (widen (sourceImIntError input) values.imApprox)

/-- A small generic wrapper keeps the proof of successful optional evaluation
symbolic: kernel checking never unfolds the expensive rational search. -/
def checkOption {α : Type*} (value : Option α) (predicate : α → Bool) : Bool :=
  match value with
  | none => false
  | some x => predicate x

structure CheckOptionSuccess {α : Type u}
    (value : Option α) (predicate : α → Bool) : Type u where
  output : α
  value_eq : value = some output
  predicate_eq : predicate output = true

def checkOption_eq_true {α : Type*} {value : Option α}
    {predicate : α → Bool}
    (h : checkOption value predicate = true) :
    CheckOptionSuccess value predicate := by
  cases value with
  | none => simp [checkOption] at h
  | some x => exact ⟨x, rfl, h⟩

def check (input : TuringWindowInput) : Bool :=
  checkOption (derive input) (checkDerived input)

/-- Fully proved finite meaning of a successful scalar replay. -/
structure ElementaryEnclosures (input : TuringWindowInput) : Type where
  imApprox : RatInterval
  pi_mem : input.pi.ContainsReal Real.pi
  logPi_mem : input.logPi.ContainsReal (Real.log Real.pi)
  sBound_mem : input.sBound.ContainsReal
    (2.067 + 0.059 * Real.log (input.b : ℝ))
  imApprox_mem : imApprox.ContainsReal (sourceImIntApprox input)
  imGammaCover : intervalCovers input.imGammaIntegral
    (widen (sourceImIntError input) imApprox) = true

def check_sound {input : TuringWindowInput}
    (ha : (2 : ℚ) ≤ input.a) (hab : input.a < input.b)
    (hcheck : check input = true) : ElementaryEnclosures input := by
  obtain ⟨values, hderive, hvalues⟩ :=
    checkOption_eq_true (value := derive input)
      (predicate := checkDerived input) hcheck
  have hderived := optionZipWith3_eq_some (by
    simpa only [derive] using hderive)
  obtain ⟨logPi, logB, imApprox, hlogPi, hlogB, him, rfl⟩ := hderived
  simp only [checkDerived, Bool.and_eq_true] at hvalues
  have hpi := rootPiInterval_containsReal
  have hpiPositive : (0 : ℚ) < rootPiInterval.lo := by
    unfold rootPiInterval rootPiLoQ
    positivity
  have hlogPiReal := sourceLogOfInterval_containsReal
    hpiPositive hlogPi hpi
  have hbpos : (0 : ℚ) < input.b := by linarith
  have hlogBReal := sourceLogInterval_containsReal hbpos hlogB
  have hsBoundInner := RatInterval.add_containsReal
    (RatInterval.point_containsReal (2067 / 1000 : ℚ))
    (RatInterval.mul_containsReal
      (RatInterval.point_containsReal (59 / 1000 : ℚ)) hlogBReal)
  have hsBound :
      input.sBound.ContainsReal
        (2.067 + 0.059 * Real.log (input.b : ℝ)) := by
    apply intervalCovers_containsReal hvalues.1.2
    convert hsBoundInner using 1 <;> norm_num
  exact {
    imApprox := imApprox
    pi_mem := intervalCovers_containsReal hvalues.1.1.1 hpi
    logPi_mem := intervalCovers_containsReal hvalues.1.1.2 hlogPiReal
    sBound_mem := hsBound
    imApprox_mem := sourceImIntApproxInterval_containsReal ha hab him
    imGammaCover := hvalues.2
  }

namespace ElementaryEnclosures

/-- Values with the literal mathematical meanings of the four source fields. -/
def values {input : TuringWindowInput} (finite : ElementaryEnclosures input)
    (theta : ℝ → ℝ) (bridge : PhaseApproximationBridge theta)
    (ha : (2 : ℚ) ≤ input.a) (hab : input.a < input.b) :
    input.Realization where
  sBound := 2.067 + 0.059 * Real.log (input.b : ℝ)
  logPi := Real.log Real.pi
  imGammaIntegral := phaseGammaIntegral theta input
  pi := Real.pi
  sBound_mem := finite.sBound_mem
  logPi_mem := finite.logPi_mem
  pi_mem := finite.pi_mem
  imGammaIntegral_mem := by
    apply intervalCovers_containsReal finite.imGammaCover
    apply widen_contains_of_abs_le finite.imApprox_mem
    exact bridge.imInt input (by linarith) hab

/-- The checked source formulas denote exactly the scalar realization needed
by the one-sided Turing theorem. -/
theorem scalarRealization
    {input : TuringWindowInput} (finite : ElementaryEnclosures input)
    {theta : ℝ → ℝ} (bridge : PhaseApproximationBridge theta)
    (ha : (2 : ℚ) ≤ input.a) (hab : input.a < input.b) :
    ScalarRealization input (finite.values theta bridge ha hab) theta := by
  constructor
  · unfold TuringWindowInput.Realization.common
    unfold TuringWindowInput.Realization.logTerm
    simp only [values, phaseGammaIntegral]
    rw [intervalIntegral.integral_div]
    rw [add_sub_cancel]
  · simp [values]

end ElementaryEnclosures

end SparkInterval.Zeta.PT21SourceScalarDenotation

end
