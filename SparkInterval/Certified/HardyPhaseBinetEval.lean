/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.Atan
import SparkInterval.Certified.Exp
import SparkInterval.Certified.HighDegreeSinCos

/-!
# Pure rational evaluation of a finite Binet phase

This is the computation layer for the unit-modulus Hardy phase.  It deliberately
does not know anything about `Gamma`, zeta zeros, receipts, or attestation.  It
computes the imaginary part of a finite Binet--Stirling expression using exact
rational interval arithmetic:

* `atanQ` encloses the arguments of right-half-plane complex numbers;
* `logInterval` encloses logarithms of their squared moduli;
* a finite fold encloses the imaginary parts of the Stirling steps;
* an explicit caller-visible radius widens the omitted Binet tail; and
* `sinCosTaylorInterval` turns the resulting angle interval into a complex
  rectangle on the unit circle.

The expensive finite fold appears only in the pure evaluator.  Every theorem is
symbolic in the truncation length, so compiling this file does not perform a
production endpoint computation.

The downstream analytic file proves that `binetTailRadius` bounds the omitted
tail of the repository's `logGammaB` and identifies the resulting exponential
with the exact Hardy phase.  Keeping that fact downstream prevents a numerical
certificate from silently asserting an analytic identity.
-/

set_option autoImplicit false

namespace SparkInterval.Certified

open SparkInterval.Certificate

/-- Parameters for the elementary interval primitives used by the Binet phase.
All fields affect only the pure computation; successful evaluation is sound for
every choice satisfying the explicit positive-term guards. -/
structure BinetPhaseEvalParams where
  expTerms : ℕ
  envExp : ℕ
  prec : ℕ
  atanTerms : ℕ
  atanHalvings : ℕ
  trigTerms : ℕ
  trigDepth : ℕ
  deriving Repr

/-- Squared modulus of the rational point `a + b i`. -/
def normSqQ (a b : ℚ) : ℚ := a * a + b * b

theorem normSqQ_pos_of_pos {a b : ℚ} (ha : 0 < a) :
    0 < normSqQ a b := by
  unfold normSqQ
  nlinarith [sq_nonneg b]

/-- The principal argument of a right-half-plane rational point, written in
the exact real form evaluated by `atanQ`. -/
noncomputable def positiveArgumentQ (a b : ℚ) : ℝ :=
  Real.arctan (((b / a : ℚ) : ℝ))

/-- `log ‖a+bi‖ = (1/2) log (a²+b²)`, in the exact real form evaluated
below. -/
noncomputable def logModulusQ (a b : ℚ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((normSqQ a b : ℚ) : ℝ)

/-- Imaginary part of one finite Stirling step at
`(k + 1/4) + (t/2)i`, expressed using only real `log` and `arctan`.

The formula is the imaginary coordinate of
`1 - (z+1/2)(log(z+1)-log z)`. -/
noncomputable def stirlingStepImQ (k : ℕ) (t : ℚ) : ℝ :=
  let a : ℚ := (k : ℚ) + 1 / 4
  let b : ℚ := t / 2
  let angleDelta := positiveArgumentQ (a + 1) b - positiveArgumentQ a b
  let modulusDelta :=
    (((1 / 2 : ℚ) : ℝ) *
      (Real.log ((normSqQ (a + 1) b : ℚ) : ℝ) -
        Real.log ((normSqQ a b : ℚ) : ℝ)))
  Neg.neg
    (((a + 1 / 2 : ℚ) : ℝ) * angleDelta + (b : ℝ) * modulusDelta)

/-- Imaginary part of the finite Binet leading term for `Gammaℝ` on the
critical line, before subtracting the Stirling-step prefix. -/
noncomputable def binetMainPhaseQ (t : ℚ) : ℝ :=
  let a : ℚ := 1 / 4
  let b : ℚ := t / 2
  ((-b : ℚ) : ℝ) * Real.log Real.pi +
    (((a - 1 / 2 : ℚ) : ℝ) * positiveArgumentQ a b) +
    ((b : ℝ) * (((1 / 2 : ℚ) : ℝ) *
      Real.log ((normSqQ a b : ℚ) : ℝ))) - (b : ℝ)

/-- Exact mathematical denotation of the finite Binet phase computation. -/
noncomputable def binetPhaseFiniteQ (N : ℕ) (t : ℚ) : ℝ :=
  binetMainPhaseQ t - ∑ k ∈ Finset.range N, stirlingStepImQ k t

/-! ## Elementary interval helpers -/

/-- Logarithm of a certified positive interval, by evaluating both endpoints.
The lower endpoint positivity is checked by the caller of the full evaluator. -/
def logOfInterval (p : BinetPhaseEvalParams) (input : RatInterval) :
    Option RatInterval := do
  let lower ← logInterval p.expTerms p.envExp p.prec input.lo
  let upper ← logInterval p.expTerms p.envExp p.prec input.hi
  pure ⟨lower.lo, upper.hi⟩

theorem logOfInterval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {input output : RatInterval} (hpositive : 0 < input.lo)
    (hresult : logOfInterval p input = some output)
    {x : ℝ} (hx : input.ContainsReal x) :
    output.ContainsReal (Real.log x) := by
  unfold logOfInterval at hresult
  cases hlower : logInterval p.expTerms p.envExp p.prec input.lo with
  | none => simp [hlower] at hresult
  | some lower =>
      cases hupper : logInterval p.expTerms p.envExp p.prec input.hi with
      | none => simp [hlower, hupper] at hresult
      | some upper =>
          simp [hlower, hupper] at hresult
          subst output
          have hlowerReal :=
            logInterval_containsReal hterms hpositive hlower
          have hinputValid : input.lo ≤ input.hi := by
            exact_mod_cast hx.1.trans hx.2
          have hupperPositive : 0 < input.hi :=
            hpositive.trans_le hinputValid
          have hupperReal :=
            logInterval_containsReal hterms hupperPositive hupper
          have hlowerPositiveReal : (0 : ℝ) < (input.lo : ℝ) := by
            exact_mod_cast hpositive
          have hxpositive : (0 : ℝ) < x :=
            hlowerPositiveReal.trans_le hx.1
          exact
            ⟨hlowerReal.1.trans (Real.log_le_log hlowerPositiveReal hx.1),
              (Real.log_le_log hxpositive hx.2).trans hupperReal.2⟩

/-- Certified `log π`, obtained from the proved rational `piInterval`. -/
def logPiEval (p : BinetPhaseEvalParams) : Option RatInterval :=
  logOfInterval p piInterval

theorem logPiEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {output : RatInterval} (houtput : logPiEval p = some output) :
    output.ContainsReal (Real.log Real.pi) := by
  exact logOfInterval_containsReal hterms (by norm_num [piInterval])
    houtput piInterval_containsReal

/-- Certified logarithm of the squared modulus of `a+bi`. -/
def logNormSqEval (p : BinetPhaseEvalParams) (a b : ℚ) :
    Option RatInterval :=
  logInterval p.expTerms p.envExp p.prec (normSqQ a b)

theorem logNormSqEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {a b : ℚ} (ha : 0 < a) {output : RatInterval}
    (houtput : logNormSqEval p a b = some output) :
    output.ContainsReal (Real.log ((normSqQ a b : ℚ) : ℝ)) :=
  logInterval_containsReal hterms (normSqQ_pos_of_pos ha) houtput

/-- Certified principal argument of the right-half-plane point `a+bi`. -/
def positiveArgumentEval (p : BinetPhaseEvalParams) (a b : ℚ) :
    Option RatInterval :=
  atanQ p.atanTerms p.atanHalvings (b / a)

theorem positiveArgumentEval_containsReal
    {p : BinetPhaseEvalParams} {a b : ℚ} {output : RatInterval}
    (houtput : positiveArgumentEval p a b = some output) :
    output.ContainsReal (positiveArgumentQ a b) := by
  exact atanQ_containsReal houtput

/-! ## The finite Stirling fold -/

/-- Exact interval evaluation of one imaginary Stirling step. -/
def stirlingStepImEval (p : BinetPhaseEvalParams) (k : ℕ) (t : ℚ) :
    Option RatInterval :=
  let a : ℚ := (k : ℚ) + 1 / 4
  let b : ℚ := t / 2
  match positiveArgumentEval p (a + 1) b,
      positiveArgumentEval p a b,
      logNormSqEval p (a + 1) b,
      logNormSqEval p a b with
  | some argNext, some argHere, some logNext, some logHere =>
      let anglePart :=
        (RatInterval.point (a + 1 / 2)).mul (argNext.sub argHere)
      let modulusPart :=
        (RatInterval.point b).mul
          ((RatInterval.point (1 / 2)).mul (logNext.sub logHere))
      some (roundOut p.prec (anglePart.add modulusPart).neg)
  | _, _, _, _ => none

theorem stirlingStepImEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {k : ℕ} {t : ℚ} {output : RatInterval}
    (houtput : stirlingStepImEval p k t = some output) :
    output.ContainsReal (stirlingStepImQ k t) := by
  let a : ℚ := (k : ℚ) + 1 / 4
  let b : ℚ := t / 2
  have ha : (0 : ℚ) < a := by
    dsimp [a]
    positivity
  have ha1 : (0 : ℚ) < a + 1 := by linarith
  change
    (match positiveArgumentEval p (a + 1) b,
        positiveArgumentEval p a b,
        logNormSqEval p (a + 1) b,
        logNormSqEval p a b with
      | some argNext, some argHere, some logNext, some logHere =>
          let anglePart :=
            (RatInterval.point (a + 1 / 2)).mul (argNext.sub argHere)
          let modulusPart :=
            (RatInterval.point b).mul
              ((RatInterval.point (1 / 2)).mul (logNext.sub logHere))
          some (roundOut p.prec (anglePart.add modulusPart).neg)
      | _, _, _, _ => none) = some output at houtput
  rcases hargNext : positiveArgumentEval p (a + 1) b with _ | argNext
  · simp [hargNext] at houtput
  rcases hargHere : positiveArgumentEval p a b with _ | argHere
  · simp [hargNext, hargHere] at houtput
  rcases hlogNext : logNormSqEval p (a + 1) b with _ | logNext
  · simp [hargNext, hargHere, hlogNext] at houtput
  rcases hlogHere : logNormSqEval p a b with _ | logHere
  · simp [hargNext, hargHere, hlogNext, hlogHere] at houtput
  simp only [hargNext, hargHere, hlogNext, hlogHere,
    Option.some.injEq] at houtput
  subst output
  have hargNextReal := positiveArgumentEval_containsReal hargNext
  have hargHereReal := positiveArgumentEval_containsReal hargHere
  have hlogNextReal := logNormSqEval_containsReal hterms ha1 hlogNext
  have hlogHereReal := logNormSqEval_containsReal hterms ha hlogHere
  have hangleDelta :=
    RatInterval.sub_containsReal hargNextReal hargHereReal
  have hlogDelta :=
    RatInterval.sub_containsReal hlogNextReal hlogHereReal
  have hhalfLog := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (1 / 2)) hlogDelta
  have hanglePart := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (a + 1 / 2)) hangleDelta
  have hmodulusPart := RatInterval.mul_containsReal
    (RatInterval.point_containsReal b) hhalfLog
  have hsum := RatInterval.add_containsReal hanglePart hmodulusPart
  have hneg := RatInterval.neg_containsReal hsum
  apply roundOut_containsReal
  simpa only [stirlingStepImQ, a, b] using hneg

/-- Fold the first `N` imaginary Stirling steps with outward rounding after
every addition. -/
def stirlingStepImSumEval (p : BinetPhaseEvalParams) (t : ℚ) :
    ℕ → Option RatInterval
  | 0 => some (RatInterval.point 0)
  | N + 1 =>
      match stirlingStepImSumEval p t N, stirlingStepImEval p N t with
      | some previous, some next =>
          some (roundOut p.prec (previous.add next))
      | _, _ => none

theorem stirlingStepImSumEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {t : ℚ} {N : ℕ} {output : RatInterval}
    (houtput : stirlingStepImSumEval p t N = some output) :
    output.ContainsReal (∑ k ∈ Finset.range N, stirlingStepImQ k t) := by
  induction N generalizing output with
  | zero =>
      simp only [stirlingStepImSumEval, Option.some.injEq] at houtput
      subst output
      simpa using RatInterval.point_containsReal 0
  | succ N ih =>
      rcases hprevious : stirlingStepImSumEval p t N with _ | previous
      · simp [stirlingStepImSumEval, hprevious] at houtput
      rcases hnext : stirlingStepImEval p N t with _ | next
      · simp [stirlingStepImSumEval, hprevious, hnext] at houtput
      simp only [stirlingStepImSumEval, hprevious, hnext,
        Option.some.injEq] at houtput
      subst output
      have hsum := RatInterval.add_containsReal (ih hprevious)
        (stirlingStepImEval_containsReal hterms hnext)
      apply roundOut_containsReal
      simpa [Finset.sum_range_succ] using hsum

/-! ## Leading term and complete finite angle -/

/-- Interval evaluation of the Binet leading phase. -/
def binetMainPhaseEval (p : BinetPhaseEvalParams) (t : ℚ) :
    Option RatInterval :=
  let a : ℚ := 1 / 4
  let b : ℚ := t / 2
  match logPiEval p, positiveArgumentEval p a b,
      logNormSqEval p a b with
  | some logPi, some argument, some logNormSq =>
      let piPart := (RatInterval.point (-b)).mul logPi
      let argumentPart := (RatInterval.point (a - 1 / 2)).mul argument
      let modulusPart :=
        (RatInterval.point b).mul
          ((RatInterval.point (1 / 2)).mul logNormSq)
      some (roundOut p.prec
        (((piPart.add argumentPart).add modulusPart).sub
          (RatInterval.point b)))
  | _, _, _ => none

theorem binetMainPhaseEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {t : ℚ} {output : RatInterval}
    (houtput : binetMainPhaseEval p t = some output) :
    output.ContainsReal (binetMainPhaseQ t) := by
  let a : ℚ := 1 / 4
  let b : ℚ := t / 2
  have ha : (0 : ℚ) < a := by norm_num [a]
  change
    (match logPiEval p, positiveArgumentEval p a b,
        logNormSqEval p a b with
      | some logPi, some argument, some logNormSq =>
          let piPart := (RatInterval.point (-b)).mul logPi
          let argumentPart :=
            (RatInterval.point (a - 1 / 2)).mul argument
          let modulusPart :=
            (RatInterval.point b).mul
              ((RatInterval.point (1 / 2)).mul logNormSq)
          some (roundOut p.prec
            (((piPart.add argumentPart).add modulusPart).sub
              (RatInterval.point b)))
      | _, _, _ => none) = some output at houtput
  rcases hpi : logPiEval p with _ | logPi
  · simp [hpi] at houtput
  rcases harg : positiveArgumentEval p a b with _ | argument
  · simp [hpi, harg] at houtput
  rcases hlog : logNormSqEval p a b with _ | logNormSq
  · simp [hpi, harg, hlog] at houtput
  simp only [hpi, harg, hlog, Option.some.injEq] at houtput
  subst output
  have hpiReal := logPiEval_containsReal hterms hpi
  have hargReal := positiveArgumentEval_containsReal harg
  have hlogReal := logNormSqEval_containsReal hterms ha hlog
  have hpiPart := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (-b)) hpiReal
  have hargPart := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (a - 1 / 2)) hargReal
  have hhalfLog := RatInterval.mul_containsReal
    (RatInterval.point_containsReal (1 / 2)) hlogReal
  have hmodulusPart := RatInterval.mul_containsReal
    (RatInterval.point_containsReal b) hhalfLog
  have hsum := RatInterval.add_containsReal
    (RatInterval.add_containsReal hpiPart hargPart) hmodulusPart
  have hsub := RatInterval.sub_containsReal hsum
    (RatInterval.point_containsReal b)
  apply roundOut_containsReal
  simpa only [binetMainPhaseQ, a, b] using hsub

/-- Interval evaluation of the full finite Binet phase. -/
def binetPhaseFiniteEval (p : BinetPhaseEvalParams) (N : ℕ) (t : ℚ) :
    Option RatInterval :=
  match binetMainPhaseEval p t, stirlingStepImSumEval p t N with
  | some main, some steps => some (roundOut p.prec (main.sub steps))
  | _, _ => none

theorem binetPhaseFiniteEval_containsReal
    {p : BinetPhaseEvalParams} (hterms : 0 < p.expTerms)
    {N : ℕ} {t : ℚ} {output : RatInterval}
    (houtput : binetPhaseFiniteEval p N t = some output) :
    output.ContainsReal (binetPhaseFiniteQ N t) := by
  rcases hmain : binetMainPhaseEval p t with _ | main
  · simp [binetPhaseFiniteEval, hmain] at houtput
  rcases hsteps : stirlingStepImSumEval p t N with _ | steps
  · simp [binetPhaseFiniteEval, hmain, hsteps] at houtput
  simp only [binetPhaseFiniteEval, hmain, hsteps,
    Option.some.injEq] at houtput
  subst output
  apply roundOut_containsReal
  exact RatInterval.sub_containsReal
    (binetMainPhaseEval_containsReal hterms hmain)
    (stirlingStepImSumEval_containsReal hterms hsteps)

/-! ## Tail widening and unit-circle output -/

/-- Rational tail radius used by the concrete analytic bridge.

The first branch is the real-part telescoping bound
`2 / (N - 3/4)`.  The second is the height-aware bound `16 / |t|`.
Both are valid under the full evaluator's guards, so taking their minimum is
sound and lets a future schedule trade truncation work against height. -/
def binetTailRadius (N : ℕ) (t : ℚ) : ℚ :=
  min (2 / ((N : ℚ) - 3 / 4)) (16 / |t|)

theorem binetTailRadius_nonneg {N : ℕ} {t : ℚ}
    (hN : 0 < N) (ht : 4 ≤ |t|) : 0 ≤ binetTailRadius N t := by
  unfold binetTailRadius
  apply le_min
  · have hden : (0 : ℚ) < (N : ℚ) - 3 / 4 := by
      have hNR : (1 : ℚ) ≤ N := by exact_mod_cast hN
      linarith
    positivity
  · have htpos : (0 : ℚ) < |t| := lt_of_lt_of_le (by norm_num) ht
    positivity

/-- Pure, fail-closed Binet phase evaluator.

Success certifies the elementary finite fold and trigonometric evaluation.
The `4 ≤ |t|` and positive truncation guards are retained in the executable
source because they are exactly the hypotheses consumed by the downstream
Binet-tail theorem. -/
def hardyPhaseBinetEval
    (p : BinetPhaseEvalParams) (N : ℕ) (t : ℚ) : Option ComplexRect :=
  if 4 ≤ |t| ∧ 0 < N ∧ 0 < p.expTerms ∧ 0 < p.trigTerms then
    match binetPhaseFiniteEval p N t with
    | none => none
    | some finiteAngle =>
        match sinCosTaylorInterval p.trigTerms p.trigDepth p.prec
            (widen (binetTailRadius N t) finiteAngle) with
        | none => none
        | some (sine, cosine) => some ⟨cosine, sine⟩
  else none

/-- Source-level denotation theorem.  A successful output encloses the unit
complex exponential of any target angle whose distance from the finite Binet
angle is within `binetTailRadius`.

The downstream theorem supplies the only analytic premise, with target angle
`Im (binetLogGammaR (1/2+it))`. -/
theorem hardyPhaseBinetEval_contains_of_angle_error
    {p : BinetPhaseEvalParams} {N : ℕ} {t : ℚ}
    {output : ComplexRect} {targetAngle : ℝ}
    (houtput : hardyPhaseBinetEval p N t = some output)
    (herror :
      |targetAngle - binetPhaseFiniteQ N t| ≤ (binetTailRadius N t : ℝ)) :
    output.ContainsComplex
      (Complex.exp (((targetAngle : ℝ) : ℂ) * Complex.I)) := by
  unfold hardyPhaseBinetEval at houtput
  split at houtput
  next hguards =>
    obtain ⟨ht, hN, hterms, htrigTerms⟩ := hguards
    rcases hfinite : binetPhaseFiniteEval p N t with _ | finiteAngle
    · simp [hfinite] at houtput
    rcases htrig : sinCosTaylorInterval p.trigTerms p.trigDepth p.prec
        (widen (binetTailRadius N t) finiteAngle) with _ | ⟨sine, cosine⟩
    · simp [hfinite, htrig] at houtput
    simp only [hfinite, htrig, Option.some.injEq] at houtput
    subst output
    have hfiniteReal := binetPhaseFiniteEval_containsReal hterms hfinite
    have htarget : (widen (binetTailRadius N t) finiteAngle).ContainsReal
        targetAngle :=
      widen_contains_of_abs_le hfiniteReal herror
    have hSC := sinCosTaylorInterval_containsReal htrigTerms htrig htarget
    constructor
    · simpa using hSC.2
    · simpa using hSC.1
  next hguards =>
    simp at houtput

#print axioms normSqQ_pos_of_pos
#print axioms stirlingStepImEval_containsReal
#print axioms stirlingStepImSumEval_containsReal
#print axioms binetPhaseFiniteEval_containsReal
#print axioms hardyPhaseBinetEval_contains_of_angle_error

end SparkInterval.Certified
