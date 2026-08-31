/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.TailEval

/-!
# A pure exact-rational evaluator for the order-two zeta formula

This module is deliberately below every receipt and attestation interface.
`zetaEM2Eval` is an ordinary pure function.  It evaluates the finite
Euler--Maclaurin expression on the critical line using the proved rational
`log`/`exp`/`sin`/`cos` interval primitives.  Its soundness theorem is
symbolic in the truncation length, so compiling the proof does not evaluate
the long Dirichlet sum.

`zetaWithRadiusEval` adds an externally chosen rational remainder radius.  Its
generic theorem says exactly what such widening means; a downstream analytic
module can instantiate the target with `riemannZeta` and discharge the
Euler--Maclaurin remainder estimate.  No analytic fact and no successful
computation is postulated here.
-/

set_option autoImplicit false

namespace SparkInterval.Certified

open SparkInterval.Certificate

/-- The critical-line point represented by a rational ordinate. -/
noncomputable def criticalPointQ (t : ℚ) : ℂ :=
  (1 : ℂ) / 2 + ((t : ℚ) : ℂ) * Complex.I

/-- The exact finite expression computed by `zetaEM2Eval`.

The leading sum is written as the `α = 1` Hurwitz main sum because that is
the shape accumulated by `mainSumEval`; downstream it is proved definitionally
equivalent to the usual sum over `1 ≤ n ≤ N`. -/
noncomputable def zetaEM2Finite (N : ℕ) (t : ℚ) : ℂ :=
  let s := criticalPointQ t
  hurwitzMain 1 N s +
    (N : ℂ) ^ (1 - s) / (s - 1) -
    (N : ℂ) ^ (-s) / 2 +
    s * (N : ℂ) ^ (-s - 1) / 12

/-- Exact rational rectangle for the critical-line point. -/
def criticalPointRect (t : ℚ) : ComplexRect :=
  (sShift t 0).rect

theorem criticalPointRect_containsComplex (t : ℚ) :
    (criticalPointRect t).ContainsComplex (criticalPointQ t) := by
  have h := QC.rect_containsComplex (sShift t 0)
  rw [sShift_toC] at h
  simpa only [criticalPointRect, criticalPointQ, Nat.cast_zero, add_zero]
    using h

/-- Pure evaluator for the finite order-two Euler--Maclaurin expression.

All four power calls are independent and may be emitted as a parallel or
sharded source computation.  `none` is fail closed: it means an elementary
interval guard or precision search did not succeed. -/
def zetaEM2Eval (p : EvalParams) (N : ℕ) (t : ℚ) : Option ComplexRect :=
  match mainSumEval p 1 t N,
      rpowNegEval p (N : ℚ) (-1 / 2) t,
      rpowNegEval p (N : ℚ) (1 / 2) t,
      rpowNegEval p (N : ℚ) (3 / 2) t with
  | some main, some oneMinusS, some minusS, some minusSMinusOne =>
      let first := main.add (oneMinusS.mul (sMinusOneInv t).rect)
      let second := first.sub
        (ComplexRect.scale (RatInterval.point (1 / 2)) minusS)
      let third := second.add
        (ComplexRect.scale (RatInterval.point (1 / 12))
          ((criticalPointRect t).mul minusSMinusOne))
      some (ComplexRect.roundOutRect p.prec third)
  | _, _, _, _ => none

/-- Every successful pure evaluation contains the exact finite expression.

The theorem only unfolds one evaluator call.  In particular it does not run
the sum at elaboration time and is suitable as the source denotation theorem
for a future CompCert implementation. -/
theorem zetaEM2Eval_containsComplex
    {p : EvalParams} {N : ℕ} {t : ℚ} {output : ComplexRect}
    (houtput : zetaEM2Eval p N t = some output) :
    output.ContainsComplex (zetaEM2Finite N t) := by
  rcases hmain : mainSumEval p 1 t N with _ | main
  · simp [zetaEM2Eval, hmain] at houtput
  rcases hP : rpowNegEval p (N : ℚ) (-1 / 2) t with _ | oneMinusS
  · simp [zetaEM2Eval, hmain, hP] at houtput
  rcases hQ : rpowNegEval p (N : ℚ) (1 / 2) t with _ | minusS
  · rw [zetaEM2Eval, hmain, hP, hQ] at houtput
    contradiction
  rcases hR : rpowNegEval p (N : ℚ) (3 / 2) t with _ | minusSMinusOne
  · rw [zetaEM2Eval, hmain, hP, hQ, hR] at houtput
    contradiction
  simp only [zetaEM2Eval, hmain, hP, hQ, hR, Option.some.injEq] at houtput
  subst output
  have hmainContains := mainSumEval_containsComplex hmain
  have hPContains := rpowNegEval_containsComplex hP
  have hQContains := rpowNegEval_containsComplex hQ
  have hRContains := rpowNegEval_containsComplex hR
  have hmain' : main.ContainsComplex
      (hurwitzMain 1 N (criticalPointQ t)) := by
    simpa only [criticalPointQ] using hmainContains
  have hP' : oneMinusS.ContainsComplex
      ((N : ℂ) ^ (1 - criticalPointQ t)) := by
    convert hPContains using 1 <;> simp only [criticalPointQ] <;>
      push_cast <;> ring
  have hQ' : minusS.ContainsComplex
      ((N : ℂ) ^ (-criticalPointQ t)) := by
    convert hQContains using 1 <;> simp only [criticalPointQ] <;>
      push_cast <;> ring
  have hR' : minusSMinusOne.ContainsComplex
      ((N : ℂ) ^ (-criticalPointQ t - 1)) := by
    convert hRContains using 1 <;> simp only [criticalPointQ] <;>
      push_cast <;> ring
  have hinv := QC.rect_containsComplex (sMinusOneInv t)
  have hinv' : (sMinusOneInv t).rect.ContainsComplex
      (criticalPointQ t - 1)⁻¹ := by
    rw [sMinusOneInv_toC] at hinv
    simpa only [criticalPointQ] using hinv
  have hsrect : (criticalPointRect t).ContainsComplex (criticalPointQ t) :=
    criticalPointRect_containsComplex t
  have hhalf := RatInterval.point_containsReal (1 / 2)
  have htwelfth := RatInterval.point_containsReal (1 / 12)
  have hfirst := ComplexRect.add_containsComplex hmain'
    (ComplexRect.mul_containsComplex hP' hinv')
  have hsecond := ComplexRect.sub_containsComplex hfirst
    (ComplexRect.scale_containsComplex hhalf hQ')
  have hthird := ComplexRect.add_containsComplex hsecond
    (ComplexRect.scale_containsComplex htwelfth
      (ComplexRect.mul_containsComplex hsrect hR'))
  apply ComplexRect.roundOutRect_containsComplex
  have hvalue :
      hurwitzMain 1 N (criticalPointQ t) +
          (N : ℂ) ^ (1 - criticalPointQ t) *
            (criticalPointQ t - 1)⁻¹ -
          ((((1 / 2 : ℚ) : ℝ) : ℂ) *
            (N : ℂ) ^ (-criticalPointQ t)) +
          ((((1 / 12 : ℚ) : ℝ) : ℂ) *
            (criticalPointQ t * (N : ℂ) ^ (-criticalPointQ t - 1))) =
        zetaEM2Finite N t := by
    simp only [zetaEM2Finite, div_eq_mul_inv]
    push_cast
    ring
  rw [← hvalue]
  exact hthird

/-- Add a nonnegative exact-rational analytic radius to the pure finite
evaluator.  The sign check is executable and fail closed. -/
def zetaWithRadiusEval (p : EvalParams) (N : ℕ) (t radius : ℚ) :
    Option ComplexRect :=
  if 0 ≤ radius then
    (zetaEM2Eval p N t).map (ComplexRect.widenRect radius)
  else
    none

/-- Generic denotation of the widened evaluator.  This is the only shape the
analytic adapter needs: a target within the checked rational radius of the
finite expression is enclosed by the emitted rectangle. -/
theorem zetaWithRadiusEval_containsComplex
    {p : EvalParams} {N : ℕ} {t radius : ℚ}
    {output : ComplexRect} {target : ℂ}
    (houtput : zetaWithRadiusEval p N t radius = some output)
    (hremainder : ‖target - zetaEM2Finite N t‖ ≤ (radius : ℝ)) :
    output.ContainsComplex target := by
  unfold zetaWithRadiusEval at houtput
  split at houtput
  next hradius =>
    rcases heval : zetaEM2Eval p N t with _ | finite
    · simp [heval] at houtput
    simp only [heval, Option.map_some, Option.some.injEq] at houtput
    subst output
    exact ComplexRect.widen_contains_of_norm_le
      (zetaEM2Eval_containsComplex heval) hremainder
  next => simp at houtput

#print axioms zetaEM2Eval_containsComplex
#print axioms zetaWithRadiusEval_containsComplex

end SparkInterval.Certified
