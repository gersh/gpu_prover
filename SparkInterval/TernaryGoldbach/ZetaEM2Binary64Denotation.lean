/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ZetaEM2Eval
import SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

/-!
# Binary64 output denotation for the pure zeta evaluator

The compiled endpoint computation returns four canonical little-endian
binary64 words: lower and upper bounds for the real and imaginary
coordinates.  `checkZetaOutput` decodes those words to exact rationals, runs
the pure evaluator, and checks four rational enclosure inequalities.

The two main theorems separate the code and analytic layers:

* `checkZetaOutput_denotesEvaluator` proves that accepted words enclose the
  exact rational rectangle returned by `zetaWithRadiusEval`;
* `checkZetaOutput_contains_of_remainder` additionally consumes a theorem
  bounding an arbitrary analytic target by the checked radius.

Thus a future CompCert/Phala receipt only needs to attest execution of this
boolean program.  It does not carry a zeta proposition, a decoded rational,
or an output equality as an axiom.
-/

set_option autoImplicit false

namespace SparkInterval.TernaryGoldbach.ZetaEM2Binary64Denotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.Wire
open SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

/-- Four literal binary64 words in the source ABI order
`re.lo, re.hi, im.lo, im.hi`. -/
structure RawZetaValues where
  re : RawIntervalValues
  im : RawIntervalValues
  deriving Repr, DecidableEq, BEq

namespace RawZetaValues

/-- Exact rational decoding of all four words. -/
def decode (raw : RawZetaValues) : Option ComplexRect := do
  let re ← raw.re.decode
  let im ← raw.im.decode
  pure ⟨re, im⟩

/-- Canonical signed-zero and finite ordered decoding on both coordinates. -/
def check (raw : RawZetaValues) : Bool :=
  raw.re.check && raw.im.check

theorem check_sound {raw : RawZetaValues} (hcheck : raw.check = true) :
    ∃ rectangle, raw.decode = some rectangle := by
  have hcomponents : raw.re.check = true ∧ raw.im.check = true := by
    simpa only [check, Bool.and_eq_true] using hcheck
  obtain ⟨_, re, hre⟩ := RawIntervalValues.check_sound hcomponents.1
  obtain ⟨_, im, him⟩ := RawIntervalValues.check_sound hcomponents.2
  refine ⟨⟨re, im⟩, ?_⟩
  unfold decode
  rw [hre, him]
  rfl

/-- Total view used after `check`; the zero rectangle is a fail-closed
fallback and cannot be reached by an accepted output theorem. -/
def decoded (raw : RawZetaValues) : ComplexRect :=
  raw.decode.getD ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

theorem decode_eq_some_decoded {raw : RawZetaValues}
    (hcheck : raw.check = true) : raw.decode = some raw.decoded := by
  obtain ⟨rectangle, hdecode⟩ := raw.check_sound hcheck
  simp [decoded, hdecode]

end RawZetaValues

/-- Exact rational rectangle containment, used by the executable checker. -/
def RationallyEncloses (outer inner : ComplexRect) : Prop :=
  outer.re.lo ≤ inner.re.lo ∧ inner.re.hi ≤ outer.re.hi ∧
    outer.im.lo ≤ inner.im.lo ∧ inner.im.hi ≤ outer.im.hi

instance (outer inner : ComplexRect) : Decidable (RationallyEncloses outer inner) := by
  unfold RationallyEncloses
  infer_instance

theorem RationallyEncloses.containsComplex
    {outer inner : ComplexRect} (hencloses : RationallyEncloses outer inner)
    {z : ℂ} (hz : inner.ContainsComplex z) : outer.ContainsComplex z := by
  rcases hencloses with ⟨hreLo, hreHi, himLo, himHi⟩
  exact
    ⟨⟨(Rat.cast_le.mpr hreLo).trans hz.1.1,
        hz.1.2.trans (Rat.cast_le.mpr hreHi)⟩,
      ⟨(Rat.cast_le.mpr himLo).trans hz.2.1,
        hz.2.2.trans (Rat.cast_le.mpr himHi)⟩⟩

/-- Reusable binary64 refinement checker for any pure rational rectangle
evaluator.  This is used for the phase evaluator as well as for zeta. -/
def checkEnclosesEvaluation (raw : RawZetaValues)
    (evaluation : Option ComplexRect) : Bool :=
  raw.check &&
    match evaluation with
    | none => false
    | some exact => decide (RationallyEncloses raw.decoded exact)

theorem checkEnclosesEvaluation_denotes
    {raw : RawZetaValues} {evaluation : Option ComplexRect}
    (hcheck : checkEnclosesEvaluation raw evaluation = true) :
    ∃ exact : ComplexRect,
      raw.decode = some raw.decoded ∧ evaluation = some exact ∧
      RationallyEncloses raw.decoded exact := by
  rcases heval : evaluation with _ | exact
  · simp [checkEnclosesEvaluation, heval] at hcheck
  have hparts : raw.check = true ∧
      decide (RationallyEncloses raw.decoded exact) = true := by
    simpa only [checkEnclosesEvaluation, heval, Bool.and_eq_true] using hcheck
  have hencloses : RationallyEncloses raw.decoded exact := by
    simpa only [decide_eq_true_eq] using hparts.2
  exact ⟨exact, RawZetaValues.decode_eq_some_decoded hparts.1,
    rfl, hencloses⟩

/-- Pure source checker for one emitted zeta rectangle.  The long main sum is
executed only when this function is run by the eventual compiled artifact;
its Lean soundness proof remains symbolic in `N`. -/
def checkZetaOutput (raw : RawZetaValues) (p : EvalParams)
    (N : ℕ) (t radius : ℚ) : Bool :=
  raw.check &&
    match zetaWithRadiusEval p N t radius with
    | none => false
    | some exact => decide (RationallyEncloses raw.decoded exact)

/-- Accepted binary64 words decode to a rectangle that rationally encloses
the result of the named pure evaluator. -/
theorem checkZetaOutput_denotesEvaluator
    {raw : RawZetaValues} {p : EvalParams} {N : ℕ} {t radius : ℚ}
    (hcheck : checkZetaOutput raw p N t radius = true) :
    ∃ exact : ComplexRect,
      raw.decode = some raw.decoded ∧
      zetaWithRadiusEval p N t radius = some exact ∧
      RationallyEncloses raw.decoded exact := by
  have hparts : raw.check = true ∧
      (match zetaWithRadiusEval p N t radius with
        | none => false
        | some exact => decide (RationallyEncloses raw.decoded exact)) = true := by
    simpa only [checkZetaOutput, Bool.and_eq_true] using hcheck
  rcases heval : zetaWithRadiusEval p N t radius with _ | exact
  · simp [heval] at hparts
  have hencloses : RationallyEncloses raw.decoded exact := by
    simpa only [heval, decide_eq_true_eq] using hparts.2
  exact ⟨exact, RawZetaValues.decode_eq_some_decoded hparts.1,
    rfl, hencloses⟩

/-- Complete code-level theorem.  Once the separately identified analytic
target is within the configured radius, accepted binary64 output contains it.
No decoding or interval-arithmetic premise remains. -/
theorem checkZetaOutput_contains_of_remainder
    {raw : RawZetaValues} {p : EvalParams} {N : ℕ} {t radius : ℚ}
    {target : ℂ}
    (hcheck : checkZetaOutput raw p N t radius = true)
    (hremainder : ‖target - zetaEM2Finite N t‖ ≤ (radius : ℝ)) :
    raw.decoded.ContainsComplex target := by
  obtain ⟨exact, _, heval, hencloses⟩ :=
    checkZetaOutput_denotesEvaluator hcheck
  exact hencloses.containsComplex
    (zetaWithRadiusEval_containsComplex heval hremainder)

#print axioms RawZetaValues.decode_eq_some_decoded
#print axioms RationallyEncloses.containsComplex
#print axioms checkEnclosesEvaluation_denotes
#print axioms checkZetaOutput_denotesEvaluator
#print axioms checkZetaOutput_contains_of_remainder

end SparkInterval.TernaryGoldbach.ZetaEM2Binary64Denotation
