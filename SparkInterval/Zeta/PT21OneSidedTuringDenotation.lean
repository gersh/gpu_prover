/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21BlockSemanticDenotation
import SparkInterval.Zeta.TuringSBoundCitation

/-!
# One-sided PT21 Turing denotation

This module proves the analytic shape used by the two source calls
`turing_min` and `turing_max`.  It separates three facts which had previously
been bundled into the final `AnalyticTuringBounds` premise:

* a reusable positive-ordinate Riemann--von Mangoldt bridge and Trudgian's
  averaged `S` bound;
* exact realization of the four scalar intervals emitted by the source; and
* conservative flank-staircase inequalities supplied by the located Hardy-Z
  brackets.

The final theorem derives the exact `ceil`/`floor` inequalities consumed by
`PairedTuringClosureCertificate`.  Thus a run does not get to assert endpoint
counts directly.  The remaining analytic source inputs are named and cannot
be confused with finite JSON acceptance.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21OneSidedTuringDenotation

open MeasureTheory Set
open PT21BlockSemanticDenotation

/-- The actual positive-ordinate Mathlib zeta multiplicity count, embedded in
the reals for Turing's averaging argument. -/
def positiveCountReal (height : ℝ) : ℝ :=
  (positiveMultiplicityCount height : ℝ)

theorem positiveCountReal_monotone : Monotone positiveCountReal := by
  intro lower upper hle
  unfold positiveCountReal positiveMultiplicityCount
  exact_mod_cast Finset.sum_le_sum_of_subset
    (positiveZetaZerosFinset_mono hle)

/-- Canonical error term associated to a chosen continuous phase.  Defining
the error this way makes the Riemann--von Mangoldt decomposition an identity;
all analytic content is then concentrated in the averaged bound for this
specific function. -/
def positiveCountingError (theta : ℝ → ℝ) (t : ℝ) : ℝ :=
  positiveCountReal t - theta t / Real.pi - 1

theorem positiveCountingError_identity (theta : ℝ → ℝ) (t : ℝ) :
    positiveCountReal t =
      theta t / Real.pi + 1 + positiveCountingError theta t := by
  simp only [positiveCountingError]
  ring

/-- The canonical error is interval integrable as soon as the chosen phase
is: the positive multiplicity count is monotone, hence interval integrable.
No regularity or simplicity of individual zeros is used. -/
theorem positiveCountingError_intervalIntegrable
    {theta : ℝ → ℝ}
    (thetaIntegrable : ∀ a b : ℝ,
      IntervalIntegrable theta volume a b) :
    ∀ a b : ℝ,
      IntervalIntegrable (positiveCountingError theta) volume a b := by
  intro a b
  change IntervalIntegrable
    (fun t => positiveCountReal t - theta t / Real.pi - 1) volume a b
  exact
    (positiveCountReal_monotone.intervalIntegrable.sub
      ((thetaIntegrable a b).div_const Real.pi)).sub
        intervalIntegrable_const

/-- Reusable analytic law for the conventional positive-ordinate count.

`theta` is a genuinely continuous branch of the Riemann--Siegel phase, not
the principal-value `riemannSiegelTheta`.  The bridge is deliberately global:
one cited/formal proof supplies all PT21 windows. -/
structure PositiveCountingBridge (theta S : ℝ → ℝ) : Prop where
  rvm : ∀ t : ℝ, 0 < t →
    positiveCountReal t = theta t / Real.pi + 1 + S t
  theta_integrable : ∀ a b : ℝ,
    IntervalIntegrable theta volume a b
  S_integrable : ∀ a b : ℝ,
    IntervalIntegrable S volume a b
  trudgian : TrudgianAveragedSBound S

namespace PositiveCountingBridge

/-- Minimal canonical constructor.  Instead of separately assuming an RVM
identity and integrability for an arbitrary `S`, fix
`S = N - theta/pi - 1`.  The decomposition is algebraic and integrability is
derived; the only remaining counting-analysis premise is Trudgian's averaged
bound for this exact error function. -/
theorem ofCanonicalError
    {theta : ℝ → ℝ}
    (thetaIntegrable : ∀ a b : ℝ,
      IntervalIntegrable theta volume a b)
    (citation : TrudgianAveragedSBound (positiveCountingError theta)) :
    PositiveCountingBridge theta (positiveCountingError theta) where
  rvm := fun t _ => positiveCountingError_identity theta t
  theta_integrable := thetaIntegrable
  S_integrable := positiveCountingError_intervalIntegrable thetaIntegrable
  trudgian := citation

/-- A continuous phase supplies the remaining integrability premise of the
canonical constructor. -/
theorem ofContinuousTheta
    {theta : ℝ → ℝ} (continuousTheta : Continuous theta)
    (citation : TrudgianAveragedSBound (positiveCountingError theta)) :
    PositiveCountingBridge theta (positiveCountingError theta) := by
  exact ofCanonicalError
    (fun a b => continuousTheta.intervalIntegrable a b) citation

/-- Repackage the repository's existing source-shaped counting/citation
interface for the actual positive-ordinate Mathlib multiplicity count used by
PT21.

The `reflect` field of `ZetaCountingBridge` is deliberately retained in the
input even though the one-sided PT21 argument only uses `rvm`: this adapter
lets a single proof of the existing, stronger source interface feed both the
older symmetric-count route and this direct one-sided route.  Integrability
is kept explicit because it is an analytic property of the chosen continuous
phase and `S`, not information a finite scalar packet can establish. -/
theorem ofZetaCountingBridge
    {theta S : ℝ → ℝ}
    (counting : ZetaCountingBridge theta positiveCountReal S)
    (thetaIntegrable : ∀ a b : ℝ,
      IntervalIntegrable theta volume a b)
    (sIntegrable : ∀ a b : ℝ,
      IntervalIntegrable S volume a b)
    (citation : TrudgianAveragedSBound S) :
    PositiveCountingBridge theta S where
  rvm := counting.rvm
  theta_integrable := thetaIntegrable
  S_integrable := sIntegrable
  trudgian := citation

end PositiveCountingBridge

/-- The semantic meaning of one source scalar packet.

The equality for `common` is exactly the denotation owed by `log_pi`,
`im_gamma_integral`, and `pi`; it says that their checked interval expression
is the integral of the continuous phase divided by pi.  The second equality
identifies the emitted `St_int` value with Trudgian's published bound at the
right endpoint. -/
structure ScalarRealization
    (input : TuringWindowInput) (values : input.Realization)
    (theta : ℝ → ℝ) : Prop where
  common_eq : values.common =
    ∫ t in (input.a : ℝ)..(input.b : ℝ), theta t / Real.pi
  sBound_eq : values.sBound =
    2.067 + 0.059 * Real.log (input.b : ℝ)

/-- The two average inequalities used by Turing's method. -/
structure WindowAverageBounds
    (input : TuringWindowInput) (values : input.Realization) : Prop where
  lower :
    (((input.b - input.a : ℚ) : ℝ) + values.common - values.sBound) ≤
      ∫ t in (input.a : ℝ)..(input.b : ℝ), positiveCountReal t
  upper :
    (∫ t in (input.a : ℝ)..(input.b : ℝ), positiveCountReal t) ≤
      ((input.b - input.a : ℚ) : ℝ) + values.common + values.sBound

/-- A global positive-count bridge plus exact scalar denotation proves both
average inequalities for one PT21-height window. -/
theorem windowAverageBounds
    {theta S : ℝ → ℝ} (bridge : PositiveCountingBridge theta S)
    {input : TuringWindowInput} (values : input.Realization)
    (scalars : ScalarRealization input values theta)
    (ha : 168 * Real.pi < (input.a : ℝ))
    (hab : input.a < input.b) :
    WindowAverageBounds input values := by
  have habR : (input.a : ℝ) < (input.b : ℝ) := by exact_mod_cast hab
  have hpositive : ∀ t ∈ Icc (input.a : ℝ) (input.b : ℝ), 0 < t := by
    intro t ht
    exact (pos_of_gt_oneSixtyEightPi ha).trans_le ht.1
  have hidentity : ∀ t ∈ Icc (input.a : ℝ) (input.b : ℝ),
      positiveCountReal t = theta t / Real.pi + 1 + S t := by
    intro t ht
    exact bridge.rvm t (hpositive t ht)
  have hintegral :
      (∫ t in (input.a : ℝ)..(input.b : ℝ), positiveCountReal t) =
        (∫ t in (input.a : ℝ)..(input.b : ℝ), theta t / Real.pi) +
          ((input.b - input.a : ℚ) : ℝ) +
          ∫ t in (input.a : ℝ)..(input.b : ℝ), S t := by
    have htheta := (bridge.theta_integrable (input.a : ℝ)
      (input.b : ℝ)).div_const Real.pi
    have hS := bridge.S_integrable (input.a : ℝ) (input.b : ℝ)
    calc
      (∫ t in (input.a : ℝ)..(input.b : ℝ), positiveCountReal t) =
          ∫ t in (input.a : ℝ)..(input.b : ℝ),
            (theta t / Real.pi + 1 + S t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hidentity t (by simpa [uIcc_of_le habR.le] using ht)
      _ = (∫ t in (input.a : ℝ)..(input.b : ℝ), theta t / Real.pi) +
            (∫ _t in (input.a : ℝ)..(input.b : ℝ), (1 : ℝ)) +
            ∫ t in (input.a : ℝ)..(input.b : ℝ), S t := by
        rw [intervalIntegral.integral_add (htheta.add intervalIntegrable_const)
          hS, intervalIntegral.integral_add htheta intervalIntegrable_const]
      _ = (∫ t in (input.a : ℝ)..(input.b : ℝ), theta t / Real.pi) +
            ((input.b - input.a : ℚ) : ℝ) +
            ∫ t in (input.a : ℝ)..(input.b : ℝ), S t := by
        rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one]
        norm_cast
  have hSabs := bridge.trudgian (input.a : ℝ) (input.b : ℝ) ha habR
  have hSbounds := abs_le.mp hSabs
  constructor
  · rw [hintegral, scalars.common_eq, scalars.sBound_eq]
    linarith
  · rw [hintegral, scalars.common_eq, scalars.sBound_eq]
    linarith

/-- Causal flank evidence in the exact form used by the source's conservative
`Nleft_int`/`Nright_int` weights.

These are consequences of genuine located flank roots.  They are kept
separate from the scalar/Riemann--von Mangoldt evidence so a producer cannot
replace one by the other. -/
structure FlankIntegralEvidence
    (lowerInput upperInput : TuringWindowInput) : Prop where
  lower :
    (∫ t in (lowerInput.a : ℝ)..(lowerInput.b : ℝ), positiveCountReal t) -
        ((((lowerInput.leftWeight : ℤ) : ℚ) * lowerInput.delta : ℚ) : ℝ) ≤
      ((lowerInput.b - lowerInput.a : ℚ) : ℝ) *
        positiveCountReal (lowerInput.b : ℝ)
  upper :
    ((upperInput.b - upperInput.a : ℚ) : ℝ) *
          positiveCountReal (upperInput.a : ℝ) +
        ((((upperInput.rightWeight : ℤ) : ℚ) * upperInput.delta : ℚ) : ℝ) ≤
      ∫ t in (upperInput.a : ℝ)..(upperInput.b : ℝ), positiveCountReal t

/-- Average-count bounds and conservative flank evidence force the exact
one-sided integer inequalities.  This is the formerly missing
Turing-to-Mathlib multiplicity bridge. -/
theorem analyticTuringBounds
    (certificate : PairedTuringClosureCertificate)
    (hcheck : certificate.check = true)
    (lowerValues : certificate.lowerWindow.input.Realization)
    (upperValues : certificate.upperWindow.input.Realization)
    (lowerAverage : WindowAverageBounds
      certificate.lowerWindow.input lowerValues)
    (upperAverage : WindowAverageBounds
      certificate.upperWindow.input upperValues)
    (flanks : FlankIntegralEvidence
      certificate.lowerWindow.input certificate.upperWindow.input) :
    certificate.AnalyticTuringBounds lowerValues upperValues
      (positiveMultiplicityCount certificate.lowerWindow.input.b)
      (positiveMultiplicityCount certificate.upperWindow.input.a) := by
  have hcomponents := certificate.component_checks hcheck
  have hlowerValid := LowerTuringCertificate.check_eq_true.mp
    hcomponents.2.2.2.1
  have hupperValid := UpperTuringCertificate.check_eq_true.mp
    hcomponents.2.2.2.2
  have hlowerSpanQ : 0 <
      (certificate.lowerWindow.input.b -
        certificate.lowerWindow.input.a) := sub_pos.mpr hlowerValid.1
  have hupperSpanQ : 0 <
      (certificate.upperWindow.input.b -
        certificate.upperWindow.input.a) := sub_pos.mpr hupperValid.1
  have hlowerSpan : 0 <
      (((certificate.lowerWindow.input.b -
        certificate.lowerWindow.input.a : ℚ) : ℝ)) := by exact_mod_cast hlowerSpanQ
  have hupperSpan : 0 <
      (((certificate.upperWindow.input.b -
        certificate.upperWindow.input.a : ℚ) : ℝ)) := by exact_mod_cast hupperSpanQ
  constructor
  · have hquotient : lowerValues.lowerQuotient + 1 ≤
        positiveCountReal certificate.lowerWindow.input.b := by
      unfold TuringWindowInput.Realization.lowerQuotient
      have havg := lowerAverage.lower
      have hflank := flanks.lower
      rw [positiveCountReal] at hflank ⊢
      rw [show
        (-lowerValues.sBound -
              (((certificate.lowerWindow.input.leftWeight : ℤ) : ℚ) *
                certificate.lowerWindow.input.delta : ℚ) +
              lowerValues.common) /
              (((certificate.lowerWindow.input.b -
                certificate.lowerWindow.input.a : ℚ) : ℝ)) + 1 =
            (-lowerValues.sBound -
              (((certificate.lowerWindow.input.leftWeight : ℤ) : ℚ) *
                certificate.lowerWindow.input.delta : ℚ) +
              lowerValues.common +
              (((certificate.lowerWindow.input.b -
                certificate.lowerWindow.input.a : ℚ) : ℝ))) /
              (((certificate.lowerWindow.input.b -
                certificate.lowerWindow.input.a : ℚ) : ℝ)) by
        field_simp]
      apply (div_le_iff₀ hlowerSpan).mpr
      linarith
    have hceil : ⌈lowerValues.lowerQuotient⌉ ≤
        (positiveMultiplicityCount
          certificate.lowerWindow.input.b : ℤ) - 1 := by
      apply Int.ceil_le.mpr
      norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [positiveCountReal] at hquotient
      linarith
    omega
  · have hquotient :
        positiveCountReal certificate.upperWindow.input.a ≤
          upperValues.upperQuotient + 1 := by
      unfold TuringWindowInput.Realization.upperQuotient
      have havg := upperAverage.upper
      have hflank := flanks.upper
      rw [positiveCountReal] at hflank ⊢
      rw [show
        (upperValues.sBound -
              (((certificate.upperWindow.input.rightWeight : ℤ) : ℚ) *
                certificate.upperWindow.input.delta : ℚ) +
              upperValues.common) /
              (((certificate.upperWindow.input.b -
                certificate.upperWindow.input.a : ℚ) : ℝ)) + 1 =
            (upperValues.sBound -
              (((certificate.upperWindow.input.rightWeight : ℤ) : ℚ) *
                certificate.upperWindow.input.delta : ℚ) +
              upperValues.common +
              (((certificate.upperWindow.input.b -
                certificate.upperWindow.input.a : ℚ) : ℝ))) /
              (((certificate.upperWindow.input.b -
                certificate.upperWindow.input.a : ℚ) : ℝ)) by
        field_simp]
      apply (le_div_iff₀ hupperSpan).mpr
      linarith
    have hfloor :
        (positiveMultiplicityCount
          certificate.upperWindow.input.a : ℤ) - 1 ≤
          ⌊upperValues.upperQuotient⌋ := by
      apply Int.le_floor.mpr
      norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [positiveCountReal] at hquotient
      linarith
    omega

end SparkInterval.Zeta.PT21OneSidedTuringDenotation

end
