/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21FlankStaircaseDenotation
import SparkInterval.Zeta.PT21SourceScalarDenotation
import SparkInterval.Zeta.HardyZEnclosureBridge

/-!
# Source-shaped analytic denotation for one PT21 block

This module finishes the signature-to-theorem route for one parsed block.
The finite run denotes only endpoint enclosures and the four scalar interval
values.  A single reusable positive-count/Riemann--von Mangoldt bridge then
derives the one-sided Turing inequalities; the accepted flank brackets derive
the conservative `Nleft_int`/`Nright_int` integral terms.

Consequently a producer never asserts the final endpoint counts or the final
critical-line proposition.  Those are theorems composed from this denotation,
the global analytic bridge, and the finite checker.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21BlockAnalyticDenotation

open PT21ArtifactBinding
open PT21BlockSemanticDenotation
open PT21OneSidedTuringDenotation
open PT21FlankStaircaseDenotation
open PT21SourceScalarDenotation

/-- Exact real quantity produced by a rotated-zeta/Riemann--Siegel endpoint
evaluator. -/
noncomputable def rotatedZetaRe (t : ℝ) : ℝ :=
  (hardyPhase t * riemannZeta (criticalPoint t)).re

theorem rotatedZetaRe_eq_hardyZ : rotatedZetaRe = hardyZ := by
  funext t
  exact (hardyZ_eq_re_rotatedZeta t).symm

/-- The per-block analytic meaning of a source computation.

The phase function is a parameter so the global Riemann--von Mangoldt bridge
can be proved once and reused for every shard.  No endpoint count or RH-style
conclusion is a field. -/
structure FiniteRunDenotation
    (artifact : BlockArtifact) (theta : ℝ → ℝ) : Type where
  endpoints : artifact.EndpointRealization hardyZ
  lowerValues : artifact.lowerTuringWindow.input.Realization
  upperValues : artifact.upperTuringWindow.input.Realization
  lowerScalars : ScalarRealization artifact.lowerTuringWindow.input
    lowerValues theta
  upperScalars : ScalarRealization artifact.upperTuringWindow.input
    upperValues theta

/-- Concrete source-checker denotation for one block.  The two scalar packets
are no longer theorem-valued inputs: successful replay of the literal PT21
formulas derives them.  Only the endpoint evaluator meaning remains attached
per block. -/
structure SourceFiniteRunDenotation
    (artifact : BlockArtifact) : Type where
  endpoints : artifact.EndpointRealization rotatedZetaRe
  lowerScalarCheck : PT21SourceScalarDenotation.check
    artifact.lowerTuringWindow.input = true
  upperScalarCheck : PT21SourceScalarDenotation.check
    artifact.upperTuringWindow.input = true

theorem heightLower_ge_sourceLower
    (artifact : BlockArtifact) (hcheck : artifact.check = true) :
    sourceLower ≤ artifact.heightLower := by
  have hgeometry := artifact.geometry_of_check hcheck
  rw [hgeometry.2.1]
  unfold BlockArtifact.expectedHeightLower
  omega

theorem lowerWindow_above_trudgianThreshold
    (artifact : BlockArtifact) (hcheck : artifact.check = true) :
    168 * Real.pi < (artifact.lowerTuringWindow.input.a : ℝ) := by
  have hsource := heightLower_ge_sourceLower artifact hcheck
  have hheight : (sourceLower : ℝ) ≤ (artifact.heightLower : ℝ) := by
    exact_mod_cast hsource
  change 168 * Real.pi <
    ((((artifact.heightLower : ℚ) - 21 : ℚ)) : ℝ)
  push_cast
  have hpi := Real.pi_lt_four
  have hthreshold :
      168 * Real.pi < (sourceLower : ℝ) - 21 := by
    norm_num [sourceLower]
    nlinarith
  have hlower := sub_le_sub_right hheight 21
  exact hthreshold.trans_le hlower

theorem lowerWindow_strict
    (artifact : BlockArtifact) :
    artifact.lowerTuringWindow.input.a <
      artifact.lowerTuringWindow.input.b := by
  change (artifact.heightLower : ℚ) - 21 < artifact.heightLower
  norm_num

theorem upperWindow_above_trudgianThreshold
    (artifact : BlockArtifact) (hcheck : artifact.check = true) :
    168 * Real.pi < (artifact.upperTuringWindow.input.a : ℝ) := by
  have hsource := heightLower_ge_sourceLower artifact hcheck
  have hgeometry := artifact.geometry_of_check hcheck
  have hupper : sourceLower ≤ artifact.heightUpper := by
    rw [hgeometry.2.2.1]
    exact hsource.trans (Nat.le_add_right _ _)
  have hupperR : (sourceLower : ℝ) ≤ (artifact.heightUpper : ℝ) := by
    exact_mod_cast hupper
  change 168 * Real.pi < (artifact.heightUpper : ℝ)
  have hpi := Real.pi_lt_four
  have hthreshold : 168 * Real.pi < (sourceLower : ℝ) := by
    norm_num [sourceLower]
    nlinarith
  exact hthreshold.trans_le hupperR

theorem upperWindow_strict
    (artifact : BlockArtifact) :
    artifact.upperTuringWindow.input.a <
      artifact.upperTuringWindow.input.b := by
  change (artifact.heightUpper : ℚ) < (artifact.heightUpper : ℚ) + 21
  norm_num

theorem lowerWindow_a_ge_two
    (artifact : BlockArtifact) (hcheck : artifact.check = true) :
    (2 : ℚ) ≤ artifact.lowerTuringWindow.input.a := by
  have hsource := heightLower_ge_sourceLower artifact hcheck
  have htwentythree : 23 ≤ artifact.heightLower :=
    (by norm_num [sourceLower] : 23 ≤ sourceLower).trans hsource
  have htwentythreeQ : (23 : ℚ) ≤ (artifact.heightLower : ℚ) := by
    exact_mod_cast htwentythree
  change (2 : ℚ) ≤ (artifact.heightLower : ℚ) - 21
  convert sub_le_sub_right htwentythreeQ 21 using 1 <;> norm_num

theorem upperWindow_a_ge_two
    (artifact : BlockArtifact) (hcheck : artifact.check = true) :
    (2 : ℚ) ≤ artifact.upperTuringWindow.input.a := by
  have hsource := heightLower_ge_sourceLower artifact hcheck
  have hgeometry := artifact.geometry_of_check hcheck
  have hupper : sourceLower ≤ artifact.heightUpper := by
    rw [hgeometry.2.2.1]
    exact hsource.trans (Nat.le_add_right _ _)
  have htwo : 2 ≤ artifact.heightUpper :=
    (by norm_num [sourceLower] : 2 ≤ sourceLower).trans hupper
  change (2 : ℚ) ≤ (artifact.heightUpper : ℚ)
  exact_mod_cast htwo

/-- Successful exact-rational replay of the two emitted source packets,
together with the one global Stirling/phase theorem, constructs the former
per-block scalar denotation fields. -/
def SourceFiniteRunDenotation.toFiniteRunDenotation
    {artifact : BlockArtifact} {theta : ℝ → ℝ}
    (run : SourceFiniteRunDenotation artifact)
    (hcheck : artifact.check = true)
    (phase : PhaseApproximationBridge theta) :
    FiniteRunDenotation artifact theta := by
  have hLowerA := lowerWindow_a_ge_two artifact hcheck
  have hLowerAB := lowerWindow_strict artifact
  have hUpperA := upperWindow_a_ge_two artifact hcheck
  have hUpperAB := upperWindow_strict artifact
  let lowerFinite := PT21SourceScalarDenotation.check_sound
    hLowerA hLowerAB run.lowerScalarCheck
  let upperFinite := PT21SourceScalarDenotation.check_sound
    hUpperA hUpperAB run.upperScalarCheck
  let lowerValues := lowerFinite.values theta phase hLowerA hLowerAB
  let upperValues := upperFinite.values theta phase hUpperA hUpperAB
  exact {
    endpoints := by
      rw [← rotatedZetaRe_eq_hardyZ]
      exact run.endpoints
    lowerValues := lowerValues
    upperValues := upperValues
    lowerScalars := lowerFinite.scalarRealization phase hLowerA hLowerAB
    upperScalars := upperFinite.scalarRealization phase hUpperA hUpperAB
  }

/-- Convert the source-shaped finite denotation into the exact analytic
realization consumed by `blockCriticalLine`.

This is the central causal route: endpoint brackets imply the flank
staircases, the global counting bridge implies the window averages, and only
then does exact rational rounding prove the endpoint-count inequalities. -/
def FiniteRunDenotation.toAnalyticRealization
    {artifact : BlockArtifact} {theta S : ℝ → ℝ}
    (run : FiniteRunDenotation artifact theta)
    (hcheck : artifact.check = true)
    (bridge : PositiveCountingBridge theta S) :
    AnalyticRealization artifact where
  endpoints := run.endpoints
  lowerValues := run.lowerValues
  upperValues := run.upperValues
  analytic := analyticTuringBounds artifact.pairedTuring
    (artifact.checked_components hcheck).2.2.2
    run.lowerValues run.upperValues
    (windowAverageBounds bridge run.lowerValues run.lowerScalars
      (lowerWindow_above_trudgianThreshold artifact hcheck)
      (lowerWindow_strict artifact))
    (windowAverageBounds bridge run.upperValues run.upperScalars
      (upperWindow_above_trudgianThreshold artifact hcheck)
      (upperWindow_strict artifact))
    (artifactFlankIntegralEvidence artifact hcheck run.endpoints)

/-- Direct source-signature-to-ladder theorem for one checked block. -/
theorem blockCriticalLine_of_finiteRunDenotation
    {artifact : BlockArtifact} {theta S : ℝ → ℝ}
    (hcheck : artifact.check = true)
    (run : FiniteRunDenotation artifact theta)
    (bridge : PositiveCountingBridge theta S) :
    PT21Ladder.BlockCriticalLine artifact.block := by
  exact blockCriticalLine artifact hcheck
    (run.toAnalyticRealization hcheck bridge)

/-- Literal scalar-check acceptance, endpoint evaluator denotation, and the
two global analytic bridges prove the block theorem. -/
theorem blockCriticalLine_of_sourceFiniteRunDenotation
    {artifact : BlockArtifact} {theta S : ℝ → ℝ}
    (hcheck : artifact.check = true)
    (run : SourceFiniteRunDenotation artifact)
    (phase : PhaseApproximationBridge theta)
    (counting : PositiveCountingBridge theta S) :
    PT21Ladder.BlockCriticalLine artifact.block :=
  blockCriticalLine_of_finiteRunDenotation hcheck
    (run.toFiniteRunDenotation hcheck phase) counting

end SparkInterval.Zeta.PT21BlockAnalyticDenotation

end
