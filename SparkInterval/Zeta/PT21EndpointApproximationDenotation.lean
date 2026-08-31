/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21BlockAnalyticDenotation

/-!
# Approximation-ball denotation for the PT21 endpoint evaluator

A finite Riemann--Siegel/windowed evaluator does not compute Mathlib's zeta
function by definitional reduction.  It computes a named finite expression
and widens its result by a proved analytic remainder.  Conflating those two
facts in one endpoint premise makes it impossible to see which obligation is
owed by the compiled program and which is owed by analysis.

This module provides the split used by the operational producer:

* `ApproximationRealization` is the finite/program theorem.  Every emitted
  endpoint interval contains the complete closed ball
  `[value t - error t, value t + error t]` around the exact expression
  evaluated by the program.
* `AnalyticBridge` is the analytic theorem.  The genuine rotated zeta value
  differs from that exact expression by at most the same error.

Their composition is an ordinary Lean theorem yielding the existing
`BlockArtifact.EndpointRealization rotatedZetaRe`.  It is pointwise and
symbolic: no production endpoint, shard, or finite sum is evaluated while
checking the proof.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21EndpointApproximationDenotation

open SparkInterval.Certificate
open PT21ArtifactBinding

/-- The exact finite source expression and its advertised analytic radius.

For Platt's production program, `value` is the exact mathematical denotation
of the finite windowed transform/interpolation dataflow.  `error` contains
only bounds deliberately inserted by that source (Riemann--Siegel,
non-bandlimited/interpolation, and retained truncation allowances); machine
rounding belongs in the interval enclosure, not in this function. -/
structure Approximation where
  value : ℝ → ℝ
  error : ℝ → ℝ

namespace Approximation

/-- Degenerate exact-expression view, useful for evaluators whose finite
expression has already been proved definitionally equal to the target. -/
def exact (value : ℝ → ℝ) : Approximation where
  value := value
  error := fun _ => 0

end Approximation

/-- Complex form naturally produced by the windowed transform before real
projection. -/
structure ComplexApproximation where
  value : ℝ → ℂ
  error : ℝ → ℝ

namespace ComplexApproximation

/-- Real endpoint expression obtained by projecting a complex source disk. -/
def realProjection (approximation : ComplexApproximation) : Approximation where
  value := fun t => (approximation.value t).re
  error := approximation.error

/-- Rotate an unrotated zeta approximation by the exact Hardy phase. -/
def rotateZeta (approximation : ComplexApproximation) :
    ComplexApproximation where
  value := fun t => hardyPhase t * approximation.value t
  error := approximation.error

end ComplexApproximation

/-- Analytic norm bound in the exact form delivered by a
Riemann--Siegel/windowed complex evaluator. -/
structure ComplexAnalyticBridge
    (approximation : ComplexApproximation) : Prop where
  error_nonneg : ∀ t, 0 ≤ approximation.error t
  rotatedZeta_remainder : ∀ t,
    ‖hardyPhase t * riemannZeta (criticalPoint t) -
        approximation.value t‖ ≤ approximation.error t

/-- Analytic remainder for an ordinary complex approximation to zeta on the
critical line. -/
structure ZetaAnalyticBridge
    (approximation : ComplexApproximation) : Prop where
  error_nonneg : ∀ t, 0 ≤ approximation.error t
  zeta_remainder : ∀ t,
    ‖riemannZeta (criticalPoint t) - approximation.value t‖ ≤
      approximation.error t

/-- Unit-modulus Hardy rotation preserves the zeta approximation error. -/
theorem ZetaAnalyticBridge.toComplexAnalyticBridge
    {approximation : ComplexApproximation}
    (bridge : ZetaAnalyticBridge approximation) :
    ComplexAnalyticBridge approximation.rotateZeta where
  error_nonneg := bridge.error_nonneg
  rotatedZeta_remainder := by
    intro t
    have h := bridge.zeta_remainder t
    simpa only [ComplexApproximation.rotateZeta, ← mul_sub, norm_mul,
      norm_hardyPhase, one_mul] using h

namespace SignedEndpoint

/-- The emitted rational interval contains both ends of the source
approximation ball at one exact rational ordinate. -/
def EnclosesApproximationAt (endpoint : SignedEndpoint)
    (approximation : Approximation) (x : ℚ) : Prop :=
  endpoint.enclosure.ContainsReal
      (approximation.value (x : ℝ) - approximation.error (x : ℝ)) ∧
    endpoint.enclosure.ContainsReal
      (approximation.value (x : ℝ) + approximation.error (x : ℝ))

/-- Convexity of a rational interval turns containment of an approximation
ball into containment of any target covered by its radius. -/
theorem EnclosesApproximationAt.enclosesAt
    {endpoint : SignedEndpoint} {approximation : Approximation}
    {target : ℝ → ℝ} {x : ℚ}
    (hball : EnclosesApproximationAt endpoint approximation x)
    (_herror : 0 ≤ approximation.error (x : ℝ))
    (htarget :
      |target (x : ℝ) - approximation.value (x : ℝ)| ≤
        approximation.error (x : ℝ)) :
    endpoint.EnclosesAt target x := by
  rw [PT21ArtifactBinding.SignedEndpoint.EnclosesAt]
  rcases hball with ⟨hlowerBall, hupperBall⟩
  rcases abs_le.mp htarget with ⟨htargetLower, htargetUpper⟩
  constructor
  · exact hlowerBall.1.trans (by linarith)
  · have hupper : target (x : ℝ) ≤
        approximation.value (x : ℝ) + approximation.error (x : ℝ) := by
      linarith
    exact hupper.trans hupperBall.2

end SignedEndpoint

namespace Stream

/-- Approximation-ball meaning of every endpoint retained for one PT21
stream.  This has the same physical-coordinate binding as
`EnclosesEndpointRecords`, but its target is a finite source expression plus
an explicit radius rather than zeta itself. -/
def EnclosesApproximationRecords (artifact : BlockArtifact)
    (kind : StreamKind) (stream : Stream)
    (approximation : Approximation) : Prop :=
  SignedEndpoint.EnclosesApproximationAt stream.leftBoundary approximation
      (artifact.sampleOrdinate kind.lowerSample) ∧
    SignedEndpoint.EnclosesApproximationAt stream.rightBoundary approximation
      (artifact.sampleOrdinate kind.upperSample) ∧
    ∀ record ∈ stream.brackets,
      SignedEndpoint.EnclosesApproximationAt record.lowerValue approximation
          (artifact.sampleOrdinate record.lowerOffset) ∧
        SignedEndpoint.EnclosesApproximationAt record.upperValue approximation
          (artifact.sampleOrdinate record.upperOffset)

/-- Pointwise analytic coverage converts a whole stream from the finite
approximation-ball denotation to the existing exact endpoint denotation. -/
theorem EnclosesApproximationRecords.toEnclosesEndpointRecords
    {artifact : BlockArtifact} {kind : StreamKind} {stream : Stream}
    {approximation : Approximation} {target : ℝ → ℝ}
    (finite : EnclosesApproximationRecords artifact kind stream approximation)
    (herror : ∀ t, 0 ≤ approximation.error t)
    (htarget : ∀ t,
      |target t - approximation.value t| ≤ approximation.error t) :
    stream.EnclosesEndpointRecords artifact kind target := by
  refine ⟨?_, ?_, ?_⟩
  · exact SignedEndpoint.EnclosesApproximationAt.enclosesAt finite.1
      (herror _) (htarget _)
  · exact SignedEndpoint.EnclosesApproximationAt.enclosesAt finite.2.1
      (herror _) (htarget _)
  · intro record hrecord
    exact ⟨SignedEndpoint.EnclosesApproximationAt.enclosesAt
        (finite.2.2 record hrecord).1
        (herror _) (htarget _),
      SignedEndpoint.EnclosesApproximationAt.enclosesAt
        (finite.2.2 record hrecord).2
        (herror _) (htarget _)⟩

end Stream

/-- Finite/program-side meaning of all three endpoint streams in one block. -/
structure ApproximationRealization (artifact : BlockArtifact)
    (approximation : Approximation) : Prop where
  main : Stream.EnclosesApproximationRecords artifact .main artifact.main
    approximation
  leftFlank : Stream.EnclosesApproximationRecords artifact .leftFlank
    artifact.leftFlank approximation
  rightFlank : Stream.EnclosesApproximationRecords artifact .rightFlank
    artifact.rightFlank approximation

/-- The genuinely analytic source theorem.  It neither parses artifacts nor
mentions machine arithmetic: it says only that the exact expression named by
the evaluator approximates the genuine rotated zeta within the source radius.
-/
structure AnalyticBridge (approximation : Approximation) : Prop where
  error_nonneg : ∀ t, 0 ≤ approximation.error t
  rotatedZeta_remainder : ∀ t,
    |PT21BlockAnalyticDenotation.rotatedZetaRe t - approximation.value t| ≤
      approximation.error t

/-- A complex norm remainder implies the exact real endpoint remainder by
coordinate projection.  This closes the one-sided Hardy-Z handoff without
division by the completed Gamma factor and without assuming the computed
complex value is exactly real. -/
theorem ComplexAnalyticBridge.toAnalyticBridge
    {approximation : ComplexApproximation}
    (bridge : ComplexAnalyticBridge approximation) :
    AnalyticBridge approximation.realProjection where
  error_nonneg := bridge.error_nonneg
  rotatedZeta_remainder := by
    intro t
    have hre := Complex.abs_re_le_norm
      (hardyPhase t * riemannZeta (criticalPoint t) - approximation.value t)
    have hnorm := bridge.rotatedZeta_remainder t
    have habs :
        |PT21BlockAnalyticDenotation.rotatedZetaRe t -
            (approximation.realProjection.value t)| ≤
          ‖hardyPhase t * riemannZeta (criticalPoint t) -
            approximation.value t‖ := by
      simpa only [PT21BlockAnalyticDenotation.rotatedZetaRe,
        ComplexApproximation.realProjection, Complex.sub_re,
        Real.norm_eq_abs] using hre
    exact habs.trans hnorm

/-- Finite source arithmetic plus the analytic remainder theorem yields the
literal endpoint contract consumed by the PT21 block proof. -/
theorem ApproximationRealization.toEndpointRealization
    {artifact : BlockArtifact} {approximation : Approximation}
    (finite : ApproximationRealization artifact approximation)
    (analytic : AnalyticBridge approximation) :
    artifact.EndpointRealization
      PT21BlockAnalyticDenotation.rotatedZetaRe where
  main := Stream.EnclosesApproximationRecords.toEnclosesEndpointRecords
    finite.main
    analytic.error_nonneg analytic.rotatedZeta_remainder
  leftFlank := Stream.EnclosesApproximationRecords.toEnclosesEndpointRecords
    finite.leftFlank
    analytic.error_nonneg analytic.rotatedZeta_remainder
  rightFlank := Stream.EnclosesApproximationRecords.toEnclosesEndpointRecords
    finite.rightFlank
    analytic.error_nonneg analytic.rotatedZeta_remainder

/-- Equality with rotated zeta is the zero-radius special case of the honest
approximation interface. -/
theorem exactAnalyticBridge (sourceValue : ℝ → ℝ)
    (heq : sourceValue = PT21BlockAnalyticDenotation.rotatedZetaRe) :
    AnalyticBridge (.exact sourceValue) where
  error_nonneg := by intro; simp [Approximation.exact]
  rotatedZeta_remainder := by
    intro t
    rw [← heq]
    simp [Approximation.exact]

end SparkInterval.Zeta.PT21EndpointApproximationDenotation

end
