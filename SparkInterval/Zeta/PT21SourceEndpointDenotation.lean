/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskContainmentWire
import SparkInterval.Zeta.PT21OperationalProducerDenotation
import SparkInterval.Zeta.SincInterpolationCertificate

/-!
# Source-disk to PT21 endpoint denotation

The PT21 producer writes each ordinary lattice value as a `RealDisk106`
record

```
center.hi || center.lo || radius
```

and the artifact builder emits the exact rational interval
`[hi + lo - radius, hi + lo + radius]`.  This module proves that small
source-shaped handoff.  It is intentionally independent of a concrete PT21
run: the compiler/ISA proof supplies the raw words and the finite bound around
the exact source expression, while this theorem converts them to the
`ApproximationRealization` proposition consumed by the analytic bridge.

No transform is evaluated and no receipt is introduced here.  Stationary
interpolation endpoints may use `IntervalEndpointBinding` directly because
their source format already contains exact rational interval endpoints;
ordinary lattice endpoints use the stronger `DecodedRealDiskEndpointBinding`,
which also records the exact binary64 decoding.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceEndpointDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open PT21ArtifactBinding
open PT21EndpointApproximationDenotation
open PT21OperationalProducerDenotation
open PT21ShardArtifactFinalizer

namespace SourceDisk

/-- Exact interval emitted by the native artifact builder for one decoded
real `RealDisk106`.  The imaginary coordinate is deliberately irrelevant to
this conversion; `DecodedRealDiskEndpointBinding` separately requires it to
be zero, exactly as `RawRealDisk106.decode` constructs it. -/
def realEnclosure (disk : ComplexDisk) : RatInterval :=
  ⟨disk.re - disk.radius, disk.re + disk.radius⟩

/-- Deterministic source conversion corresponding to `make_endpoint` in the
native PT21 artifact builder.  An interval meeting or crossing zero is
rejected rather than assigned an unproved sign. -/
def signedEndpoint? (disk : ComplexDisk) : Option SignedEndpoint :=
  let enclosure := realEnclosure disk
  if 0 < enclosure.lo then
    some ⟨enclosure, true⟩
  else if enclosure.hi < 0 then
    some ⟨enclosure, false⟩
  else
    none

/-- Purely finite source-side condition saying that the decoded disk contains
the entire approximation ball, not merely its centre.  The analytic theorem
that genuine rotated zeta lies in that ball remains separate. -/
def ContainsApproximationBallAt (disk : ComplexDisk)
    (approximation : Approximation) (x : ℚ) : Prop :=
  disk.im = 0 ∧
    0 ≤ disk.radius ∧
    0 ≤ approximation.error (x : ℝ) ∧
    |approximation.value (x : ℝ) - (disk.re : ℝ)| +
        approximation.error (x : ℝ) ≤ (disk.radius : ℝ)

/-- The exact `[centre-radius, centre+radius]` conversion contains both ends
of every approximation ball admitted by the finite source inequality. -/
theorem realEnclosure_contains_approximation_ball
    {disk : ComplexDisk} {approximation : Approximation} {x : ℚ}
    (hball : ContainsApproximationBallAt disk approximation x) :
    (realEnclosure disk).ContainsReal
        (approximation.value (x : ℝ) - approximation.error (x : ℝ)) ∧
      (realEnclosure disk).ContainsReal
        (approximation.value (x : ℝ) + approximation.error (x : ℝ)) := by
  rcases hball with ⟨_him, _hradius, herror, hbudget⟩
  have hlower := neg_abs_le
    (approximation.value (x : ℝ) - (disk.re : ℝ))
  have hupper := le_abs_self
    (approximation.value (x : ℝ) - (disk.re : ℝ))
  constructor <;>
    simp only [realEnclosure, RatInterval.ContainsReal, Rat.cast_sub,
      Rat.cast_add] <;>
    constructor <;> linarith

/-- Successful deterministic endpoint conversion transports the finite disk
ball inequality to the literal endpoint proposition. -/
theorem signedEndpoint?_enclosesApproximationAt
    {disk : ComplexDisk} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (hdecode : signedEndpoint? disk = some endpoint)
    (hball : ContainsApproximationBallAt disk approximation x) :
    PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt
      endpoint approximation x := by
  unfold signedEndpoint? at hdecode
  by_cases hpositive : 0 < (realEnclosure disk).lo
  · simp only [hpositive, if_pos] at hdecode
    cases hdecode
    exact realEnclosure_contains_approximation_ball hball
  · simp only [hpositive] at hdecode
    by_cases hnegative : (realEnclosure disk).hi < 0
    · simp only [hnegative, if_pos] at hdecode
      cases hdecode
      exact realEnclosure_contains_approximation_ball hball
    · simp [hnegative] at hdecode

end SourceDisk

abbrev RawRealDisk106 :=
  SparkInterval.Certified.ComplexDisk.Containment.Wire.RawRealDisk106

namespace RawRealDisk106

/-- Decode the three binary64 words exactly, then perform the same strict-sign
endpoint conversion as the source artifact builder. -/
def decodeSignedEndpoint (raw : RawRealDisk106) : Option SignedEndpoint := do
  let disk ← raw.decode
  SourceDisk.signedEndpoint? disk

/-- Direct Hoare theorem for the literal host-side decoder/`make_endpoint`
composition.  Its sole numerical premise is the finite disk-ball inequality
for whichever exact rational disk the three words decode to. -/
theorem decodeSignedEndpoint_enclosesApproximationAt
    {raw : RawRealDisk106} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (hdecode : decodeSignedEndpoint raw = some endpoint)
    (hball : ∀ disk : ComplexDisk, raw.decode = some disk →
      SourceDisk.ContainsApproximationBallAt disk approximation x) :
    PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt
      endpoint approximation x := by
  unfold decodeSignedEndpoint at hdecode
  cases hdisk : raw.decode with
  | none => simp [hdisk] at hdecode
  | some disk =>
      have hendpoint : SourceDisk.signedEndpoint? disk = some endpoint := by
        simpa [hdisk] using hdecode
      exact SourceDisk.signedEndpoint?_enclosesApproximationAt hendpoint
        (hball disk hdisk)

end RawRealDisk106

/-- Exact source relation for an ordinary decoded endpoint.  This is the
smallest obligation the C/Clight refinement must establish for one emitted
sample: exact word decoding plus one rational ball-budget inequality. -/
structure DecodedRealDiskEndpointBinding (raw : RawRealDisk106)
    (endpoint : SignedEndpoint) (approximation : Approximation)
    (x : ℚ) : Type where
  disk : ComplexDisk
  rawDecoded : raw.decode = some disk
  endpointDecoded : SourceDisk.signedEndpoint? disk = some endpoint
  ball : SourceDisk.ContainsApproximationBallAt disk approximation x

namespace DecodedRealDiskEndpointBinding

/-- A decoded source sample reaches the finite endpoint proposition used by
the PT21 analytic denotation. -/
theorem enclosesApproximationAt
    {raw : RawRealDisk106} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (binding : DecodedRealDiskEndpointBinding raw endpoint approximation x) :
    PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt
      endpoint approximation x :=
  SourceDisk.signedEndpoint?_enclosesApproximationAt
    binding.endpointDecoded binding.ball

/-- The combined decoder returns the named endpoint.  This is the convenient
equation for a source semantics proof that executes `decodeSignedEndpoint`
but never evaluates the heavy transform in Lean. -/
theorem decodeSignedEndpoint_eq
    {raw : RawRealDisk106} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (binding : DecodedRealDiskEndpointBinding raw endpoint approximation x) :
    RawRealDisk106.decodeSignedEndpoint raw = some endpoint := by
  simp only [RawRealDisk106.decodeSignedEndpoint, binding.rawDecoded]
  exact binding.endpointDecoded

/-- Construct the typed source binding from one exact decode equation and
the source's finite ball inequality. -/
def ofDecoded
    {raw : RawRealDisk106} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ} {disk : ComplexDisk}
    (hraw : raw.decode = some disk)
    (hendpoint : RawRealDisk106.decodeSignedEndpoint raw = some endpoint)
    (hball : SourceDisk.ContainsApproximationBallAt disk approximation x) :
    DecodedRealDiskEndpointBinding raw endpoint approximation x where
  disk := disk
  rawDecoded := hraw
  endpointDecoded := by
    simp [RawRealDisk106.decodeSignedEndpoint, hraw] at hendpoint
    exact hendpoint
  ball := hball

end DecodedRealDiskEndpointBinding

/-! ## Exact-rational source endpoints and whole decoded blocks -/

/-- Source relation for endpoints (notably stationary interpolation outputs)
whose producer already operates on an exact rational interval.  The two
inequalities are finite evaluator obligations; no zeta identity is present. -/
structure IntervalEndpointBinding (endpoint : SignedEndpoint)
    (approximation : Approximation) (x : ℚ) : Type where
  emitted : RatInterval
  endpointEnclosure : endpoint.enclosure = emitted
  lower : emitted.ContainsReal
    (approximation.value (x : ℝ) - approximation.error (x : ℝ))
  upper : emitted.ContainsReal
    (approximation.value (x : ℝ) + approximation.error (x : ℝ))

namespace IntervalEndpointBinding

theorem enclosesApproximationAt
    {endpoint : SignedEndpoint} {approximation : Approximation} {x : ℚ}
    (binding : IntervalEndpointBinding endpoint approximation x) :
    PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt
      endpoint approximation x := by
  rw [PT21EndpointApproximationDenotation.SignedEndpoint.EnclosesApproximationAt,
    binding.endpointEnclosure]
  exact ⟨binding.lower, binding.upper⟩

end IntervalEndpointBinding

namespace DecodedRealDiskEndpointBinding

/-- Forget only the binary64 word identity after using it: the resulting
exact-rational binding can be inserted uniformly alongside stationary
interpolation endpoints in a decoded stream. -/
def toIntervalEndpointBinding
    {raw : RawRealDisk106} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (binding : DecodedRealDiskEndpointBinding raw endpoint approximation x) :
    IntervalEndpointBinding endpoint approximation x where
  emitted := endpoint.enclosure
  endpointEnclosure := rfl
  lower := binding.enclosesApproximationAt.1
  upper := binding.enclosesApproximationAt.2

end DecodedRealDiskEndpointBinding

/-! ## Stationary Gaussian--sinc endpoints -/

/-- Exact source relation for one stationary endpoint.  The compiled source
owns the checked 140-row finite realization and the equality binding its
output interval and query coordinate to the artifact.  The approximation is
defined at this source query to be that exact finite sum, with the source's
explicit interpolation radius.  No Appendix-C hypothesis occurs here. -/
structure SincEndpointBinding
    (certificate : SincInterpolationCertificate.Certificate)
    (sampleValue : ℝ → ℝ) (endpoint : SignedEndpoint)
    (approximation : Approximation) (x : ℚ) : Type where
  checked : certificate.check = true
  finite : certificate.FiniteRealization sampleValue
  endpointEnclosure : endpoint.enclosure = certificate.output
  coordinate : certificate.queryRational = x
  approximationValue :
    approximation.value certificate.queryOrdinate =
      certificate.exactSum sampleValue certificate.rows
  approximationError :
    approximation.error certificate.queryOrdinate =
      (certificate.interpolationError : ℝ)

namespace SincEndpointBinding

/-- The already-proved finite sinc fold supplies exactly the rational endpoint
binding used by a parsed PT21 stream.  Appendix C remains wholly downstream
in `AnalyticBridge`. -/
def toIntervalEndpointBinding
    {certificate : SincInterpolationCertificate.Certificate}
    {sampleValue : ℝ → ℝ} {endpoint : SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (binding : SincEndpointBinding certificate sampleValue endpoint
      approximation x) :
    IntervalEndpointBinding endpoint approximation x := by
  rw [← binding.coordinate]
  have hball := certificate.output_contains_finite_ball sampleValue
    binding.checked binding.finite
  exact {
    emitted := certificate.output
    endpointEnclosure := binding.endpointEnclosure
    lower := by
      have hvalue :
          approximation.value (certificate.queryRational : ℝ) =
            certificate.exactSum sampleValue certificate.rows := by
        simpa only [SincInterpolationCertificate.Certificate.queryOrdinate]
          using binding.approximationValue
      have herror :
          approximation.error (certificate.queryRational : ℝ) =
            (certificate.interpolationError : ℝ) := by
        simpa only [SincInterpolationCertificate.Certificate.queryOrdinate]
          using binding.approximationError
      rw [hvalue, herror]
      exact hball.1
    upper := by
      have hvalue :
          approximation.value (certificate.queryRational : ℝ) =
            certificate.exactSum sampleValue certificate.rows := by
        simpa only [SincInterpolationCertificate.Certificate.queryOrdinate]
          using binding.approximationValue
      have herror :
          approximation.error (certificate.queryRational : ℝ) =
            (certificate.interpolationError : ℝ) := by
        simpa only [SincInterpolationCertificate.Certificate.queryOrdinate]
          using binding.approximationError
      rw [hvalue, herror]
      exact hball.2
  }

end SincEndpointBinding

/-- Source-side binding for every retained endpoint in one decoded stream.
The actual evaluator may prove an `IntervalEndpointBinding` by the stronger
decoded-disk theorem above or by the already exact rational stationary
interpolation computation. -/
structure StreamEndpointBinding (artifact : PT21ArtifactBinding.BlockArtifact)
    (kind : StreamKind) (stream : Stream)
    (approximation : Approximation) : Type where
  leftBoundary : IntervalEndpointBinding stream.leftBoundary approximation
    (artifact.sampleOrdinate kind.lowerSample)
  rightBoundary : IntervalEndpointBinding stream.rightBoundary approximation
    (artifact.sampleOrdinate kind.upperSample)
  brackets : ∀ record ∈ stream.brackets,
    IntervalEndpointBinding record.lowerValue approximation
        (artifact.sampleOrdinate record.lowerOffset) ×
      IntervalEndpointBinding record.upperValue approximation
        (artifact.sampleOrdinate record.upperOffset)

namespace StreamEndpointBinding

theorem toEnclosesApproximationRecords
    {artifact : PT21ArtifactBinding.BlockArtifact}
    {kind : StreamKind} {stream : Stream}
    {approximation : Approximation}
    (binding : StreamEndpointBinding artifact kind stream approximation) :
    PT21EndpointApproximationDenotation.Stream.EnclosesApproximationRecords
      artifact kind stream approximation := by
  refine ⟨binding.leftBoundary.enclosesApproximationAt,
    binding.rightBoundary.enclosesApproximationAt, ?_⟩
  intro record hrecord
  exact ⟨(binding.brackets record hrecord).1.enclosesApproximationAt,
    (binding.brackets record hrecord).2.enclosesApproximationAt⟩

end StreamEndpointBinding

/-- Source construction relation for all endpoint fields of one parsed block
artifact. -/
structure BlockEndpointBinding
    (artifact : PT21ArtifactBinding.BlockArtifact)
    (approximation : Approximation) : Type where
  main : StreamEndpointBinding artifact .main artifact.main approximation
  leftFlank : StreamEndpointBinding artifact .leftFlank artifact.leftFlank
    approximation
  rightFlank : StreamEndpointBinding artifact .rightFlank artifact.rightFlank
    approximation

namespace BlockEndpointBinding

/-- Small decoded-output-to-finite-analytic bridge: once the source proof
binds every emitted rational endpoint to its finite disk/interpolation
construction, the parsed block has the exact `ApproximationRealization`
needed by `RawApproximateEndpointDenotation`. -/
theorem toApproximationRealization
    {artifact : PT21ArtifactBinding.BlockArtifact}
    {approximation : Approximation}
    (binding : BlockEndpointBinding artifact approximation) :
    ApproximationRealization artifact approximation where
  main := binding.main.toEnclosesApproximationRecords
  leftFlank := binding.leftFlank.toEnclosesApproximationRecords
  rightFlank := binding.rightFlank.toEnclosesApproximationRecords

end BlockEndpointBinding

/-- Source-facing denotation in terms of the exact endpoint construction
relation.  This is strictly below zeta/Hardy-Z: a compiler proof need only
show how the named evaluator formed each interval in its decoded output. -/
structure RawBlockEndpointBinding
    (evaluateRaw : Request → Option ByteArray)
    (approximation : Approximation) : Type where
  endpoints : ∀ {request : Request} {outputBytes : ByteArray}
      {shard : ShardArtifact},
    evaluateRaw request = some outputBytes →
    parse outputBytes = some shard →
    shard.IsValid →
      ∀ artifact ∈ shard.artifacts,
        BlockEndpointBinding artifact approximation

namespace RawBlockEndpointBinding

/-- The source construction relation is sufficient for the finite half of
the operational producer.  The separate `AnalyticBridge` is still required
before any theorem about genuine rotated zeta is obtained. -/
def toRawApproximateEndpointDenotation
    {evaluateRaw : Request → Option ByteArray}
    {approximation : Approximation}
    (binding : RawBlockEndpointBinding evaluateRaw approximation) :
    RawApproximateEndpointDenotation evaluateRaw approximation where
  endpoints := by
    intro request outputBytes shard hraw hparse hvalid artifact hartifact
    exact (binding.endpoints hraw hparse hvalid artifact hartifact)
      |>.toApproximationRealization

end RawBlockEndpointBinding

end SparkInterval.Zeta.PT21SourceEndpointDenotation

end
