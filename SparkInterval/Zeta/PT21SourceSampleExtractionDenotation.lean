/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskDD
import SparkInterval.Zeta.PT21SourceEndpointDenotation
import SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-!
# PT21 DD complex-disk sample extraction

The final CUDA kernel writes two adjacent `RealDisk106` records for every
complex output disk: first its real DD centre and then its imaginary DD
centre, with the same radius in both records.  This module proves that byte
field projection and its exact rational meaning.

In particular, `realEndpointBinding` connects the actual five-word DD disk
layout to the three-word host `make_endpoint` route.  Its hypotheses are just
the two finite endpoint containments for the approximation ball; the theorem
derives the single rational radius inequality expected by
`DecodedRealDiskEndpointBinding`.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceSampleExtractionDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Zeta.PT21EndpointApproximationDenotation
open SparkInterval.Zeta.PT21SourceEndpointDenotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

abbrev RawDD := SparkInterval.Certified.ComplexDisk.DD.RawDD
abbrev RawComplexDisk106 := SparkInterval.Certified.ComplexDisk.DD.RawDisk
abbrev RawRealDisk106 :=
  SparkInterval.Certified.ComplexDisk.Containment.Wire.RawRealDisk106

/-- Literal field projection for `samples[2 * index]`. -/
def extractRealRaw (raw : RawComplexDisk106) : RawRealDisk106 where
  centerHiBits := raw.re.hiBits
  centerLoBits := raw.re.loBits
  radiusBits := raw.radiusBits

/-- Literal field projection for `samples[2 * index + 1]`. -/
def extractImagRaw (raw : RawComplexDisk106) : RawRealDisk106 where
  centerHiBits := raw.im.hiBits
  centerLoBits := raw.im.loBits
  radiusBits := raw.radiusBits

/-- Real-coordinate disk emitted by the extraction kernel. -/
def realProjection (disk : ComplexDisk) : ComplexDisk :=
  ⟨disk.re, 0, disk.radius⟩

/-- Imaginary-coordinate disk emitted by the extraction kernel. -/
def imagProjection (disk : ComplexDisk) : ComplexDisk :=
  ⟨disk.im, 0, disk.radius⟩

/-- Exact decoding commutes with the real field projection. -/
theorem extractRealRaw_decode {raw : RawComplexDisk106} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (extractRealRaw raw).decode = some (realProjection disk) := by
  unfold SparkInterval.Certified.ComplexDisk.DD.RawDisk.decode at hdecode
  unfold SparkInterval.Certified.ComplexDisk.DD.RawDD.decode at hdecode
  unfold SparkInterval.Certified.ComplexDisk.Containment.Wire.RawRealDisk106.decode
  unfold extractRealRaw
  cases hreHi : Binary64.decodeFinite raw.re.hiBits <;> simp [hreHi] at hdecode ⊢
  cases hreLo : Binary64.decodeFinite raw.re.loBits <;> simp [hreLo] at hdecode ⊢
  cases himHi : Binary64.decodeFinite raw.im.hiBits <;> simp [himHi] at hdecode
  cases himLo : Binary64.decodeFinite raw.im.loBits <;> simp [himLo] at hdecode
  cases hradius : Binary64.decodeFinite raw.radiusBits <;>
    simp [hradius, realProjection] at hdecode ⊢
  cases hdecode
  constructor <;> rfl

/-- Exact decoding commutes with the imaginary field projection. -/
theorem extractImagRaw_decode {raw : RawComplexDisk106} {disk : ComplexDisk}
    (hdecode : raw.decode = some disk) :
    (extractImagRaw raw).decode = some (imagProjection disk) := by
  unfold SparkInterval.Certified.ComplexDisk.DD.RawDisk.decode at hdecode
  unfold SparkInterval.Certified.ComplexDisk.DD.RawDD.decode at hdecode
  unfold SparkInterval.Certified.ComplexDisk.Containment.Wire.RawRealDisk106.decode
  unfold extractImagRaw
  cases hreHi : Binary64.decodeFinite raw.re.hiBits <;> simp [hreHi] at hdecode
  cases hreLo : Binary64.decodeFinite raw.re.loBits <;> simp [hreLo] at hdecode
  cases himHi : Binary64.decodeFinite raw.im.hiBits <;> simp [himHi] at hdecode ⊢
  cases himLo : Binary64.decodeFinite raw.im.loBits <;> simp [himLo] at hdecode ⊢
  cases hradius : Binary64.decodeFinite raw.radiusBits <;>
    simp [hradius, imagProjection] at hdecode ⊢
  cases hdecode
  constructor <;> rfl

@[simp] theorem realProjection_eq_unary (disk : ComplexDisk) :
    realProjection disk = realProjectionDisk disk := rfl

theorem realProjection_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (realProjection disk).ContainsComplex (value.re : ℂ) := by
  rw [realProjection_eq_unary]
  exact realProjectionDisk_contains hcontains

theorem imagProjection_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (imagProjection disk).ContainsComplex (value.im : ℂ) := by
  rw [ComplexDisk.ContainsComplex]
  have him := Complex.abs_im_le_norm (value - disk.center)
  have hsub : ((value.im : ℂ) - (imagProjection disk).center) =
      (((value - disk.center).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [imagProjection, ComplexDisk.center]
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  exact him.trans hcontains

/-! ## Endpoint-ball handoff -/

/-- For a real-centred disk, containment of the two symmetric endpoints is
equivalent to the single centre-distance-plus-radius inequality used by the
host endpoint binding. -/
theorem ballBudget_of_endpoint_contains
    {disk : ComplexDisk} {value error : ℝ}
    (him : disk.im = 0) (herror : 0 ≤ error)
    (hlower : disk.ContainsComplex ((value - error : ℝ) : ℂ))
    (hupper : disk.ContainsComplex ((value + error : ℝ) : ℂ)) :
    |value - (disk.re : ℝ)| + error ≤ (disk.radius : ℝ) := by
  rw [ComplexDisk.ContainsComplex] at hlower hupper
  have hlowerEq :
      ((value - error : ℝ) : ℂ) - disk.center =
        (((value - (disk.re : ℝ)) - error : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ComplexDisk.center, him]
    ring
  have hupperEq :
      ((value + error : ℝ) : ℂ) - disk.center =
        (((value - (disk.re : ℝ)) + error : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ComplexDisk.center, him]
    ring
  have hlower' : |(value - (disk.re : ℝ)) - error| ≤
      (disk.radius : ℝ) := by
    rw [hlowerEq, Complex.norm_real, Real.norm_eq_abs] at hlower
    exact hlower
  have hupper' : |(value - (disk.re : ℝ)) + error| ≤
      (disk.radius : ℝ) := by
    rw [hupperEq, Complex.norm_real, Real.norm_eq_abs] at hupper
    exact hupper
  by_cases hvalue : 0 ≤ value - (disk.re : ℝ)
  · rw [abs_of_nonneg (add_nonneg hvalue herror)] at hupper'
    rw [abs_of_nonneg hvalue]
    exact hupper'
  · have hvalue' : value - (disk.re : ℝ) ≤ 0 := le_of_not_ge hvalue
    have hnegative : (value - (disk.re : ℝ)) - error ≤ 0 := by linarith
    rw [abs_of_nonpos hnegative] at hlower'
    rw [abs_of_nonpos hvalue']
    linarith

/-- A decoded real extraction plus endpoint containment yields exactly the
finite source ball predicate consumed by `make_endpoint`. -/
theorem extractedReal_containsApproximationBallAt
    {raw : RawComplexDisk106} {disk : ComplexDisk}
    {approximation : Approximation} {x : ℚ}
    (hdecode : raw.decode = some disk)
    (herror : 0 ≤ approximation.error (x : ℝ))
    (hlower : (realProjection disk).ContainsComplex
      ((approximation.value (x : ℝ) - approximation.error (x : ℝ) : ℝ) : ℂ))
    (hupper : (realProjection disk).ContainsComplex
      ((approximation.value (x : ℝ) + approximation.error (x : ℝ) : ℝ) : ℂ)) :
    ∀ extracted : ComplexDisk,
      (extractRealRaw raw).decode = some extracted →
        PT21SourceEndpointDenotation.SourceDisk.ContainsApproximationBallAt
          extracted approximation x := by
  intro extracted hextracted
  have hprojection := extractRealRaw_decode hdecode
  rw [hextracted] at hprojection
  cases hprojection
  refine ⟨rfl, ?_, herror, ?_⟩
  · have hlowerNorm : (0 : ℝ) ≤ ((realProjection disk).radius : ℝ) :=
      (norm_nonneg _).trans hlower
    exact_mod_cast hlowerNorm
  · exact ballBudget_of_endpoint_contains rfl herror hlower hupper

/-- Full field-level binding from a DD complex output to one successful host
real endpoint. -/
def realEndpointBinding
    {raw : RawComplexDisk106} {disk : ComplexDisk}
    {endpoint : PT21ArtifactBinding.SignedEndpoint}
    {approximation : Approximation} {x : ℚ}
    (hdecode : raw.decode = some disk)
    (hendpoint : RawRealDisk106.decodeSignedEndpoint (extractRealRaw raw) =
      some endpoint)
    (herror : 0 ≤ approximation.error (x : ℝ))
    (hlower : (realProjection disk).ContainsComplex
      ((approximation.value (x : ℝ) - approximation.error (x : ℝ) : ℝ) : ℂ))
    (hupper : (realProjection disk).ContainsComplex
      ((approximation.value (x : ℝ) + approximation.error (x : ℝ) : ℝ) : ℂ)) :
    DecodedRealDiskEndpointBinding (extractRealRaw raw) endpoint
      approximation x :=
  DecodedRealDiskEndpointBinding.ofDecoded
    (extractRealRaw_decode hdecode) hendpoint
    (extractedReal_containsApproximationBallAt hdecode herror hlower hupper
      _ (extractRealRaw_decode hdecode))

end SparkInterval.Zeta.PT21SourceSampleExtractionDenotation

end
