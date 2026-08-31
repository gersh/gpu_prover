/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDiskPrimitives
import SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-!
# Trace-free PT21 Gamma recurrence and Taylor-sum denotation

This module covers two non-FFT loops in the production DD source:

* `dd_build_gamma_rows`, whose next row is
  `((i * value) * two_pi_t) * stage_reciprocal`; and
* `dd_normalize_and_taylor_sum`, whose 23 terms are multiplied by the
  reciprocal transform length and accumulated in increasing stage order.

Both proofs are symbolic inductions over the stage count.  They use the same
static `DiskPrimitives` contract as the FFT proof and do not construct a
production row table or operation trace.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceTaylorSumDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceRadix2Denotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-- Exact zero disk used to initialize the source Taylor accumulator. -/
def zeroDisk : ComplexDisk := ⟨0, 0, 0⟩

theorem zeroDisk_contains_zero : zeroDisk.ContainsComplex 0 := by
  have hcenter : zeroDisk.center = 0 := by
    apply Complex.ext <;> norm_num [zeroDisk, ComplexDisk.center]
  rw [ComplexDisk.ContainsComplex, hcenter, sub_self, norm_zero]
  norm_num [zeroDisk]

/-! ## Gamma-row recurrence -/

/-- One exact update in `dd_build_gamma_rows`. -/
noncomputable def exactGammaStep (value twoPiT reciprocal : ℂ) : ℂ :=
  (Complex.I * value) * twoPiT * reciprocal

/-- One disk update in `dd_build_gamma_rows`.  Multiplication by `i` is an
exact centre rotation; the two binary operations use the static primitive
contract. -/
def diskGammaStep (ops : DiskPrimitives)
    (value twoPiT reciprocal : ComplexDisk) : ComplexDisk :=
  ops.mul
    (ops.mul
      (timesIDisk value)
      twoPiT)
    reciprocal

theorem diskGammaStep_contains
    {ops : DiskPrimitives}
    {valueDisk twoPiTDisk reciprocalDisk : ComplexDisk}
    {value twoPiT reciprocal : ℂ}
    (hvalue : valueDisk.ContainsComplex value)
    (htwoPiT : twoPiTDisk.ContainsComplex twoPiT)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    (diskGammaStep ops valueDisk twoPiTDisk reciprocalDisk).ContainsComplex
      (exactGammaStep value twoPiT reciprocal) := by
  exact ops.mul_contains
    (ops.mul_contains
      (timesIDisk_contains hvalue)
      htwoPiT)
    hreciprocal

/-- Row value stored at source stage `stage`, before the update to the next
row. -/
def diskGammaRow (ops : DiskPrimitives) (gamma0 twoPiT : ComplexDisk)
    (stageReciprocal : ℕ → ComplexDisk) : ℕ → ComplexDisk
  | 0 => gamma0
  | stage + 1 => diskGammaStep ops
      (diskGammaRow ops gamma0 twoPiT stageReciprocal stage)
      twoPiT (stageReciprocal stage)

/-- Exact complex recurrence corresponding to `diskGammaRow`. -/
noncomputable def exactGammaRow (gamma0 twoPiT : ℂ)
    (stageReciprocal : ℕ → ℂ) : ℕ → ℂ
  | 0 => gamma0
  | stage + 1 => exactGammaStep
      (exactGammaRow gamma0 twoPiT stageReciprocal stage)
      twoPiT (stageReciprocal stage)

/-- Every row of the literal source recurrence contains its exact complex
counterpart. -/
theorem diskGammaRow_contains
    {ops : DiskPrimitives}
    {gamma0Disk twoPiTDisk : ComplexDisk}
    {stageReciprocalDisk : ℕ → ComplexDisk}
    {gamma0 twoPiT : ℂ} {stageReciprocal : ℕ → ℂ}
    (hgamma0 : gamma0Disk.ContainsComplex gamma0)
    (htwoPiT : twoPiTDisk.ContainsComplex twoPiT)
    (hreciprocal : ∀ stage,
      (stageReciprocalDisk stage).ContainsComplex (stageReciprocal stage)) :
    ∀ stage,
      (diskGammaRow ops gamma0Disk twoPiTDisk stageReciprocalDisk stage)
        |>.ContainsComplex
          (exactGammaRow gamma0 twoPiT stageReciprocal stage) := by
  intro stage
  induction stage with
  | zero => exact hgamma0
  | succ stage induction =>
      exact diskGammaStep_contains induction htwoPiT (hreciprocal stage)

/-! ## Normalized 23-row Taylor accumulation -/

/-- Literal source-order accumulator through the first `count` stages. -/
def diskTaylorSum (ops : DiskPrimitives) (rows : ℕ → ComplexDisk)
    (reciprocalLength : ComplexDisk) : ℕ → ComplexDisk
  | 0 => zeroDisk
  | count + 1 => ops.add
      (diskTaylorSum ops rows reciprocalLength count)
      (ops.mul (rows count) reciprocalLength)

/-- Exact source-order Taylor sum through the first `count` stages. -/
noncomputable def exactTaylorSum (rows : ℕ → ℂ)
    (reciprocalLength : ℂ) : ℕ → ℂ
  | 0 => 0
  | count + 1 => exactTaylorSum rows reciprocalLength count +
      rows count * reciprocalLength

/-- The normalized Taylor accumulator encloses the exact source-order sum for
every stage count. -/
theorem diskTaylorSum_contains
    {ops : DiskPrimitives} {rows : ℕ → ComplexDisk}
    {exactRows : ℕ → ℂ} {reciprocalLengthDisk : ComplexDisk}
    {reciprocalLength : ℂ}
    (hrows : ∀ stage, (rows stage).ContainsComplex (exactRows stage))
    (hreciprocal : reciprocalLengthDisk.ContainsComplex reciprocalLength) :
    ∀ count,
      (diskTaylorSum ops rows reciprocalLengthDisk count).ContainsComplex
        (exactTaylorSum exactRows reciprocalLength count) := by
  intro count
  induction count with
  | zero => exact zeroDisk_contains_zero
  | succ count induction =>
      exact ops.add_contains induction
        (ops.mul_contains (hrows count) hreciprocal)

/-- Production specialization.  The theorem remains symbolic in all row
values and merely fixes the source loop count to 23. -/
theorem sourceTaylor23_contains
    {ops : DiskPrimitives} {rows : ℕ → ComplexDisk}
    {exactRows : ℕ → ℂ} {reciprocalLengthDisk : ComplexDisk}
    {reciprocalLength : ℂ}
    (hrows : ∀ stage, (rows stage).ContainsComplex (exactRows stage))
    (hreciprocal : reciprocalLengthDisk.ContainsComplex reciprocalLength) :
    (diskTaylorSum ops rows reciprocalLengthDisk 23).ContainsComplex
      (exactTaylorSum exactRows reciprocalLength 23) :=
  diskTaylorSum_contains hrows hreciprocal 23

end SparkInterval.Zeta.PT21SourceTaylorSumDenotation

end
