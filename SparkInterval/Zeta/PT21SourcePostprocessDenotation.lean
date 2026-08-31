/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceErrorWideningDenotation
import SparkInterval.Zeta.PT21SourceDiskPrimitives

/-!
# Trace-free PT21 copy, postprocess, and product kernels

This module transcribes the three pointwise kernels between PT21's row FFTs:

* `dd_copy_add_g_error`;
* `dd_postprocess_G`, including truncation above `length / 2`, multiplication
  by the exact constant `21/128`, square-error widening, and the parity sign;
* `dd_pointwise_products`.

The only non-arithmetic input is a `CoordinateBounded` witness for each
explicit source error.  The proofs are pointwise and symbolic, so no row or
transform-sized state is evaluated or allocated by Lean.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourcePostprocessDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceRadix2Denotation
open SparkInterval.Zeta.PT21SourceErrorWideningDenotation

/-- Exact zero value written by the truncated branch. -/
def zeroDisk : ComplexDisk := ⟨0, 0, 0⟩

theorem zeroDisk_contains_zero : zeroDisk.ContainsComplex 0 := by
  have hcenter : zeroDisk.center = 0 := by
    apply Complex.ext <;> norm_num [zeroDisk, ComplexDisk.center]
  rw [ComplexDisk.ContainsComplex, hcenter, sub_self, norm_zero]
  norm_num [zeroDisk]

/-- Exact decoded disk for the source constant `inverse_A1 = 21/128`. -/
def inverseA1Disk : ComplexDisk := ⟨21 / 128, 0, 0⟩

/-- Mathematical value of the source constant `inverse_A1`. -/
def inverseA1Value : ℂ := ((21 / 128 : ℚ) : ℂ)

theorem inverseA1Disk_contains :
    inverseA1Disk.ContainsComplex inverseA1Value := by
  have hcenter : inverseA1Disk.center = inverseA1Value := by
    apply Complex.ext <;>
      norm_num [inverseA1Disk, inverseA1Value, ComplexDisk.center]
  rw [ComplexDisk.ContainsComplex, hcenter, sub_self, norm_zero]
  norm_num [inverseA1Disk]

/-! ## `dd_copy_add_g_error` -/

/-- Literal source operation for one cell of `dd_copy_add_g_error`. -/
def diskCopyAddGError (widening : ErrorWideningPrimitive)
    (input : ComplexDisk) (error : ℚ) : ComplexDisk :=
  widening.addSquareError input error

/-- Exact value represented by a copied cell plus its admitted source
perturbation. -/
def exactCopyAddGError (input delta : ℂ) : ℂ := input + delta

theorem diskCopyAddGError_contains
    {widening : ErrorWideningPrimitive}
    {inputDisk : ComplexDisk} {input delta : ℂ} {error : ℚ}
    (hinput : inputDisk.ContainsComplex input)
    (hdelta : CoordinateBounded delta error) :
    (diskCopyAddGError widening inputDisk error).ContainsComplex
      (exactCopyAddGError input delta) :=
  widening.addSquareError_contains hinput hdelta

/-! ## `dd_postprocess_G` -/

/-- Exact expression for one source postprocess worker.  `delta` is the
coordinate-square perturbation covered by `transform_error`; it is absent in
the branch that deliberately truncates the row to zero. -/
def exactPostprocessG {length : ℕ} (row delta : Fin length → ℂ)
    (index : Fin length) : ℂ :=
  if index.val > length / 2 then 0
  else parityValue index.val
    (row index * inverseA1Value + delta index)

/-- Literal disk expression for one `dd_postprocess_G` worker. -/
def diskPostprocessG {length : ℕ} (ops : DiskPrimitives)
    (widening : ErrorWideningPrimitive)
    (row : Fin length → ComplexDisk) (transformError : ℚ)
    (index : Fin length) : ComplexDisk :=
  if index.val > length / 2 then zeroDisk
  else
    parityDisk index.val
      (widening.addSquareError
        (ops.mul (row index) inverseA1Disk) transformError)

/-- The complete postprocess branch contains the exact scaled/truncated
source expression and its explicit coordinate-square transform allowance. -/
theorem diskPostprocessG_contains {length : ℕ}
    {ops : DiskPrimitives} {widening : ErrorWideningPrimitive}
    {row : Fin length → ComplexDisk} {exactRow delta : Fin length → ℂ}
    {transformError : ℚ}
    (hrow : ∀ index, (row index).ContainsComplex (exactRow index))
    (hdelta : ∀ index, CoordinateBounded (delta index) transformError) :
    ∀ index,
      (diskPostprocessG ops widening row transformError index).ContainsComplex
        (exactPostprocessG exactRow delta index) := by
  intro index
  by_cases htruncate : index.val > length / 2
  · simpa [diskPostprocessG, exactPostprocessG, htruncate] using
      zeroDisk_contains_zero
  · have hscaled := ops.mul_contains (hrow index) inverseA1Disk_contains
    have hwidened := widening.addSquareError_contains hscaled (hdelta index)
    simpa [diskPostprocessG, exactPostprocessG, htruncate,
      inverseA1Value] using parityDisk_contains hwidened

/-! ## `dd_pointwise_products` -/

/-- Literal pointwise product kernel. -/
def diskPointwiseProduct (ops : DiskPrimitives)
    (left right : ComplexDisk) : ComplexDisk :=
  ops.mul left right

theorem diskPointwiseProduct_contains
    {ops : DiskPrimitives} {leftDisk rightDisk : ComplexDisk}
    {left right : ℂ}
    (hleft : leftDisk.ContainsComplex left)
    (hright : rightDisk.ContainsComplex right) :
    (diskPointwiseProduct ops leftDisk rightDisk).ContainsComplex
      (left * right) :=
  ops.mul_contains hleft hright

/-- Array-shaped form matching the source grid-stride loop. -/
theorem diskPointwiseProducts_contains {count : ℕ}
    {ops : DiskPrimitives}
    {left right : Fin count → ComplexDisk}
    {exactLeft exactRight : Fin count → ℂ}
    (hleft : ∀ index, (left index).ContainsComplex (exactLeft index))
    (hright : ∀ index, (right index).ContainsComplex (exactRight index)) :
    ∀ index,
      (diskPointwiseProduct ops (left index) (right index)).ContainsComplex
        (exactLeft index * exactRight index) := by
  intro index
  exact diskPointwiseProduct_contains (hleft index) (hright index)

end SparkInterval.Zeta.PT21SourcePostprocessDenotation

end
