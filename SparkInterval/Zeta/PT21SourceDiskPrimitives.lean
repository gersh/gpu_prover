/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDisk

/-!
# Small static disk-operation contract for PT21 source proofs

This file intentionally imports only exact complex-disk arithmetic.  It keeps
the reusable DD add/subtract/multiply contract independent of every FFT
correctness theorem, so pointwise source kernels can elaborate without
loading the large transform environment.
-/

set_option autoImplicit false

namespace SparkInterval.Zeta.PT21SourceRadix2Denotation

open SparkInterval.Certified

/-- Exact disk negation used by the subtraction certificate adapter. -/
def primitiveNegateDisk (disk : ComplexDisk) : ComplexDisk :=
  ⟨-disk.re, -disk.im, disk.radius⟩

@[simp] theorem primitiveNegateDisk_center (disk : ComplexDisk) :
    (primitiveNegateDisk disk).center = -disk.center := by
  apply Complex.ext <;> simp [primitiveNegateDisk, ComplexDisk.center]

theorem primitiveNegateDisk_contains {disk : ComplexDisk} {value : ℂ}
    (hcontains : disk.ContainsComplex value) :
    (primitiveNegateDisk disk).ContainsComplex (-value) := by
  rw [ComplexDisk.ContainsComplex, primitiveNegateDisk_center]
  calc
    ‖-value - -disk.center‖ = ‖value - disk.center‖ := by
      rw [neg_sub_neg]
      exact norm_sub_rev disk.center value
    _ ≤ (disk.radius : ℝ) := hcontains

/-- Universal semantic contract for the three binary disk operations. -/
structure DiskPrimitives where
  add : ComplexDisk → ComplexDisk → ComplexDisk
  sub : ComplexDisk → ComplexDisk → ComplexDisk
  mul : ComplexDisk → ComplexDisk → ComplexDisk
  add_contains : ∀ {left right : ComplexDisk} {x y : ℂ},
    left.ContainsComplex x → right.ContainsComplex y →
      (add left right).ContainsComplex (x + y)
  sub_contains : ∀ {left right : ComplexDisk} {x y : ℂ},
    left.ContainsComplex x → right.ContainsComplex y →
      (sub left right).ContainsComplex (x - y)
  mul_contains : ∀ {left right : ComplexDisk} {x y : ℂ},
    left.ContainsComplex x → right.ContainsComplex y →
      (mul left right).ContainsComplex (x * y)

/-- Source implementation interface backed by exact-rational operation
certificates.  These witnesses are functions of operands in the static proof,
not serialized per-operation receipt records. -/
structure CertifiedPrimitiveImplementation where
  addCertificate : ComplexDisk → ComplexDisk →
    ComplexDisk.AddCertificate
  subCertificate : ComplexDisk → ComplexDisk →
    ComplexDisk.AddCertificate
  mulCertificate : ComplexDisk → ComplexDisk →
    ComplexDisk.MulCertificate
  add_left : ∀ left right,
    (addCertificate left right).left = left
  add_right : ∀ left right,
    (addCertificate left right).right = right
  add_check : ∀ left right,
    (addCertificate left right).check = true
  sub_left : ∀ left right,
    (subCertificate left right).left = left
  sub_right : ∀ left right,
    (subCertificate left right).right = primitiveNegateDisk right
  sub_check : ∀ left right,
    (subCertificate left right).check = true
  mul_left : ∀ left right,
    (mulCertificate left right).left = left
  mul_right : ∀ left right,
    (mulCertificate left right).right = right
  mul_check : ∀ left right,
    (mulCertificate left right).check = true

namespace CertifiedPrimitiveImplementation

/-- Exact-rational operation certificates discharge the static primitive
contract once and for all. -/
def toDiskPrimitives
    (implementation : CertifiedPrimitiveImplementation) : DiskPrimitives where
  add := fun left right =>
    (implementation.addCertificate left right).output
  sub := fun left right =>
    (implementation.subCertificate left right).output
  mul := fun left right =>
    (implementation.mulCertificate left right).output
  add_contains := by
    intro left right x y hx hy
    apply ComplexDisk.AddCertificate.output_contains_add
      (implementation.add_check left right)
    · rw [implementation.add_left]
      exact hx
    · rw [implementation.add_right]
      exact hy
  sub_contains := by
    intro left right x y hx hy
    have hsum := ComplexDisk.AddCertificate.output_contains_add
      (implementation.sub_check left right) (by
        rw [implementation.sub_left]
        exact hx) (by
        rw [implementation.sub_right]
        exact primitiveNegateDisk_contains hy)
    simpa only [sub_eq_add_neg] using hsum
  mul_contains := by
    intro left right x y hx hy
    apply ComplexDisk.MulCertificate.output_contains_mul
      (implementation.mul_check left right)
    · rw [implementation.mul_left]
      exact hx
    · rw [implementation.mul_right]
      exact hy

end CertifiedPrimitiveImplementation

end SparkInterval.Zeta.PT21SourceRadix2Denotation
