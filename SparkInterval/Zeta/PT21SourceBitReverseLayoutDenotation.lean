/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Dirichlet.FactoredSmallQDFTCorrectness
import SparkInterval.Zeta.PT21SourceGridLayoutDenotation

/-!
# Exact PT21 CUDA bit-reversal layout

This is the small source-facing subset of the CUDA bit-reversal development.
It proves that `__brev(position) >> (32 - logLength)` is the verified
low-`logLength` reversal, packages it as an involutive permutation, and
combines it with the row-major line layout.  The proof is symbolic in the
transform size and materializes no transform state.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceBitReverseLayoutDenotation

open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceGridLayoutDenotation

/-- Extending a low-bit reversal with high zero input bits appends low zero
output bits. -/
theorem reverseBits_extend {bits extra index : ℕ}
    (hindex : index < 2 ^ bits) :
    reverseBits (bits + extra) index =
      reverseBits bits index * 2 ^ extra := by
  induction extra with
  | zero => simp
  | succ extra induction =>
      have hbits : bits ≤ bits + extra := Nat.le_add_right _ _
      have hpow : 2 ^ bits ≤ 2 ^ (bits + extra) :=
        Nat.pow_le_pow_right (by omega) hbits
      have hindex' : index < 2 ^ (bits + extra) :=
        lt_of_lt_of_le hindex hpow
      rw [show bits + (extra + 1) = (bits + extra) + 1 by omega]
      have hextend :
          reverseBits ((bits + extra) + 1) index =
            2 * reverseBits (bits + extra) index := by
        simpa using reverseBits_highBit (bits + extra) index 0 hindex'
          (by omega)
      rw [hextend, induction]
      simp [pow_succ]
      ring

/-- Natural semantics of the source expression using CUDA's fixed 32-bit
`__brev`. -/
def cudaBrevShift (logLength position : ℕ) : ℕ :=
  reverseBits 32 position / 2 ^ (32 - logLength)

theorem cudaBrevShift_eq_reverseBits {logLength position : ℕ}
    (_hlogPositive : 0 < logLength) (hlog : logLength ≤ 32)
    (hposition : position < 2 ^ logLength) :
    cudaBrevShift logLength position = reverseBits logLength position := by
  have hdecomp : logLength + (32 - logLength) = 32 := by omega
  have hextend := reverseBits_extend
    (bits := logLength) (extra := 32 - logLength) hposition
  rw [hdecomp] at hextend
  unfold cudaBrevShift
  rw [hextend]
  exact Nat.mul_div_left _ (Nat.pow_pos (by omega))

/-- Typed low-bit reversal. -/
def bitReverseIndex {logLength : ℕ}
    (position : Fin (2 ^ logLength)) : Fin (2 ^ logLength) :=
  ⟨reverseBits logLength position.val,
    reverseBits_lt_two_pow logLength position.val⟩

@[simp] theorem bitReverseIndex_val {logLength : ℕ}
    (position : Fin (2 ^ logLength)) :
    (bitReverseIndex position).val = reverseBits logLength position.val :=
  rfl

@[simp] theorem bitReverseIndex_involutive {logLength : ℕ}
    (position : Fin (2 ^ logLength)) :
    bitReverseIndex (bitReverseIndex position) = position := by
  apply Fin.ext
  simp [reverseBits_involutive _ _ position.isLt]

/-- The exact source permutation used by the three bit-reverse scatter
kernels. -/
def bitReversePermutation (logLength : ℕ) :
    Equiv.Perm (Fin (2 ^ logLength)) where
  toFun := bitReverseIndex
  invFun := bitReverseIndex
  left_inv := bitReverseIndex_involutive
  right_inv := bitReverseIndex_involutive

@[simp] theorem bitReversePermutation_apply {logLength : ℕ}
    (position : Fin (2 ^ logLength)) :
    bitReversePermutation logLength position = bitReverseIndex position :=
  rfl

/-- Literal flattened destination `line * length + reverse(position)`. -/
def bitReversedRowMajorIndex {lines logLength : ℕ}
    (line : Fin lines) (position : Fin (2 ^ logLength)) :
    Fin (lines * 2 ^ logLength) :=
  rowMajorIndex line (bitReverseIndex position)

@[simp] theorem bitReversedRowMajorIndex_val {lines logLength : ℕ}
    (line : Fin lines) (position : Fin (2 ^ logLength)) :
    (bitReversedRowMajorIndex line position).val =
      line.val * 2 ^ logLength + reverseBits logLength position.val :=
  rfl

theorem bitReversedRowMajorIndex_val_eq_cuda {lines logLength : ℕ}
    (hlogPositive : 0 < logLength) (hlog : logLength ≤ 32)
    (line : Fin lines) (position : Fin (2 ^ logLength)) :
    (bitReversedRowMajorIndex line position).val =
      line.val * 2 ^ logLength + cudaBrevShift logLength position.val := by
  rw [bitReversedRowMajorIndex_val,
    cudaBrevShift_eq_reverseBits hlogPositive hlog position.isLt]

/-- Distinct logical workers have distinct bit-reversed destinations. -/
theorem bitReversedRowMajorIndex_injective {lines logLength : ℕ} :
    Function.Injective
      (fun coordinate : Fin lines × Fin (2 ^ logLength) =>
        bitReversedRowMajorIndex coordinate.1 coordinate.2) := by
  intro left right heq
  have haddress :
      rowMajorIndex left.1 (bitReverseIndex left.2) =
        rowMajorIndex right.1 (bitReverseIndex right.2) := by
    simpa [bitReversedRowMajorIndex] using heq
  have hrow := congrArg
    (rowMajorCoordinates (lines := lines) (length := 2 ^ logLength)
      (Nat.pow_pos (by omega))) haddress
  simp only [rowMajorCoordinates_index] at hrow
  apply Prod.ext_iff.mpr
  refine ⟨congrArg (fun pair => pair.1) hrow, ?_⟩
  have hreverse := congrArg (fun pair => pair.2) hrow
  have := congrArg bitReverseIndex hreverse
  simpa using this

/-- Reading the destination written by a source position recovers exactly
that raw input value. -/
theorem bitReverseScatter_write {logLength : ℕ} {Value : Type}
    (input : Fin (2 ^ logLength) → Value)
    (position : Fin (2 ^ logLength)) :
    scatter (bitReversePermutation logLength) input
        (bitReverseIndex position) = input position := by
  exact scatter_write (bitReversePermutation logLength) input position

end SparkInterval.Zeta.PT21SourceBitReverseLayoutDenotation

end
