/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

/-!
# Symbolic CUDA grid-stride and layout denotation for PT21

This module proves the reusable finite layout facts used by the PT21 CUDA
kernels:

* every logical index has a canonical grid-stride owner;
* row-major flattening and unflattening preserve line and position;
* a permutation scatter has no semantic write ambiguity; and
* pointwise arrays of statically checked decoded DD calls preserve complex
  containment.

The statements are symbolic in the array cardinality.  They neither launch a
kernel nor construct a production-sized array or operation trace.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceGridLayoutDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

/-! ## Grid-stride ownership -/

/-- One logical visit by a CUDA grid-stride loop with `threads` physical
threads in the whole launch. -/
structure GridStrideCoordinate (threads : ℕ) where
  thread : Fin threads
  iteration : ℕ

namespace GridStrideCoordinate

def address {threads : ℕ} (coordinate : GridStrideCoordinate threads) : ℕ :=
  coordinate.thread.val + coordinate.iteration * threads

/-- Canonical owner of a logical index.  Positivity is the explicit launch
guard corresponding to a nonempty CUDA grid. -/
def owner {threads : ℕ} (hthreads : 0 < threads) (index : ℕ) :
    GridStrideCoordinate threads where
  thread := ⟨index % threads, Nat.mod_lt index hthreads⟩
  iteration := index / threads

@[simp] theorem owner_address {threads : ℕ} (hthreads : 0 < threads)
    (index : ℕ) :
    (owner hthreads index).address = index := by
  rw [address, owner]
  simpa [Nat.mul_comm] using Nat.mod_add_div index threads

/-- The source guard `flat < count` admits the canonical owner of every live
logical cell. -/
theorem owner_is_live {threads count index : ℕ}
    (hthreads : 0 < threads) (hindex : index < count) :
    (owner hthreads index).address < count := by
  simpa using hindex

/-- A grid-stride address recovers its physical thread as the remainder. -/
theorem address_mod {threads : ℕ} (_hthreads : 0 < threads)
    (coordinate : GridStrideCoordinate threads) :
    coordinate.address % threads = coordinate.thread.val := by
  simp [address, Nat.add_mod,
    Nat.mod_eq_of_lt coordinate.thread.isLt]

/-- A grid-stride address recovers its loop iteration as the quotient. -/
theorem address_div {threads : ℕ} (hthreads : 0 < threads)
    (coordinate : GridStrideCoordinate threads) :
    coordinate.address / threads = coordinate.iteration := by
  rw [address, Nat.mul_comm coordinate.iteration threads,
    Nat.add_mul_div_left coordinate.thread.val
    coordinate.iteration hthreads]
  rw [Nat.div_eq_of_lt coordinate.thread.isLt, Nat.zero_add]

/-- There is exactly one physical `(thread, iteration)` owner per logical
index, so pointwise source writes cannot race with each other. -/
theorem address_injective {threads : ℕ} (hthreads : 0 < threads) :
    Function.Injective (@address threads) := by
  intro left right heq
  have hthread : left.thread = right.thread := by
    apply Fin.ext
    rw [← address_mod hthreads left, heq, address_mod hthreads right]
  have hiteration : left.iteration = right.iteration := by
    rw [← address_div hthreads left, heq, address_div hthreads right]
  cases left
  cases right
  simp_all

end GridStrideCoordinate

/-! ## Row-major line layout -/

/-- Literal source address `line * length + position`. -/
def rowMajorIndex {lines length : ℕ}
    (line : Fin lines) (position : Fin length) : Fin (lines * length) :=
  ⟨line.val * length + position.val, by
    have := position.isLt
    have := line.isLt
    nlinarith⟩

@[simp] theorem rowMajorIndex_val {lines length : ℕ}
    (line : Fin lines) (position : Fin length) :
    (rowMajorIndex line position).val = line.val * length + position.val :=
  rfl

/-- Decode a live flat source address into its line and position. -/
def rowMajorCoordinates {lines length : ℕ} (hlength : 0 < length)
    (flat : Fin (lines * length)) : Fin lines × Fin length :=
  (⟨flat.val / length, by
      rw [Nat.div_lt_iff_lt_mul hlength]
      exact flat.isLt⟩,
    ⟨flat.val % length, Nat.mod_lt flat.val hlength⟩)

@[simp] theorem rowMajorCoordinates_index {lines length : ℕ}
    (hlength : 0 < length) (line : Fin lines) (position : Fin length) :
    rowMajorCoordinates hlength (rowMajorIndex line position) =
      (line, position) := by
  apply Prod.ext
  · apply Fin.ext
    change (line.val * length + position.val) / length = line.val
    rw [show line.val * length = length * line.val by
        exact Nat.mul_comm _ _,
      Nat.mul_add_div hlength, Nat.div_eq_of_lt position.isLt,
      Nat.add_zero]
  · apply Fin.ext
    change (line.val * length + position.val) % length = position.val
    rw [show line.val * length = length * line.val by
        exact Nat.mul_comm _ _,
      Nat.mul_add_mod, Nat.mod_eq_of_lt position.isLt]

@[simp] theorem rowMajorIndex_coordinates {lines length : ℕ}
    (hlength : 0 < length) (flat : Fin (lines * length)) :
    rowMajorIndex (rowMajorCoordinates hlength flat).1
      (rowMajorCoordinates hlength flat).2 = flat := by
  apply Fin.ext
  simp [rowMajorIndex, rowMajorCoordinates]
  simpa [Nat.mul_comm] using Nat.div_add_mod flat.val length

theorem rowMajorIndex_injective {lines length : ℕ}
    (hlength : 0 < length) :
    Function.Injective
      (fun coordinate : Fin lines × Fin length =>
        rowMajorIndex coordinate.1 coordinate.2) := by
  intro left right heq
  have := congrArg (rowMajorCoordinates hlength) heq
  simpa using this

/-! ## Collision-free permutation scatter -/

/-- Value found at each destination after a pointwise permutation scatter. -/
def scatter {count : ℕ} {Value : Type}
    (permutation : Equiv.Perm (Fin count))
    (input : Fin count → Value) : Fin count → Value :=
  fun destination => input (permutation.symm destination)

@[simp] theorem scatter_write {count : ℕ} {Value : Type}
    (permutation : Equiv.Perm (Fin count))
    (input : Fin count → Value) (source : Fin count) :
    scatter permutation input (permutation source) = input source := by
  simp [scatter]

/-- Decoding commutes pointwise with a layout-only scatter. -/
theorem scatter_decode {count : ℕ} {Raw Value : Type}
    (decode : Raw → Option Value) (permutation : Equiv.Perm (Fin count))
    (input : Fin count → Raw) (decoded : Fin count → Value)
    (hdecode : ∀ index, decode (input index) = some (decoded index)) :
    ∀ destination,
      decode (scatter permutation input destination) =
        some (scatter permutation decoded destination) := by
  intro destination
  simpa [scatter] using hdecode (permutation.symm destination)

/-! ## Decoded pointwise DD kernels -/

/-- Exact postcondition for one raw decoded binary call. -/
def DecodedBinaryCall (operation : ℂ → ℂ → ℂ)
    (leftRaw rightRaw outputRaw : RawDisk) : Prop :=
  ∀ {left right : ComplexDisk},
    leftRaw.decode = some left → rightRaw.decode = some right →
      ∀ {x y : ℂ}, left.ContainsComplex x → right.ContainsComplex y →
        ∃ output : ComplexDisk,
          outputRaw.decode = some output ∧
            output.ContainsComplex (operation x y)

theorem AddCallBinding.toDecodedBinaryCall
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : AddCallBinding leftRaw rightRaw outputRaw) :
    DecodedBinaryCall (fun x y => x + y) leftRaw rightRaw outputRaw := by
  intro left right hleft hright x y hx hy
  exact binding.output_contains hleft hright hx hy

theorem SubCallBinding.toDecodedBinaryCall
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : SubCallBinding leftRaw rightRaw outputRaw) :
    DecodedBinaryCall (fun x y => x - y) leftRaw rightRaw outputRaw := by
  intro left right hleft hright x y hx hy
  exact binding.output_contains hleft hright hx hy

theorem MulCallBinding.toDecodedBinaryCall
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : MulCallBinding leftRaw rightRaw outputRaw) :
    DecodedBinaryCall (fun x y => x * y) leftRaw rightRaw outputRaw := by
  intro left right hleft hright x y hx hy
  exact binding.output_contains hleft hright hx hy

/-- Symbolic lift of pointwise raw DD calls to an entire CUDA logical array.
Choice only packages already-proved per-index decoded outputs; no array value
is evaluated. -/
theorem decodedBinaryKernel_contains {count : ℕ}
    {operation : ℂ → ℂ → ℂ}
    {leftRaw rightRaw outputRaw : Fin count → RawDisk}
    {left right : Fin count → ComplexDisk}
    {exactLeft exactRight : Fin count → ℂ}
    (hcalls : ∀ index, DecodedBinaryCall operation
      (leftRaw index) (rightRaw index) (outputRaw index))
    (hleftDecode : ∀ index, (leftRaw index).decode = some (left index))
    (hrightDecode : ∀ index, (rightRaw index).decode = some (right index))
    (hleft : ∀ index, (left index).ContainsComplex (exactLeft index))
    (hright : ∀ index, (right index).ContainsComplex (exactRight index)) :
    ∃ output : Fin count → ComplexDisk,
      (∀ index, (outputRaw index).decode = some (output index)) ∧
      ∀ index, (output index).ContainsComplex
        (operation (exactLeft index) (exactRight index)) := by
  have hexists : ∀ index : Fin count, ∃ output : ComplexDisk,
      (outputRaw index).decode = some output ∧
        output.ContainsComplex
          (operation (exactLeft index) (exactRight index)) := by
    intro index
    exact hcalls index (hleftDecode index) (hrightDecode index)
      (hleft index) (hright index)
  choose output houtputDecode houtput using hexists
  exact ⟨output, houtputDecode, houtput⟩

end SparkInterval.Zeta.PT21SourceGridLayoutDenotation

end
