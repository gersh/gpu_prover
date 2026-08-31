/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDRowConvolutionDenotation
import SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation

/-!
# PT21 normalized Taylor rows to the retained half

This is the array-shaped denotation of `dd_normalize_and_taylor_sum`.  The
source computes only indices below `length/2`; Lean follows that exact domain
and proves the loop by reusing one symbolic induction over the Taylor count.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDTaylorRetainedDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
open SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation
open SparkInterval.Zeta.PT21SourceTaylorSumDenotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-- Literal retained output word at one index. -/
def rawTaylorRetained (primitives : RawDiskPrimitiveImplementation)
    {length : ℕ} (rows : ℕ → Fin (length / 2) → RawDisk)
    (reciprocalLength : RawDisk) (count : ℕ)
    (index : Fin (length / 2)) : RawDisk :=
  rawTaylorSum primitives (fun stage => rows stage index)
    reciprocalLength count

/-- Exact normalized Taylor expression at one retained index. -/
noncomputable def exactTaylorRetained {length : ℕ}
    (rows : ℕ → Fin (length / 2) → ℂ) (reciprocalLength : ℂ)
    (count : ℕ) (index : Fin (length / 2)) : ℂ :=
  exactTaylorSum (fun stage => rows stage index) reciprocalLength count

def TaylorRetainedSafe (primitives : RawDiskPrimitiveImplementation)
    {length : ℕ} (rows : ℕ → Fin (length / 2) → RawDisk)
    (reciprocalLength : RawDisk) (count : ℕ) : Prop :=
  ∀ index, TaylorRunSafe primitives (fun stage => rows stage index)
    reciprocalLength count

/-- All retained source outputs decode and contain their exact source-order
Taylor sums.  No unretained output cell is postulated. -/
theorem rawTaylorRetained_contains {length count : ℕ}
    {primitives : RawDiskPrimitiveImplementation}
    {rowRaw : ℕ → Fin (length / 2) → RawDisk}
    {rowDisks : ℕ → Fin (length / 2) → ComplexDisk}
    {exactRows : ℕ → Fin (length / 2) → ℂ}
    {reciprocalRaw : RawDisk} {reciprocalDisk : ComplexDisk}
    {reciprocal : ℂ}
    (hsafe : TaylorRetainedSafe primitives rowRaw reciprocalRaw count)
    (hrowDecode : ∀ stage index,
      (rowRaw stage index).decode = some (rowDisks stage index))
    (hrows : ∀ stage index,
      (rowDisks stage index).ContainsComplex (exactRows stage index))
    (hreciprocalDecode : reciprocalRaw.decode = some reciprocalDisk)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    ∀ index, ∃ output : ComplexDisk,
      (rawTaylorRetained primitives rowRaw reciprocalRaw count index).decode =
        some output ∧
      output.ContainsComplex
        (exactTaylorRetained exactRows reciprocal count index) := by
  intro index
  simpa [rawTaylorRetained, exactTaylorRetained] using
    (rawTaylorSum_contains
      (primitives := primitives)
      (hrowDecode := fun stage => hrowDecode stage index)
      (hrows := fun stage => hrows stage index)
      (hreciprocalDecode := hreciprocalDecode)
      (hreciprocal := hreciprocal) count (hsafe index))

/-- Production specialization: exactly 23 terms. -/
theorem rawSourceTaylorRetained23_contains {length : ℕ}
    {primitives : RawDiskPrimitiveImplementation}
    {rowRaw : ℕ → Fin (length / 2) → RawDisk}
    {rowDisks : ℕ → Fin (length / 2) → ComplexDisk}
    {exactRows : ℕ → Fin (length / 2) → ℂ}
    {reciprocalRaw : RawDisk} {reciprocalDisk : ComplexDisk}
    {reciprocal : ℂ}
    (hsafe : TaylorRetainedSafe primitives rowRaw reciprocalRaw 23)
    (hrowDecode : ∀ stage index,
      (rowRaw stage index).decode = some (rowDisks stage index))
    (hrows : ∀ stage index,
      (rowDisks stage index).ContainsComplex (exactRows stage index))
    (hreciprocalDecode : reciprocalRaw.decode = some reciprocalDisk)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    ∀ index, ∃ output : ComplexDisk,
      (rawTaylorRetained primitives rowRaw reciprocalRaw 23 index).decode =
        some output ∧
      output.ContainsComplex
        (exactTaylorRetained exactRows reciprocal 23 index) :=
  rawTaylorRetained_contains hsafe hrowDecode hrows hreciprocalDecode
    hreciprocal

end SparkInterval.Zeta.PT21SourceDDTaylorRetainedDenotation

end
