/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDNormDenotation
import SparkInterval.Zeta.PT21SourceDDUnaryDenotation
import SparkInterval.Zeta.PT21SourceRadix2Denotation

/-!
# PT21 raw positive-root table layout

The host initializes `2^(maximumLog-1)` positive roots.  CUDA stage
`stageExponent` reads index

`offset * 2^(maximumLog-(stageExponent+1))`

and conjugates that raw disk for a negative transform.  This module proves
that exact table stride yields the radix theorem's `positiveTwiddle` and
`negativeTwiddle`, while preserving the actual reusable centre-norm word.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDRootTableDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDNormDenotation
open SparkInterval.Zeta.PT21SourceDDUnaryDenotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation
open SparkInterval.Zeta.PT21SourceRadix2Denotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

theorem unitRoot_scale (order factor exponent : ℕ) (hfactor : 0 < factor) :
    unitRoot (order * factor) (exponent * factor) =
      unitRoot order exponent := by
  have hfactorR : (factor : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hfactor)
  have hratio :
      (2 * Real.pi * ((exponent * factor : ℕ) : ℝ)) /
          ((order * factor : ℕ) : ℝ) =
        (2 * Real.pi * (exponent : ℝ)) / (order : ℝ) := by
    push_cast
    rw [← mul_assoc (2 * Real.pi) (exponent : ℝ) (factor : ℝ)]
    exact mul_div_mul_right _ _ hfactorR
  unfold unitRoot
  rw [hratio]

def rootStride (maximumLog stageExponent : ℕ) : ℕ :=
  2 ^ (maximumLog - (stageExponent + 1))

theorem width_mul_rootStride {maximumLog stageExponent : ℕ}
    (hstage : stageExponent < maximumLog) :
    width stageExponent * rootStride maximumLog stageExponent =
      2 ^ maximumLog := by
  rw [width, halfLength, rootStride]
  have hdecomp :
      stageExponent + 1 + (maximumLog - (stageExponent + 1)) =
        maximumLog := by omega
  rw [show 2 * 2 ^ stageExponent = 2 ^ (stageExponent + 1) by
      simp [pow_succ, Nat.mul_comm]]
  rw [← pow_add, hdecomp]

def stageRootIndex {maximumLog stageExponent : ℕ}
    (hstage : stageExponent < maximumLog)
    (offset : Fin (halfLength stageExponent)) :
    Fin (2 ^ (maximumLog - 1)) :=
  ⟨offset.val * rootStride maximumLog stageExponent, by
    have hstride : 0 < rootStride maximumLog stageExponent :=
      Nat.pow_pos (by omega)
    have hoffset : offset.val < 2 ^ stageExponent := by
      simpa only [halfLength] using offset.isLt
    have hmul := Nat.mul_lt_mul_of_pos_right hoffset hstride
    rw [rootStride] at hmul
    have hdecomp :
        stageExponent + (maximumLog - (stageExponent + 1)) =
          maximumLog - 1 := by omega
    rw [← pow_add, hdecomp] at hmul
    exact hmul⟩

theorem stageRoot_unitRoot {maximumLog stageExponent : ℕ}
    (hstage : stageExponent < maximumLog)
    (offset : Fin (halfLength stageExponent)) :
    unitRoot (2 ^ maximumLog) (stageRootIndex hstage offset).val =
      positiveTwiddle stageExponent offset.val := by
  unfold positiveTwiddle stageRootIndex
  simp only
  rw [← width_mul_rootStride hstage]
  exact unitRoot_scale _ _ _ (Nat.pow_pos (by omega))

/-- Exact decoded and norm-qualified host root table.  The MPFR enclosure
computation must establish `contains`; all layout and negative-root facts are
then ordinary Lean theorems. -/
structure PositiveRootTable (maximumLog : ℕ) : Type where
  raw : Fin (2 ^ (maximumLog - 1)) → RawDisk
  disks : Fin (2 ^ (maximumLog - 1)) → ComplexDisk
  centerNormBits : Fin (2 ^ (maximumLog - 1)) → ℕ
  decoded : ∀ index, (raw index).decode = some (disks index)
  contains : ∀ index,
    (disks index).ContainsComplex (unitRoot (2 ^ maximumLog) index.val)
  normChecked : ∀ index,
    RootNormBinding (raw index) (centerNormBits index)

namespace PositiveRootTable

/-- Build a qualified root table from raw decoding, MPFR enclosure
containment, and the executable exact norm checks. -/
def ofCheckedNormProgram {maximumLog : ℕ}
    (raw : Fin (2 ^ (maximumLog - 1)) → RawDisk)
    (disks : Fin (2 ^ (maximumLog - 1)) → ComplexDisk)
    (normProgram : RawRootNormProgram)
    (decoded : ∀ index, (raw index).decode = some (disks index))
    (contains : ∀ index,
      (disks index).ContainsComplex (unitRoot (2 ^ maximumLog) index.val))
    (hsafe : ∀ index, normProgram.Safe (raw index)) :
    PositiveRootTable maximumLog where
  raw := raw
  disks := disks
  centerNormBits := fun index => normProgram.centerNormBoundBits (raw index)
  decoded := decoded
  contains := contains
  normChecked := fun index => normProgram.binding (raw index) (hsafe index)

def liveOffset (stageExponent offset : ℕ) :
    Fin (halfLength stageExponent) :=
  ⟨offset % halfLength stageExponent,
    Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

def tableIndex {maximumLog : ℕ} (_table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : Fin (2 ^ (maximumLog - 1)) :=
  if hstage : stageExponent < maximumLog then
    stageRootIndex hstage (liveOffset stageExponent offset)
  else ⟨0, Nat.pow_pos (by omega)⟩

def stageRaw {maximumLog : ℕ} (table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : RawDisk :=
  table.raw (table.tableIndex stageExponent offset)

def stageDisk {maximumLog : ℕ} (table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : ComplexDisk :=
  table.disks (table.tableIndex stageExponent offset)

def stageCenterNormBits {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : ℕ :=
  table.centerNormBits (table.tableIndex stageExponent offset)

theorem stageDecoded {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (stageExponent offset : ℕ) :
    (table.stageRaw stageExponent offset).decode =
      some (table.stageDisk stageExponent offset) :=
  table.decoded _

def stageNormChecked {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (stageExponent offset : ℕ) :
    RootNormBinding (table.stageRaw stageExponent offset)
      (table.stageCenterNormBits stageExponent offset) :=
  table.normChecked _

/-! ### Direct table view used by `dd_hermidft_preprocess` -/

/-- Totalized direct root-table index.  Live Hermitian callers are within
the table bound; modulo makes the source-facing function total without an
impossible out-of-range premise. -/
def directIndex {maximumLog : ℕ} (_table : PositiveRootTable maximumLog)
    (index : ℕ) : Fin (2 ^ (maximumLog - 1)) :=
  ⟨index % 2 ^ (maximumLog - 1),
    Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

def directRaw {maximumLog : ℕ} (table : PositiveRootTable maximumLog)
    (index : ℕ) : RawDisk :=
  table.raw (table.directIndex index)

def directDisk {maximumLog : ℕ} (table : PositiveRootTable maximumLog)
    (index : ℕ) : ComplexDisk :=
  table.disks (table.directIndex index)

def directCenterNormBits {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (index : ℕ) : ℕ :=
  table.centerNormBits (table.directIndex index)

def directValue {maximumLog : ℕ} (_table : PositiveRootTable maximumLog)
    (index : ℕ) : ℂ :=
  unitRoot (2 ^ maximumLog) (index % 2 ^ (maximumLog - 1))

theorem directDecoded {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (index : ℕ) :
    (table.directRaw index).decode = some (table.directDisk index) :=
  table.decoded _

theorem directContains {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (index : ℕ) :
    (table.directDisk index).ContainsComplex (table.directValue index) := by
  exact table.contains _

def directNormChecked {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (index : ℕ) :
    RootNormBinding (table.directRaw index) (table.directCenterNormBits index) :=
  table.normChecked _

theorem directValue_eq_unitRoot_of_lt {maximumLog index : ℕ}
    (table : PositiveRootTable maximumLog)
    (hindex : index < 2 ^ (maximumLog - 1)) :
    table.directValue index = unitRoot (2 ^ maximumLog) index := by
  simp [directValue, Nat.mod_eq_of_lt hindex]

theorem positiveTwiddlesContain {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) :
    TwiddlesContain (logLength := maximumLog) table.stageDisk
      positiveTwiddle := by
  intro stageExponent hstage offset hoffset
  let offsetFin : Fin (halfLength stageExponent) := ⟨offset, hoffset⟩
  have hindex : table.tableIndex stageExponent offset =
      stageRootIndex hstage offsetFin := by
    simp [tableIndex, hstage, liveOffset, offsetFin,
      Nat.mod_eq_of_lt hoffset]
  rw [stageDisk, hindex]
  rw [← stageRoot_unitRoot hstage offsetFin]
  exact table.contains _

/-- A table initialized for the source's maximum transform length also
serves every shorter radix-2 transform.  CUDA keeps `maximum_log` fixed in
the root stride while `transform_log` controls only the number of stages. -/
theorem positiveTwiddlesContainUpTo {logLength maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (hle : logLength ≤ maximumLog) :
    TwiddlesContain (logLength := logLength) table.stageDisk
      positiveTwiddle := by
  intro stageExponent hstage offset hoffset
  have hstageMaximum : stageExponent < maximumLog := hstage.trans_le hle
  let offsetFin : Fin (halfLength stageExponent) := ⟨offset, hoffset⟩
  have hindex : table.tableIndex stageExponent offset =
      stageRootIndex hstageMaximum offsetFin := by
    simp [tableIndex, hstageMaximum, liveOffset, offsetFin,
      Nat.mod_eq_of_lt hoffset]
  rw [stageDisk, hindex]
  rw [← stageRoot_unitRoot hstageMaximum offsetFin]
  exact table.contains _

/-! ### Negative source branch -/

def negativeStageRaw {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : RawDisk :=
  conjugateRawDisk (table.stageRaw stageExponent offset)

def negativeStageDisk {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog)
    (stageExponent offset : ℕ) : ComplexDisk :=
  conjugateDisk (table.stageDisk stageExponent offset)

theorem negativeStageDecoded {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (stageExponent offset : ℕ) :
    (table.negativeStageRaw stageExponent offset).decode =
      some (table.negativeStageDisk stageExponent offset) := by
  exact conjugateRawDisk_decode (table.stageDecoded stageExponent offset)

theorem negativeTwiddlesContain {maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) :
    TwiddlesContain (logLength := maximumLog) table.negativeStageDisk
      negativeTwiddle := by
  intro stageExponent hstage offset hoffset
  have hpositive := table.positiveTwiddlesContain
    stageExponent hstage offset hoffset
  exact conjugateDisk_contains hpositive

/-- Negative-root view for any transform no longer than the initialized root
table.  Raw conjugation is already proved to decode exactly. -/
theorem negativeTwiddlesContainUpTo {logLength maximumLog : ℕ}
    (table : PositiveRootTable maximumLog) (hle : logLength ≤ maximumLog) :
    TwiddlesContain (logLength := logLength) table.negativeStageDisk
      negativeTwiddle := by
  intro stageExponent hstage offset hoffset
  have hpositive := table.positiveTwiddlesContainUpTo hle
    stageExponent hstage offset hoffset
  exact conjugateDisk_contains hpositive

end PositiveRootTable

end SparkInterval.Zeta.PT21SourceDDRootTableDenotation

end
