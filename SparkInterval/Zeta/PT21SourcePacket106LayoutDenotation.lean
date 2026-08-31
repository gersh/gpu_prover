/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
import SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation

/-!
# Source-packet layout into the production DD window

The source packet stores 32,768 Gamma cells followed by 23 row-major Skn
lines.  This module proves the exact flat-index mapping into the 15-stage FFT
states used by the complete window theorem.  Parsing and FNV checks remain
computable; analytic cell containment is the separate honest `Denotes`
relation.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourcePacket106LayoutDenotation

open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation
open SparkInterval.Zeta.PT21SourceDDRadix2Denotation
open SparkInterval.Zeta.PT21SourceDDWindowPipelineDenotation
open SparkInterval.Zeta.PT21SourcePacket106Wire

def sourceLogLength : ℕ := 15

theorem gammaCount_eq_pow : gammaCount = 2 ^ sourceLogLength := by
  norm_num [gammaCount, bucketCount, sourceLogLength]

theorem sknCount_eq_rows :
    sknCount = sourceStages * 2 ^ sourceLogLength := by
  norm_num [sknCount, taylorTerms, bucketCount, sourceStages,
    sourceLogLength]

def gammaIndex (index : Fin (2 ^ sourceLogLength)) : Fin gammaCount :=
  Fin.cast gammaCount_eq_pow.symm index

def sknFlatIndex (stage : Fin sourceStages)
    (index : Fin (2 ^ sourceLogLength)) : Fin sknCount :=
  ⟨stage.val * 2 ^ sourceLogLength + index.val, by
    rw [sknCount_eq_rows]
    have hstage := stage.isLt
    have hindex := index.isLt
    norm_num [sourceStages, sourceLogLength] at hstage hindex ⊢
    omega
  ⟩

theorem sknFlatIndex_val (stage : Fin sourceStages)
    (index : Fin (2 ^ sourceLogLength)) :
    (sknFlatIndex stage index).val =
      stage.val * 2 ^ sourceLogLength + index.val :=
  rfl

/-- Parsed Gamma payload in the exact production FFT domain. -/
def packetGammaWindowTable {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) :
    RawArrayDenotation (fun index : Fin (2 ^ sourceLogLength) =>
      values.gamma (gammaIndex index)) :=
  let table := packetGammaTable denotation
  {
    raw := fun index => table.raw (gammaIndex index)
    disks := fun index => table.disks (gammaIndex index)
    decoded := fun index => table.decoded (gammaIndex index)
    contains := fun index => table.contains (gammaIndex index)
  }

/-- Row-major raw Skn line used by the source's positive transform. -/
def packetSknRawState {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) (stage : Fin sourceStages) :
    RawState sourceLogLength :=
  let table := packetSknTable denotation
  ⟨fun index => table.raw (sknFlatIndex stage index)⟩

/-- Exact complex Skn line denoted by the packet. -/
noncomputable def packetSknExactState {packet : RawPacket}
    {values : SourceValues} (_denotation : Denotes packet values)
    (stage : Fin sourceStages) : ExactState sourceLogLength :=
  ⟨fun index => values.skn (sknFlatIndex stage index)⟩

/-- The parser's row-major layout commutes with decoded containment. -/
theorem packetSknState_realizes {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) (stage : Fin sourceStages) :
    StateRealization (packetSknRawState denotation stage)
      (packetSknExactState denotation stage) := by
  let table := packetSknTable denotation
  let disks : DiskState sourceLogLength :=
    ⟨fun index => table.disks (sknFlatIndex stage index)⟩
  exact ⟨disks,
    fun index => table.decoded (sknFlatIndex stage index),
    fun index => table.contains (sknFlatIndex stage index)⟩

/-- Reusable packet-facing inputs for the two fields of `WindowData` supplied
by the source artifact.  Host MPFR tables, errors, and safety remain separate
so structural parsing cannot manufacture their mathematical meaning. -/
structure PacketWindowTables (packet : RawPacket)
    (values : SourceValues) : Type where
  gamma : RawArrayDenotation (fun index : Fin (2 ^ sourceLogLength) =>
    values.gamma (gammaIndex index))
  sknRaw : Fin sourceStages → RawState sourceLogLength
  sknExact : Fin sourceStages → ExactState sourceLogLength
  sknRealizes : ∀ stage, StateRealization (sknRaw stage) (sknExact stage)

def packetWindowTables {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) : PacketWindowTables packet values :=
  {
    gamma := packetGammaWindowTable denotation
    sknRaw := packetSknRawState denotation
    sknExact := packetSknExactState denotation
    sknRealizes := packetSknState_realizes denotation
  }

end SparkInterval.Zeta.PT21SourcePacket106LayoutDenotation

end
