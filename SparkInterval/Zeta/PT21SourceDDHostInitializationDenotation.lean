/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourcePacket106Wire
import SparkInterval.Zeta.PT21SourceDDRootTableDenotation

/-!
# PT21 host-initialized DD table denotations

This module names the exact mathematical values of the MPFR-generated source
tables (`two_pi_t`, stage reciprocals, roots, and omega) and converts a parsed
source-packet denotation into ordinary fixed-size raw-array containment.  It
does not run MPFR: proving the table-containment records is the finite host
computation obligation suitable for CompCert/Phala.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation

open SparkInterval.Certified
open SparkInterval.Dirichlet.FactoredSmallQDFT
open SparkInterval.Zeta.PT21SourcePacket106Wire

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk

/-- Pointwise decoded containment for a fixed-size raw DD array. -/
structure RawArrayDenotation {count : ℕ}
    (exact : Fin count → ℂ) : Type where
  raw : Fin count → RawDisk
  disks : Fin count → ComplexDisk
  decoded : ∀ index, (raw index).decode = some (disks index)
  contains : ∀ index, (disks index).ContainsComplex (exact index)

/-- One decoded raw constant. -/
structure RawValueDenotation (exact : ℂ) : Type where
  raw : RawDisk
  disk : ComplexDisk
  decoded : raw.decode = some disk
  contains : disk.ContainsComplex exact

/-! ## Parsed Gamma/Taylor payloads -/

def packetGammaTable {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) :
    RawArrayDenotation values.gamma where
  raw := fun index => gammaAt packet denotation.gammaLength index
  disks := fun index => Classical.choose (denotation.gammaContains index)
  decoded := fun index =>
    (Classical.choose_spec (denotation.gammaContains index)).1
  contains := fun index =>
    (Classical.choose_spec (denotation.gammaContains index)).2

def packetSknTable {packet : RawPacket} {values : SourceValues}
    (denotation : Denotes packet values) :
    RawArrayDenotation values.skn where
  raw := fun index => sknAt packet denotation.sknLength index
  disks := fun index => Classical.choose (denotation.sknContains index)
  decoded := fun index =>
    (Classical.choose_spec (denotation.sknContains index)).1
  contains := fun index =>
    (Classical.choose_spec (denotation.sknContains index)).2

/-! ## Exact host formulas -/

/-- Source `1/(stage+1)` real disk. -/
def stageReciprocalValue (stage : ℕ) : ℂ :=
  (((1 : ℝ) / (stage + 1 : ℕ)) : ℂ)

/-- Source centred coordinate before multiplication by pi. -/
def twoPiTCoefficient (length : ℕ) (index : Fin length) : ℝ :=
  -(((index.val : ℤ) - (length / 2 : ℕ) : ℤ) : ℝ) * 21 / 64

/-- Exact real value enclosed by `initialize_dd_two_pi_t`. -/
def twoPiTValue (length : ℕ) (index : Fin length) : ℂ :=
  ((twoPiTCoefficient length index * Real.pi : ℝ) : ℂ)

/-- Exact root enclosed by `initialize_dd_omega`. -/
def omegaValue (fullSampleLength : ℕ) : ℂ :=
  unitRoot fullSampleLength 1

/-- Exact reciprocal transform length used by normalization. -/
def reciprocalLengthValue (length : ℕ) : ℂ :=
  (((1 : ℝ) / (length : ℝ)) : ℂ)

abbrev StageReciprocalTable (stages : ℕ) :=
  RawArrayDenotation (fun index : Fin stages =>
    stageReciprocalValue index.val)

abbrev TwoPiTTable (length : ℕ) :=
  RawArrayDenotation (twoPiTValue length)

abbrev OmegaDenotation (fullSampleLength : ℕ) :=
  RawValueDenotation (omegaValue fullSampleLength)

abbrev ReciprocalLengthDenotation (length : ℕ) :=
  RawValueDenotation (reciprocalLengthValue length)

/-- The MPFR positive-root obligation plus the already-proved exact CUDA
stride/conjugation layout. -/
abbrev PositiveRootTableDenotation (maximumLog : ℕ) :=
  SparkInterval.Zeta.PT21SourceDDRootTableDenotation.PositiveRootTable
    maximumLog

end SparkInterval.Zeta.PT21SourceDDHostInitializationDenotation

end
