/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskDDWire
import Mathlib.Data.Nat.Bitwise

/-!
# PT21 two-limb source-packet wire

This module transcribes the packed `SourcePacketHeader` and the version-2
five-word DD payload consumed by
`h100_tg_platt_windowed_dd_disk_semantic.cu`.  It checks exact framing,
production geometry, upstream identity, the source's wrapping FNV-1a hashes,
finite decoding, nonnegative radii, and (on the strict entry point) the full
768,000-term marker.

The final `Denotes` relation is intentionally separate.  Parsing a finite DD
disk proves its exact rational meaning and structural validity, but the claim
that those disks enclose the intended Gamma/Taylor values is a genuine source
computation denotation obligation.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourcePacket106Wire

open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD

def headerByteSize : ℕ := 128
def rawDiskByteSize : ℕ := 40
def bucketCount : ℕ := 32768
def taylorTerms : ℕ := 23
def sourceTerms : ℕ := 768000
def gammaCount : ℕ := bucketCount
def sknCount : ℕ := taylorTerms * bucketCount
def gammaByteCount : ℕ := gammaCount * rawDiskByteSize
def sknByteCount : ℕ := sknCount * rawDiskByteSize
def payloadByteCount : ℕ := gammaByteCount + sknByteCount
def packetByteSize : ℕ := headerByteSize + payloadByteCount
def windowCenter : ℕ := 10000000000 + 1008 / 2

def packetMagic : List UInt8 := "PT21SRC2".toUTF8.toList
def upstreamCommit : List UInt8 :=
  "42b21426718e542daa2b006dc05ea2d7f26426e6".toUTF8.toList

/-! ## Primitive packed reads -/

/-- Consume exactly `count` bytes or fail on truncation. -/
def readFixed (count : ℕ) (input : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  let front := input.take count
  if front.length = count then some (front, input.drop count) else none

/-- Source little-endian packed `uint32_t`. -/
def readU32LE : List UInt8 → Option (ℕ × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat +
        256 ^ 3 * b3.toNat, rest)
  | _ => none

abbrev readU64LE :=
  SparkInterval.Certified.ComplexDisk.Wire.readU64LE

structure Header where
  magic : List UInt8
  version : ℕ
  headerBytes : ℕ
  endianTag : ℕ
  intervalEncoding : ℕ
  bucketCount : ℕ
  taylorTerms : ℕ
  sourceTerms : ℕ
  reservedZero : ℕ
  windowCenter : ℕ
  gammaCount : ℕ
  sknCount : ℕ
  payloadBytes : ℕ
  gammaFnv1a64 : ℕ
  sknFnv1a64 : ℕ
  upstreamCommit : List UInt8
  deriving Repr, DecidableEq, BEq

/-- Literal field-order parser for the packed 128-byte C++ header. -/
def readHeader (input : List UInt8) : Option (Header × List UInt8) := do
  let (magic, rest) ← readFixed 8 input
  let (version, rest) ← readU32LE rest
  let (headerBytes, rest) ← readU32LE rest
  let (endianTag, rest) ← readU32LE rest
  let (intervalEncoding, rest) ← readU32LE rest
  let (bucketCount, rest) ← readU32LE rest
  let (taylorTerms, rest) ← readU32LE rest
  let (sourceTerms, rest) ← readU32LE rest
  let (reservedZero, rest) ← readU32LE rest
  let (windowCenter, rest) ← readU64LE rest
  let (gammaCount, rest) ← readU64LE rest
  let (sknCount, rest) ← readU64LE rest
  let (payloadBytes, rest) ← readU64LE rest
  let (gammaFnv1a64, rest) ← readU64LE rest
  let (sknFnv1a64, rest) ← readU64LE rest
  let (upstreamCommit, rest) ← readFixed 40 rest
  pure (⟨magic, version, headerBytes, endianTag, intervalEncoding,
    bucketCount, taylorTerms, sourceTerms, reservedZero, windowCenter,
    gammaCount, sknCount, payloadBytes, gammaFnv1a64, sknFnv1a64,
    upstreamCommit⟩, rest)

/-! ## DD payload parsing -/

def readRawDisks : ℕ → List UInt8 → Option (List RawDisk × List UInt8)
  | 0, input => some ([], input)
  | count + 1, input => do
      let (disk, rest) ←
        SparkInterval.Certified.ComplexDisk.DD.Wire.readRawDisk input
      let (disks, rest) ← readRawDisks count rest
      pure (disk :: disks, rest)

def parseRawDisks (count : ℕ) (input : List UInt8) :
    Option (List RawDisk) :=
  if input.length = count * rawDiskByteSize then
    match readRawDisks count input with
    | some (disks, []) => some disks
    | _ => none
  else none

structure RawPacket where
  header : Header
  gammaBytes : List UInt8
  sknBytes : List UInt8
  gamma : List RawDisk
  skn : List RawDisk
  deriving Repr, DecidableEq, BEq

/-- Exact framing parser.  Semantic schema/hash/finiteness checks remain
separate so their soundness theorem is small. -/
def decode (input : List UInt8) : Option RawPacket := do
  if input.length ≠ packetByteSize then none
  let (header, payload) ← readHeader input
  let (gammaBytes, rest) ← readFixed gammaByteCount payload
  let (sknBytes, rest) ← readFixed sknByteCount rest
  if ¬ rest.isEmpty then none
  let gamma ← parseRawDisks gammaCount gammaBytes
  let skn ← parseRawDisks sknCount sknBytes
  pure ⟨header, gammaBytes, sknBytes, gamma, skn⟩

theorem decode_length {input : List UInt8} {packet : RawPacket}
    (hdecode : decode input = some packet) :
    input.length = packetByteSize := by
  unfold decode at hdecode
  split at hdecode
  · simp_all
  · exact Decidable.not_not.mp (by assumption)

/-! ## Exact source checks -/

def fnvOffsetBasis : ℕ := 1469598103934665603
def fnvPrime : ℕ := 1099511628211
def wordModulus : ℕ := 2 ^ 64

/-- Forward source-order formulation, useful for comparison with the C loop.
The accumulator parameter makes the byte order explicit. -/
def fnv1a64From : ℕ → List UInt8 → ℕ
  | hash, [] => hash
  | hash, byte :: rest =>
      fnv1a64From (((hash ^^^ byte.toNat) * fnvPrime) % wordModulus) rest

/-- Production FNV spelling. -/
def sourceFnv1a64 (bytes : List UInt8) : ℕ :=
  fnv1a64From fnvOffsetBasis bytes

def HeaderSchema (header : Header) : Prop :=
  header.magic = packetMagic ∧
  header.version = 2 ∧
  header.headerBytes = headerByteSize ∧
  header.endianTag = 0x01020304 ∧
  header.intervalEncoding = 2 ∧
  header.bucketCount = bucketCount ∧
  header.taylorTerms = taylorTerms ∧
  0 < header.sourceTerms ∧ header.sourceTerms ≤ sourceTerms ∧
  header.reservedZero = 0 ∧
  header.windowCenter = windowCenter ∧
  header.gammaCount = gammaCount ∧
  header.sknCount = sknCount ∧
  header.payloadBytes = payloadByteCount ∧
  header.upstreamCommit = upstreamCommit

instance (header : Header) : Decidable (HeaderSchema header) := by
  unfold HeaderSchema
  infer_instance

/-- Exact source validity condition for one five-word payload cell. -/
def ValidDisk (raw : RawDisk) : Prop :=
  match raw.decode with
  | none => False
  | some disk => 0 ≤ disk.radius

instance (raw : RawDisk) : Decidable (ValidDisk raw) := by
  unfold ValidDisk
  cases raw.decode <;> infer_instance

def WellFormed (packet : RawPacket) : Prop :=
  HeaderSchema packet.header ∧
  packet.gammaBytes.length = gammaByteCount ∧
  packet.sknBytes.length = sknByteCount ∧
  packet.gamma.length = gammaCount ∧
  packet.skn.length = sknCount ∧
  sourceFnv1a64 packet.gammaBytes = packet.header.gammaFnv1a64 ∧
  sourceFnv1a64 packet.sknBytes = packet.header.sknFnv1a64 ∧
  packet.gamma.Forall ValidDisk ∧
  packet.skn.Forall ValidDisk

instance (packet : RawPacket) : Decidable (WellFormed packet) := by
  unfold WellFormed
  infer_instance

def check (input : List UInt8) : Bool :=
  match decode input with
  | none => false
  | some packet => decide (WellFormed packet)

def Validated (input : List UInt8) : Prop :=
  ∃ packet : RawPacket, decode input = some packet ∧ WellFormed packet

theorem check_sound {input : List UInt8} (hcheck : check input = true) :
    Validated input := by
  unfold check at hcheck
  cases hdecode : decode input with
  | none => simp [hdecode] at hcheck
  | some packet =>
      exact ⟨packet, hdecode, of_decide_eq_true (by
        simpa [hdecode] using hcheck)⟩

/-- Strict production check: partial source packets are rejected even though
the C loader can admit them for explicitly diagnostic runs. -/
def checkComplete (input : List UInt8) : Bool :=
  match decode input with
  | none => false
  | some packet =>
      decide (WellFormed packet ∧ packet.header.sourceTerms = sourceTerms)

def CompleteValidated (input : List UInt8) : Prop :=
  ∃ packet : RawPacket,
    decode input = some packet ∧ WellFormed packet ∧
      packet.header.sourceTerms = sourceTerms

theorem checkComplete_sound {input : List UInt8}
    (hcheck : checkComplete input = true) : CompleteValidated input := by
  unfold checkComplete at hcheck
  cases hdecode : decode input with
  | none => simp [hdecode] at hcheck
  | some packet =>
      have htyped : WellFormed packet ∧
          packet.header.sourceTerms = sourceTerms :=
        of_decide_eq_true (by simpa [hdecode] using hcheck)
      exact ⟨packet, hdecode, htyped.1, htyped.2⟩

theorem checkComplete_length {input : List UInt8}
    (hcheck : checkComplete input = true) :
    input.length = packetByteSize := by
  rcases checkComplete_sound hcheck with ⟨packet, hdecode, _, _⟩
  exact decode_length hdecode

theorem completeValidated_geometry {input : List UInt8}
    (hvalidated : CompleteValidated input) :
    ∃ packet : RawPacket,
      decode input = some packet ∧
      packet.gamma.length = gammaCount ∧
      packet.skn.length = sknCount ∧
      packet.header.windowCenter = windowCenter ∧
      packet.header.sourceTerms = sourceTerms := by
  rcases hvalidated with ⟨packet, hdecode, hwell, hcomplete⟩
  rcases hwell with
    ⟨hschema, _, _, hgamma, hskn, _, _, _, _⟩
  exact ⟨packet, hdecode, hgamma, hskn, hschema.2.2.2.2.2.2.2.2.2.2.1,
    hcomplete⟩

/-! ## Honest mathematical denotation of parsed source cells -/

structure SourceValues where
  gamma : Fin gammaCount → ℂ
  skn : Fin sknCount → ℂ

def gammaAt (packet : RawPacket)
    (hlength : packet.gamma.length = gammaCount) (index : Fin gammaCount) :
    RawDisk :=
  packet.gamma.get ⟨index.val, by omega⟩

def sknAt (packet : RawPacket)
    (hlength : packet.skn.length = sknCount) (index : Fin sknCount) :
    RawDisk :=
  packet.skn.get ⟨index.val, by omega⟩

/-- The irreducible source-computation statement: each parsed disk encloses
the intended Gamma/Taylor value.  This is what a formally refined producer or
an attested external computation must establish; it is not inferred from
mere byte validity. -/
structure Denotes (packet : RawPacket) (values : SourceValues) : Prop where
  gammaLength : packet.gamma.length = gammaCount
  sknLength : packet.skn.length = sknCount
  gammaContains : ∀ index : Fin gammaCount,
    ∃ disk : ComplexDisk,
      (gammaAt packet gammaLength index).decode = some disk ∧
      disk.ContainsComplex (values.gamma index)
  sknContains : ∀ index : Fin sknCount,
    ∃ disk : ComplexDisk,
      (sknAt packet sknLength index).decode = some disk ∧
      disk.ContainsComplex (values.skn index)

end SparkInterval.Zeta.PT21SourcePacket106Wire

end
