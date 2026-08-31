/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

/-!
# Canonical byte wire for the Platt-head upper-Turing packet

The upper packet is a future-run payload, not a theorem stored in a static
source package.  This module gives it a bounded, fail-closed wire format:

* all rational scalars and flank coordinates are canonical finite binary64
  words decoded to exact rationals;
* counts and the nonnegative right staircase weight are little-endian u64;
* the left weight is fixed to zero by the format;
* at most 128 right-flank brackets are accepted; and
* exact framing rejects truncation and trailing bytes.

Parsing proves no zeta or Turing fact.  The ordinary packet checker and the
static analytic denotation consume the parsed value downstream.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadUpperPacketWire

open SparkInterval.Certificate
open SparkInterval.Certified.ComplexDisk.Wire
open SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation
open SparkInterval.Zeta

def magic : List UInt8 :=
  [0x5a, 0x48, 0x55, 0x50, 0x4b, 0x54, 0x30, 0x31] -- `ZHUPKT01`

def version : Nat := 1
def headerBytes : Nat := 148
def coordinateBytes : Nat := 16
def maxFlankSlots : Nat := 128
def maxPacketBytes : Nat := headerBytes + maxFlankSlots * coordinateBytes

private def readFixed (count : Nat) (input : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  let front := input.take count
  if front.length = count then some (front, input.drop count) else none

private def readU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat +
        256 ^ 3 * b3.toNat, rest)
  | _ => none

private abbrev readU64LE :=
  SparkInterval.Certified.ComplexDisk.Wire.readU64LE

/-- Read one canonical finite binary64 word and decode it to an exact
rational.  Infinity, NaN, and negative zero all fail closed. -/
private def readFinite (input : List UInt8) : Option (ℚ × List UInt8) := do
  let (word, rest) ← readCanonicalBinary64LE input
  let value ← Binary64.decodeFinite word
  pure (value, rest)

private def readInterval (input : List UInt8) :
    Option (RatInterval × List UInt8) := do
  let (lower, rest) ← readFinite input
  let (upper, rest) ← readFinite rest
  pure (⟨lower, upper⟩, rest)

/-- Coordinate rows with their exact parser-produced length proof. -/
private def readCoordinates :
    (count : Nat) → List UInt8 →
      Option ({ rows : List (ℚ × ℚ) // rows.length = count } × List UInt8)
  | 0, input => some (⟨[], rfl⟩, input)
  | count + 1, input => do
      let (lower, rest) ← readFinite input
      let (upper, rest) ← readFinite rest
      let (tail, rest) ← readCoordinates count rest
      pure (⟨(lower, upper) :: tail.val, by simp [tail.property]⟩, rest)

private def coordinatesOfRows {slots : Nat}
    (rows : { rows : List (ℚ × ℚ) // rows.length = slots }) :
    FlankCoordinates slots where
  lower index :=
    (rows.val.get ⟨index.val, by simpa [rows.property] using index.isLt⟩).1
  upper index :=
    (rows.val.get ⟨index.val, by simpa [rows.property] using index.isLt⟩).2

/-- Literal decoder for the fixed header followed by `slots` coordinate
records.  The decoded value is precisely the typed `UpperPacket` consumed by
the finite packet checker. -/
def decode (input : List UInt8) : Option UpperPacket := do
  let (packetMagic, rest) ← readFixed 8 input
  if packetMagic = magic then pure () else none
  let (packetVersion, rest) ← readU32LE rest
  if packetVersion = version then pure () else none
  let (encodedHeaderBytes, rest) ← readU32LE rest
  if encodedHeaderBytes = headerBytes then pure () else none
  let (encodedCoordinateBytes, rest) ← readU32LE rest
  if encodedCoordinateBytes = coordinateBytes then pure () else none
  let (slots, rest) ← readU32LE rest
  if slots ≤ maxFlankSlots then pure () else none
  let (reserved, rest) ← readU32LE rest
  if reserved = 0 then pure () else none
  let (a, rest) ← readFinite rest
  let (b, rest) ← readFinite rest
  let (delta, rest) ← readFinite rest
  let (sBound, rest) ← readInterval rest
  let (logPi, rest) ← readInterval rest
  let (imGammaIntegral, rest) ← readInterval rest
  let (pi, rest) ← readInterval rest
  let (rightWeight, rest) ← readU64LE rest
  let (quotient, rest) ← readInterval rest
  let (count, rest) ← readU64LE rest
  let (rows, rest) ← readCoordinates slots rest
  if rest.isEmpty then pure () else none
  let turingInput : TuringWindowInput := {
    a
    b
    delta
    sBound
    logPi
    imGammaIntegral
    pi
    leftWeight := 0
    rightWeight := (rightWeight : Int)
  }
  pure {
    upper := { input := turingInput, quotient, count }
    slots := slots
    coordinates := coordinatesOfRows rows
  }

/-- Public complete-byte decoder. -/
def parse (raw : ByteArray) : Option UpperPacket :=
  if maxPacketBytes < raw.size then none else decode raw.toList

/-- A successful parse is bounded independently of the packet contents.  The
guard is checked before any coordinate recursion, so a signed adversarial
payload cannot force an unbounded parser traversal. -/
theorem parse_size_bound {raw : ByteArray} {packet : UpperPacket}
    (parsed : parse raw = some packet) :
    raw.size ≤ maxPacketBytes := by
  unfold parse at parsed
  split at parsed
  · contradiction
  · rename_i bounded
    exact Nat.le_of_not_gt bounded

end SparkInterval.TernaryGoldbach.ZetaHeadUpperPacketWire

end
