/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadOperationalProducerDenotation

/-!
# Canonical serializer for the Platt-head evaluator transcript

This module is the inverse, source-facing half of
`ZetaHeadOperationalProducerDenotation.parse`.  It gives the native producer
one literal binary layout for its four binary64 words per row and proves that
the fail-closed parser recovers exactly the decoded rows.

The theorem is symbolic in the row list.  It does not evaluate the 22,491-row
campaign, a zeta value, or a receipt.  A compiled evaluator only has to refine
`encodeArtifact` and establish the finite `RawEndpointValues.check` result for
each generated row; framing, byte order, exact length, canonical signed zero,
finite decoding, and rejection of reversed intervals are then already covered
by Lean.
-/

set_option autoImplicit false

namespace SparkInterval.TernaryGoldbach.ZetaHeadTranscriptSerializerDenotation

open SparkInterval.Certificate
open SparkInterval.Certified.ComplexDisk.Wire
open SparkInterval.TernaryGoldbach
open ZetaHeadOperationalProducerDenotation

/-- Four literal little-endian binary64 words emitted for one endpoint pair. -/
structure RawEndpointValues where
  lowerLo : Bytes8
  lowerHi : Bytes8
  upperLo : Bytes8
  upperHi : Bytes8
  deriving Repr, DecidableEq, BEq

namespace RawEndpointValues

/-- Exact rational decoding used by the consumer after byte parsing. -/
def decode (raw : RawEndpointValues) : Option EndpointValues := do
  let lowerValue <-
    (RawInterval.mk raw.lowerLo.toNat raw.lowerHi.toNat).decodeFinite
  let upperValue <-
    (RawInterval.mk raw.upperLo.toNat raw.upperHi.toNat).decodeFinite
  pure { lowerValue := lowerValue, upperValue := upperValue }

/-- Canonicality condition imposed by the byte parser in addition to finite
binary64 decoding. -/
def Canonical (raw : RawEndpointValues) : Prop :=
  raw.lowerLo.toNat ≠ negativeZeroWord /\
    raw.lowerHi.toNat ≠ negativeZeroWord /\
    raw.upperLo.toNat ≠ negativeZeroWord /\
    raw.upperHi.toNat ≠ negativeZeroWord

instance (raw : RawEndpointValues) : Decidable raw.Canonical := by
  unfold Canonical
  infer_instance

/-- Executable per-row validation.  The decoded result is finite and ordered,
and every zero has its unique positive-zero spelling. -/
def check (raw : RawEndpointValues) : Bool :=
  decide raw.Canonical && raw.decode.isSome

theorem check_sound {raw : RawEndpointValues} (hcheck : raw.check = true) :
    raw.Canonical /\ exists value, raw.decode = some value := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at hcheck
  exact hcheck

/-- Literal 32-byte spelling of one row. -/
def encode (raw : RawEndpointValues) : List UInt8 :=
  raw.lowerLo.toList ++ raw.lowerHi.toList ++
    raw.upperLo.toList ++ raw.upperHi.toList

@[simp] theorem encode_length (raw : RawEndpointValues) :
    raw.encode.length = endpointValuesBytes := by
  cases raw
  rfl

end RawEndpointValues

@[simp] theorem readBytes8_toList_append (bytes : Bytes8)
    (suffix : List UInt8) :
    readBytes8 (bytes.toList ++ suffix) = some (bytes, suffix) := by
  cases bytes
  rfl

@[simp] theorem readU64LE_toList_append (bytes : Bytes8)
    (suffix : List UInt8) :
    SparkInterval.Certified.ComplexDisk.Wire.readU64LE
        (bytes.toList ++ suffix) = some (bytes.toNat, suffix) := by
  simp [SparkInterval.Certified.ComplexDisk.Wire.readU64LE]

theorem readCanonicalBinary64LE_toList_append
    (bytes : Bytes8) (suffix : List UInt8)
    (hcanonical : bytes.toNat ≠ negativeZeroWord) :
    ZetaHeadOperationalProducerDenotation.readCanonicalBinary64LE
        (bytes.toList ++ suffix) =
      some (bytes.toNat, suffix) := by
  change SparkInterval.Certified.ComplexDisk.Wire.readCanonicalBinary64LE
      (bytes.toList ++ suffix) = some (bytes.toNat, suffix)
  simp [SparkInterval.Certified.ComplexDisk.Wire.readCanonicalBinary64LE,
    hcanonical]

/-- One canonical encoded row is parsed to precisely its rational decode,
while leaving an arbitrary following byte stream untouched. -/
theorem readEndpointValues_encode_append
    {raw : RawEndpointValues} {value : EndpointValues}
    (hcanonical : raw.Canonical)
    (hdecode : raw.decode = some value)
    (suffix : List UInt8) :
    readEndpointValues (raw.encode ++ suffix) = some (value, suffix) := by
  rcases raw with ⟨lowerLo, lowerHi, upperLo, upperHi⟩
  rcases hcanonical with ⟨hlowerLo, hlowerHi, hupperLo, hupperHi⟩
  change lowerLo.toNat ≠ negativeZeroWord at hlowerLo
  change lowerHi.toNat ≠ negativeZeroWord at hlowerHi
  change upperLo.toNat ≠ negativeZeroWord at hupperLo
  change upperHi.toNat ≠ negativeZeroWord at hupperHi
  cases hlower :
      (RawInterval.mk lowerLo.toNat lowerHi.toNat).decodeFinite with
  | none =>
      simp [RawEndpointValues.decode, hlower] at hdecode
  | some lowerValue =>
      cases hupper :
          (RawInterval.mk upperLo.toNat upperHi.toNat).decodeFinite with
      | none =>
          simp [RawEndpointValues.decode, hlower, hupper] at hdecode
      | some upperValue =>
          have hvalue :
              ({ lowerValue := lowerValue, upperValue := upperValue } :
                EndpointValues) = value := by
            simpa [RawEndpointValues.decode, hlower, hupper] using hdecode
          subst value
          simp [readEndpointValues, RawEndpointValues.encode,
            ZetaHeadOperationalProducerDenotation.readCanonicalBinary64LE,
            SparkInterval.Certified.ComplexDisk.Wire.readCanonicalBinary64LE,
            SparkInterval.Certified.ComplexDisk.Wire.readU64LE,
            SparkInterval.Certified.ComplexDisk.Wire.readBytes8,
            Bytes8.toList, hlowerLo, hlowerHi,
            hupperLo, hupperHi, hlower, hupper]

/-- Recursive source serializer for the fixed-width endpoint rows. -/
def encodeRows : List RawEndpointValues -> List UInt8
  | [] => []
  | row :: rows => row.encode ++ encodeRows rows

/-- Recursive exact rational decoder used only to state the serializer
theorem.  It has the same row order as `encodeRows`. -/
def decodeRows : List RawEndpointValues -> Option (List EndpointValues)
  | [] => some []
  | row :: rows => do
      let value <- row.decode
      let values <- decodeRows rows
      pure (value :: values)

/-- Every row in a generated source list has the canonical signed-zero wire
spelling. -/
def RowsCanonical (rows : List RawEndpointValues) : Prop :=
  ∀ row, row ∈ rows → row.Canonical

@[simp] theorem encodeRows_length (rows : List RawEndpointValues) :
    (encodeRows rows).length = rows.length * endpointValuesBytes := by
  induction rows with
  | nil => rfl
  | cons row rows induction =>
      simp [encodeRows, induction, Nat.succ_mul, Nat.add_comm]

/-- Row-list round trip, proved by induction and therefore independent of
the size or contents of the production table. -/
theorem readEndpointRows_encodeRows_append
    {rows : List RawEndpointValues} {values : List EndpointValues}
    (hcanonical : RowsCanonical rows)
    (hdecode : decodeRows rows = some values)
    (suffix : List UInt8) :
    readEndpointRows rows.length (encodeRows rows ++ suffix) =
      some (values, suffix) := by
  induction rows generalizing values with
  | nil =>
      simp [decodeRows] at hdecode
      subst values
      rfl
  | cons row rows induction =>
      have hrowCanonical : row.Canonical := hcanonical row (by simp)
      have hrowsCanonical : RowsCanonical rows := by
        intro candidate hmember
        exact hcanonical candidate (by simp [hmember])
      cases hrow : row.decode with
      | none => simp [decodeRows, hrow] at hdecode
      | some value =>
          cases hrows : decodeRows rows with
          | none => simp [decodeRows, hrow, hrows] at hdecode
          | some valuesTail =>
              have hvalues : value :: valuesTail = values := by
                simpa [decodeRows, hrow, hrows] using hdecode
              subst values
              simp only [List.length_cons, encodeRows, List.append_assoc,
                readEndpointRows]
              rw [readEndpointValues_encode_append hrowCanonical hrow]
              simp [induction hrowsCanonical hrows]

/-! ## Fixed campaign header and complete artifact -/

/-- Literal little-endian header for version 1, 22,491 rows, height 20,000,
and the multiplicity upper count 22,491. -/
def headerBytes : List UInt8 :=
  transcriptMagic ++
    [0x01, 0x00, 0x00, 0x00] ++
    [0xdb, 0x57, 0x00, 0x00] ++
    [0x20, 0x4e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
    [0xdb, 0x57, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

def canonicalHeader : Header where
  magic := transcriptMagic
  version := transcriptVersion
  declaredRows := ZetaHeadSourceSemantics.sourceCount
  declaredHeight := 20_000
  multiplicityCount := ZetaHeadSourceSemantics.sourceCount

@[simp] theorem headerBytes_length : headerBytes.length = transcriptHeaderBytes := by
  rfl

theorem readHeader_headerBytes_append (suffix : List UInt8) :
    readHeader (headerBytes ++ suffix) = some (canonicalHeader, suffix) := by
  rfl

/-- Canonical byte artifact emitted by the source serializer. -/
def encodeArtifact (rows : List RawEndpointValues) : ByteArray :=
  (headerBytes ++ encodeRows rows).toByteArray

/-- Converting the source list to a packed byte array and back changes no
byte. -/
theorem toList_toByteArray (bytes : List UInt8) :
    bytes.toByteArray.toList = bytes := by
  rw [SparkInterval.Certificate.SHA256.byteArrayToList_eq_dataToList]
  simp [List.data_toByteArray]

theorem byteArrayToList_append (left right : ByteArray) :
    (left ++ right).toList = left.toList ++ right.toList := by
  rw [SparkInterval.Certificate.SHA256.byteArrayToList_eq_dataToList]
  rw [SparkInterval.Certificate.SHA256.byteArrayToList_eq_dataToList]
  rw [SparkInterval.Certificate.SHA256.byteArrayToList_eq_dataToList]
  simp [ByteArray.data_append, Array.toList_append]

@[simp] theorem encodeArtifact_size (rows : List RawEndpointValues) :
    (encodeArtifact rows).size =
      transcriptHeaderBytes + rows.length * endpointValuesBytes := by
  simp [encodeArtifact, encodeRows_length]

/-- Complete serializer/parser inverse.  Its hypotheses are purely finite:
fixed row count, canonical words, and successful exact binary64 decoding. -/
theorem parse_encodeArtifact
    {rows : List RawEndpointValues} {values : List EndpointValues}
    (hlength : rows.length = ZetaHeadSourceSemantics.sourceCount)
    (hcanonical : RowsCanonical rows)
    (hdecode : decodeRows rows = some values) :
    parse (encodeArtifact rows) =
      some { header := canonicalHeader, values := values } := by
  unfold parse
  have hsize : (encodeArtifact rows).size = transcriptBytes := by
    simp [encodeArtifact_size, transcriptBytes, hlength]
  rw [hsize]
  simp only [if_pos]
  rw [show (encodeArtifact rows).toList =
      headerBytes ++ encodeRows rows by
    simp [encodeArtifact, byteArrayToList_append, toList_toByteArray]]
  rw [readHeader_headerBytes_append]
  rw [show ZetaHeadSourceSemantics.sourceCount = rows.length by
    exact hlength.symm]
  have hrows :
      readEndpointRows rows.length (encodeRows rows) =
        some (values, []) := by
    simpa using
      (readEndpointRows_encodeRows_append hcanonical hdecode [])
  simp [hrows]

/-- A checked generated row list has a uniquely named decoded transcript. -/
theorem exists_parsed_encodeArtifact_of_checkedRows
    {rows : List RawEndpointValues}
    (hlength : rows.length = ZetaHeadSourceSemantics.sourceCount)
    (hchecked : ∀ row, row ∈ rows → row.check = true) :
    ∃ values,
      decodeRows rows = some values /\
        parse (encodeArtifact rows) =
          some { header := canonicalHeader, values := values } := by
  have hcanonical : RowsCanonical rows := by
    intro row hrow
    exact (RawEndpointValues.check_sound (hchecked row hrow)).1
  have hdecodeExists : ∃ values, decodeRows rows = some values := by
    clear hlength hcanonical
    induction rows with
    | nil => exact ⟨[], rfl⟩
    | cons row rows induction =>
        obtain ⟨value, hvalue⟩ :=
          (RawEndpointValues.check_sound (hchecked row (by simp))).2
        have htailChecked : ∀ candidate, candidate ∈ rows →
            candidate.check = true := by
          intro candidate hmember
          exact hchecked candidate (by simp [hmember])
        obtain ⟨values, hvalues⟩ := induction htailChecked
        exact ⟨value :: values, by
          simp [decodeRows, hvalue, hvalues]⟩
  obtain ⟨values, hvalues⟩ := hdecodeExists
  exact ⟨values, hvalues,
    parse_encodeArtifact hlength hcanonical hvalues⟩

end SparkInterval.TernaryGoldbach.ZetaHeadTranscriptSerializerDenotation
