/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorDenotation
import SparkInterval.TernaryGoldbach.A7BoundaryWire

/-!
# Bounded wire format for the direct A.7 interval evaluator

This file fixes the byte-level request and output formats for a replacement
A.7 evaluator.  A request names one contiguous shard of at most 128 retained
leaves.  An output contains one fixed-width rich witness per requested leaf:
a direct disk for the finite zeta formula, a direct disk for the correlated
finite `rawG` formula, and exact rational centre-norm witnesses.

Every scalar is a signed dyadic with a 256-bit mantissa and bounded signed
32-bit exponent.  The parser is total, checks exact lengths, rejects negative
zero, checks the output payload SHA-256, and binds the output to the exact
request SHA-256.  The final arithmetic checker operates only on decoded
rationals.

This is a format and checker specification.  It does not claim that a C/Clight
evaluator implementing the format exists, and it runs no retained leaf.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorWire

open SparkInterval.Certificate
open SparkInterval.Certified
open A7BoundaryCertificate
open A7BoundaryIntervalEvaluatorDenotation

namespace BaseWire

abbrev checkedSlice? := A7BoundaryWire.checkedSlice?
abbrev readU32LE := A7BoundaryWire.readU32LE
abbrev readU64LE := A7BoundaryWire.readU64LE
abbrev readI32LE := A7BoundaryWire.readI32LE
abbrev readNatBE := A7BoundaryWire.readNatBE
abbrev readDigest := A7BoundaryWire.readDigest
abbrev byteArrayLowerHex := A7BoundaryWire.byteArrayLowerHex
abbrev digestNonzero := A7BoundaryWire.digestNonzero

end BaseWire

/-! ## Fixed layouts -/

def formatVersion : Nat := 1
def requestBytes : Nat := 112
def outputHeaderBytes : Nat := 176
def scalarBytes : Nat := 40
def outputRecordBytes : Nat := 336
def maximumLeaves : Nat := maximumShardLeaves

def requestMagic : List UInt8 :=
  [0x54, 0x47, 0x41, 0x37, 0x45, 0x52, 0x51, 0x31]

def outputMagic : List UInt8 :=
  [0x54, 0x47, 0x41, 0x37, 0x45, 0x56, 0x4c, 0x31]

/-! ## Signed dyadic scalar -/

/-- Wire semantic value `(-1)^negative * mantissa * 2^exponent`. -/
structure SignedDyadic where
  negative : Bool
  mantissa : ℕ
  exponent : ℤ
  deriving Repr, DecidableEq, BEq

namespace SignedDyadic

def value (scalar : SignedDyadic) : ℚ :=
  if scalar.negative then
    -dyadicValue scalar.mantissa scalar.exponent
  else
    dyadicValue scalar.mantissa scalar.exponent

@[simp] theorem value_nonnegative (mantissa : ℕ) (exponent : ℤ) :
    0 ≤ (SignedDyadic.mk false mantissa exponent).value := by
  cases exponent <;> simp [value, dyadicValue] <;> positivity

end SignedDyadic

private def parseSignedDyadicAt
    (raw : ByteArray) (offset : Nat) : Option SignedDyadic := do
  let sign ← BaseWire.readU32LE raw offset
  let negative ←
    if sign = 0 then
      some false
    else if sign = 1 then
      some true
    else
      none
  let exponent ← BaseWire.readI32LE raw (offset + 4)
  if (-16384 : ℤ) ≤ exponent && exponent ≤ 16384 then pure () else none
  let mantissa ← BaseWire.readNatBE 32 raw (offset + 8)
  if negative && mantissa = 0 then none else pure ()
  pure ⟨negative, mantissa, exponent⟩

private def parseNonnegativeDyadicAt
    (raw : ByteArray) (offset : Nat) : Option SignedDyadic := do
  let scalar ← parseSignedDyadicAt raw offset
  if scalar.negative then none else some scalar

/-! ## Request -/

/-- Exact request decoded from `TGA7ERQ1`.

The certificate digest pins the retained seven-field artifact.  The
approximation digest pins the finite formula, constants, and error-budget
manifest compiled into the evaluator. -/
structure Request where
  shard : ShardRequest
  totalLeafCount : ℕ
  certificateSHA256 : ByteArray
  approximationSHA256 : ByteArray
  deriving DecidableEq

def parseRequest (raw : ByteArray) : Option Request := do
  if raw.size = requestBytes then pure () else none
  let magic ← BaseWire.checkedSlice? raw 0 8
  if magic = requestMagic.toByteArray then pure () else none
  let version ← BaseWire.readU32LE raw 8
  if version = formatVersion then pure () else none
  let encodedBytes ← BaseWire.readU32LE raw 12
  if encodedBytes = requestBytes then pure () else none
  let offset ← BaseWire.readU64LE raw 16
  let count ← BaseWire.readU32LE raw 24
  if 0 < count && count ≤ maximumLeaves then pure () else none
  let totalLeafCount ← BaseWire.readU32LE raw 28
  if 0 < totalLeafCount && offset + count ≤ totalLeafCount then
    pure ()
  else
    none
  let certificateSHA256 ← BaseWire.readDigest raw 32
  let approximationSHA256 ← BaseWire.readDigest raw 64
  if BaseWire.digestNonzero certificateSHA256 &&
      BaseWire.digestNonzero approximationSHA256 then
    pure ()
  else
    none
  let reserved ← BaseWire.checkedSlice? raw 96 16
  if reserved = (List.replicate 16 (0 : UInt8)).toByteArray then
    pure ()
  else
    none
  pure {
    shard := ⟨offset, count⟩
    totalLeafCount
    certificateSHA256
    approximationSHA256
  }

/-! ## Rich output artifact -/

structure OutputHeader where
  shard : ShardRequest
  totalLeafCount : ℕ
  certificateSHA256 : ByteArray
  approximationSHA256 : ByteArray
  requestSHA256 : ByteArray
  payloadSHA256 : ByteArray
  deriving DecidableEq

namespace OutputHeader

def matchesRequest (header : OutputHeader) (requestRaw : ByteArray)
    (request : Request) : Bool :=
  header.shard = request.shard &&
    header.totalLeafCount = request.totalLeafCount &&
    header.certificateSHA256 = request.certificateSHA256 &&
    header.approximationSHA256 = request.approximationSHA256 &&
    SHA256.digestByteArray requestRaw =
      BaseWire.byteArrayLowerHex header.requestSHA256

end OutputHeader

private def parseOutputHeader (raw : ByteArray) : Option OutputHeader := do
  let magic ← BaseWire.checkedSlice? raw 0 8
  if magic = outputMagic.toByteArray then pure () else none
  let version ← BaseWire.readU32LE raw 8
  if version = formatVersion then pure () else none
  let encodedHeaderBytes ← BaseWire.readU32LE raw 12
  if encodedHeaderBytes = outputHeaderBytes then pure () else none
  let encodedRecordBytes ← BaseWire.readU32LE raw 16
  if encodedRecordBytes = outputRecordBytes then pure () else none
  let reserved ← BaseWire.readU32LE raw 20
  if reserved = 0 then pure () else none
  let offset ← BaseWire.readU64LE raw 24
  let count ← BaseWire.readU32LE raw 32
  if 0 < count && count ≤ maximumLeaves then pure () else none
  let totalLeafCount ← BaseWire.readU32LE raw 36
  if 0 < totalLeafCount && offset + count ≤ totalLeafCount then
    pure ()
  else
    none
  let certificateSHA256 ← BaseWire.readDigest raw 40
  let approximationSHA256 ← BaseWire.readDigest raw 72
  let requestSHA256 ← BaseWire.readDigest raw 104
  let payloadSHA256 ← BaseWire.readDigest raw 136
  if BaseWire.digestNonzero certificateSHA256 &&
      BaseWire.digestNonzero approximationSHA256 &&
      BaseWire.digestNonzero requestSHA256 &&
      BaseWire.digestNonzero payloadSHA256 then
    pure ()
  else
    none
  let reservedTail ← BaseWire.readU64LE raw 168
  if reservedTail = 0 then pure () else none
  pure {
    shard := ⟨offset, count⟩
    totalLeafCount
    certificateSHA256
    approximationSHA256
    requestSHA256
    payloadSHA256
  }

private def parseRecordAt
    (raw : ByteArray) (offset : Nat) : Option LeafWitness := do
  let edgeId ← BaseWire.readU32LE raw offset
  if edgeId < 4 then pure () else none
  let depth ← BaseWire.readU32LE raw (offset + 4)
  if depth ≤ 64 then pure () else none
  let index ← BaseWire.readU64LE raw (offset + 8)
  if index < 2 ^ depth then pure () else none
  let zetaRe ← parseSignedDyadicAt raw (offset + 16)
  let zetaIm ← parseSignedDyadicAt raw (offset + 56)
  let zetaRadius ← parseNonnegativeDyadicAt raw (offset + 96)
  let zetaCenterNormLower ← parseNonnegativeDyadicAt raw (offset + 136)
  let rawGRe ← parseSignedDyadicAt raw (offset + 176)
  let rawGIm ← parseSignedDyadicAt raw (offset + 216)
  let rawGRadius ← parseNonnegativeDyadicAt raw (offset + 256)
  let rawGCenterNormUpper ← parseNonnegativeDyadicAt raw (offset + 296)
  pure {
    key := ⟨edgeId, depth, index⟩
    zetaDisk := ⟨zetaRe.value, zetaIm.value, zetaRadius.value⟩
    zetaCenterNormLower := zetaCenterNormLower.value
    rawGDisk := ⟨rawGRe.value, rawGIm.value, rawGRadius.value⟩
    rawGCenterNormUpper := rawGCenterNormUpper.value
  }

private def parseRecords
    (raw : ByteArray) (offset : Nat) : Nat → Option (List LeafWitness)
  | 0 => some []
  | count + 1 => do
      let witness ← parseRecordAt raw offset
      let witnesses ← parseRecords raw (offset + outputRecordBytes) count
      pure (witness :: witnesses)

structure Artifact where
  header : OutputHeader
  records : List LeafWitness
  wireSize : ℕ
  deriving DecidableEq

def parseOutput (raw : ByteArray) : Option Artifact := do
  let header ← parseOutputHeader raw
  let expectedBytes := outputHeaderBytes +
    header.shard.count * outputRecordBytes
  if raw.size = expectedBytes then pure () else none
  let payload ← BaseWire.checkedSlice? raw outputHeaderBytes
    (header.shard.count * outputRecordBytes)
  if SHA256.digestByteArray payload =
      BaseWire.byteArrayLowerHex header.payloadSHA256 then
    pure ()
  else
    none
  let records ← parseRecords raw outputHeaderBytes header.shard.count
  pure ⟨header, records, raw.size⟩

/-- Parse an output and require all request-binding fields, including the
SHA-256 of the exact request bytes, to match. -/
def parseOutputForRequest
    (requestRaw outputRaw : ByteArray) : Option (Request × Artifact) := do
  let request ← parseRequest requestRaw
  let artifact ← parseOutput outputRaw
  if artifact.header.matchesRequest requestRaw request then
    pure (request, artifact)
  else
    none

theorem parseOutputForRequest_request
    {requestRaw outputRaw : ByteArray} {parsed : Request × Artifact}
    (hparse : parseOutputForRequest requestRaw outputRaw = some parsed) :
    parseRequest requestRaw = some parsed.1 := by
  unfold parseOutputForRequest at hparse
  cases hrequest : parseRequest requestRaw with
  | none => simp [hrequest] at hparse
  | some request =>
      cases houtput : parseOutput outputRaw with
      | none => simp [hrequest, houtput] at hparse
      | some artifact =>
          cases hmatches : artifact.header.matchesRequest requestRaw request with
          | false =>
              simp [hrequest, houtput, hmatches] at hparse
          | true =>
              simp [hrequest, houtput, hmatches] at hparse
              subst parsed
              rfl

/-! ## Exact finite checker -/

def RowsAccepted (approximation : Approximation) :
    List DyadicLeaf → List LeafWitness → Prop
  | [], [] => True
  | leaf :: leaves, witness :: witnesses =>
      witness.Accepted approximation leaf ∧
        RowsAccepted approximation leaves witnesses
  | _, _ => False

/-- Exact aligned position in the expected-leaf/output-row pair.  Keeping the
alignment relation explicit lets source serialization prove only which row it
emitted; rational acceptance is then recovered from `RowsAccepted`. -/
inductive RowsAt : Nat → List DyadicLeaf → List LeafWitness →
    DyadicLeaf → LeafWitness → Prop where
  | zero {leaf leaves witness witnesses} :
      RowsAt 0 (leaf :: leaves) (witness :: witnesses) leaf witness
  | succ {position leaf leaves witness witnesses selectedLeaf selectedWitness} :
      RowsAt position leaves witnesses selectedLeaf selectedWitness →
      RowsAt (position + 1) (leaf :: leaves) (witness :: witnesses)
        selectedLeaf selectedWitness

namespace RowsAt

theorem witness_mem
    {position : Nat} {leaves : List DyadicLeaf}
    {witnesses : List LeafWitness} {leaf : DyadicLeaf}
    {witness : LeafWitness}
    (hat : RowsAt position leaves witnesses leaf witness) :
    witness ∈ witnesses := by
  induction hat with
  | zero => simp
  | succ _ ih => exact List.mem_cons_of_mem _ ih

theorem accepted
    {approximation : Approximation} {position : Nat}
    {leaves : List DyadicLeaf} {witnesses : List LeafWitness}
    {leaf : DyadicLeaf} {witness : LeafWitness}
    (hrows : RowsAccepted approximation leaves witnesses)
    (hat : RowsAt position leaves witnesses leaf witness) :
    witness.Accepted approximation leaf := by
  induction hat with
  | zero => exact hrows.1
  | succ _ ih => exact ih hrows.2

end RowsAt

instance instDecidableRowsAccepted (approximation : Approximation)
    (leaves : List DyadicLeaf) (witnesses : List LeafWitness) :
    Decidable (RowsAccepted approximation leaves witnesses) := by
  induction leaves generalizing witnesses with
  | nil => cases witnesses <;> simp only [RowsAccepted] <;> infer_instance
  | cons leaf leaves ih =>
      cases witnesses with
      | nil => simp only [RowsAccepted]; infer_instance
      | cons witness witnesses =>
          simp only [RowsAccepted]
          exact instDecidableAnd

def checkRows (approximation : Approximation) :
    List DyadicLeaf → List LeafWitness → Bool
  | [], [] => true
  | leaf :: leaves, witness :: witnesses =>
      witness.check approximation leaf &&
        checkRows approximation leaves witnesses
  | _, _ => false

theorem checkRows_sound
    {approximation : Approximation} {leaves : List DyadicLeaf}
    {witnesses : List LeafWitness}
    (hcheck : checkRows approximation leaves witnesses = true) :
    RowsAccepted approximation leaves witnesses := by
  induction leaves generalizing witnesses with
  | nil =>
      cases witnesses <;> simp [checkRows, RowsAccepted] at hcheck ⊢
  | cons leaf leaves ih =>
      cases witnesses with
      | nil => simp [checkRows] at hcheck
      | cons witness witnesses =>
          simp only [checkRows, Bool.and_eq_true] at hcheck
          exact ⟨LeafWitness.check_sound hcheck.1, ih hcheck.2⟩

def expectedLeaves (certificate : Certificate) (request : Request) :
    List DyadicLeaf :=
  (certificate.leaves.drop request.shard.offset).take request.shard.count

/-- Deployment manifest pinned independently of the request bytes. -/
structure Manifest where
  certificateSHA256 : ByteArray
  approximationSHA256 : ByteArray
  totalLeafCount : ℕ
  deriving DecidableEq

namespace Request

def Matches (request : Request) (manifest : Manifest)
    (certificate : Certificate) : Prop :=
  request.certificateSHA256 = manifest.certificateSHA256 ∧
    request.approximationSHA256 = manifest.approximationSHA256 ∧
    request.totalLeafCount = manifest.totalLeafCount ∧
    manifest.totalLeafCount = certificate.leaves.length ∧
    request.shard.WellFormed certificate

instance instDecidableMatches (request : Request) (manifest : Manifest)
    (certificate : Certificate) :
    Decidable (request.Matches manifest certificate) := by
  unfold Matches
  infer_instance

end Request

/-- Total parse-and-check entry point.  It never evaluates zeta, `rawG`, or
the approximation formula. -/
def validate (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (requestRaw outputRaw : ByteArray) :
    Option (Request × Artifact) := do
  let parsed ← parseOutputForRequest requestRaw outputRaw
  let request := parsed.1
  let artifact := parsed.2
  if request.Matches manifest certificate then pure () else none
  if checkRows approximation (expectedLeaves certificate request)
      artifact.records then
    pure parsed
  else
    none

def Validated (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (requestRaw outputRaw : ByteArray) : Prop :=
  ∃ request artifact,
    parseOutputForRequest requestRaw outputRaw = some (request, artifact) ∧
      request.Matches manifest certificate ∧
      RowsAccepted approximation (expectedLeaves certificate request)
        artifact.records

theorem validate_sound
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {requestRaw outputRaw : ByteArray}
    {parsed : Request × Artifact}
    (hvalidate : validate manifest certificate approximation requestRaw
      outputRaw = some parsed) :
    Validated manifest certificate approximation requestRaw outputRaw := by
  unfold validate at hvalidate
  cases hparse : parseOutputForRequest requestRaw outputRaw with
  | none => simp [hparse] at hvalidate
  | some result =>
      rcases result with ⟨request, artifact⟩
      by_cases hmatches : request.Matches manifest certificate
      · by_cases hcheck : checkRows approximation
            (expectedLeaves certificate request) artifact.records = true
        · simp [hparse, hmatches, hcheck] at hvalidate
          exact ⟨request, artifact, hparse, hmatches,
            checkRows_sound hcheck⟩
        · simp [hparse, hmatches, hcheck] at hvalidate
      · simp [hparse, hmatches] at hvalidate

theorem validate_request
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {requestRaw outputRaw : ByteArray}
    {parsed : Request × Artifact}
    (hvalidate : validate manifest certificate approximation requestRaw
      outputRaw = some parsed) :
    parseRequest requestRaw = some parsed.1 := by
  unfold validate at hvalidate
  cases hparse : parseOutputForRequest requestRaw outputRaw with
  | none => simp [hparse] at hvalidate
  | some result =>
      by_cases hmatches : result.1.Matches manifest certificate
      · by_cases hcheck : checkRows approximation
            (expectedLeaves certificate result.1) result.2.records = true
        · simp [hparse, hmatches, hcheck] at hvalidate
          subst parsed
          exact parseOutputForRequest_request hparse
        · simp [hparse, hmatches, hcheck] at hvalidate
      · simp [hparse, hmatches] at hvalidate

theorem validate_components
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {requestRaw outputRaw : ByteArray}
    {request : Request} {artifact : Artifact}
    (hvalidate : validate manifest certificate approximation requestRaw
      outputRaw = some (request, artifact)) :
    request.Matches manifest certificate ∧
      RowsAccepted approximation (expectedLeaves certificate request)
        artifact.records := by
  unfold validate at hvalidate
  cases hparse : parseOutputForRequest requestRaw outputRaw with
  | none => simp [hparse] at hvalidate
  | some result =>
      by_cases hmatches : result.1.Matches manifest certificate
      · by_cases hcheck : checkRows approximation
            (expectedLeaves certificate result.1) result.2.records = true
        · simp [hparse, hmatches, hcheck] at hvalidate
          subst result
          exact ⟨hmatches, checkRows_sound hcheck⟩
        · simp [hparse, hmatches, hcheck] at hvalidate
      · simp [hparse, hmatches] at hvalidate

end SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorWire
