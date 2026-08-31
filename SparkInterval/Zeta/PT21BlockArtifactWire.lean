/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import Lean.Data.Json
import SparkInterval.Execution.DeterministicFinalizerIR
import SparkInterval.Zeta.PT21ArtifactBinding

/-!
# Canonical byte decoder and deterministic finalizer for PT21 block artifacts

The production PT21 adapter emits canonical compact JSON in schema
`sparkinterval.tg.platt-pt21-lean-block-artifact.v2`.  Previously the only
route into Lean was a Python source emitter.  This module parses the retained
bytes themselves into `PT21ArtifactBinding.BlockArtifact`, re-encodes the
typed value, and requires byte-for-byte equality (including the single final
newline) before running the existing finite checker.

The decoder is total and allocation-bounded per block.  Canonical re-encoding
rules out duplicate/extra keys, whitespace variants, alternate integer or
rational spellings, a suffix after the document, uppercase digests, and
non-reduced rational fields.

The finalizer below proves only finite byte/artifact acceptance.  The separate
`PT21BlockSemanticDenotation` module converts that accepted artifact to
`BlockCriticalLine` once genuine Hardy-Z endpoint and analytic Turing
realizations are supplied.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace SparkInterval.Zeta.PT21BlockArtifactWire

open Lean
open PT21ArtifactBinding
open SparkInterval.Execution
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR

def schema : String :=
  "sparkinterval.tg.platt-pt21-lean-block-artifact.v2"

def upstreamCommit : String :=
  "42b21426718e542daa2b006dc05ea2d7f26426e6"

def maximumArtifactBytes : Nat := 16 * 1024 * 1024
def maximumJsonNesting : Nat := 16
def maximumRecordsPerStream : Nat := 10_000

/-! ## Canonical lowercase hexadecimal -/

private def lowerHexDigit (value : Nat) : Char :=
  "0123456789abcdef".toList.getD value '0'

private def byteLowerHex (value : UInt8) : List Char :=
  [lowerHexDigit (value.toNat / 16), lowerHexDigit (value.toNat % 16)]

def bytesLowerHex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap byteLowerHex)

private def lowerHexNibble (character : Char) : Option Nat :=
  if '0' ≤ character ∧ character ≤ '9' then
    some (character.toNat - '0'.toNat)
  else if 'a' ≤ character ∧ character ≤ 'f' then
    some (10 + character.toNat - 'a'.toNat)
  else
    none

private def decodeLowerHexChars : List Char → Option (List UInt8)
  | [] => some []
  | high :: low :: rest => do
      let highValue ← lowerHexNibble high
      let lowValue ← lowerHexNibble low
      let tail ← decodeLowerHexChars rest
      pure (UInt8.ofNat (16 * highValue + lowValue) :: tail)
  | _ => none

def decodeLowerHex (text : String) : Option (List UInt8) :=
  decodeLowerHexChars text.toList

private def parseDigest (json : Json) (what : String) : Except String (List UInt8) := do
  let text ← json.getStr?
  let bytes ← match decodeLowerHex text with
    | some bytes => pure bytes
    | none => throw s!"{what} is not lowercase hexadecimal"
  if bytes.length = 32 then pure bytes
  else throw s!"{what} is not a 32-byte SHA-256 value"

/-! ## Canonical JSON encoder -/

private def ratJson (value : ℚ) : Json :=
  Json.mkObj [
    ("denominator", toJson value.den),
    ("numerator", toJson value.num)
  ]

private def intervalJson (interval : SparkInterval.Certificate.RatInterval) : Json :=
  Json.mkObj [("hi", ratJson interval.hi), ("lo", ratJson interval.lo)]

private def endpointJson (endpoint : SignedEndpoint) : Json :=
  Json.mkObj [
    ("enclosure", intervalJson endpoint.enclosure),
    ("positive", toJson endpoint.positive)
  ]

private def resolverText : Resolver → String
  | .direct => "direct"
  | .stationaryLeft => "stationary_left"
  | .stationaryRight => "stationary_right"
  | .pinnedArbFallback => "pinned_arb_fallback"

private def bracketJson (record : BracketRecord) : Json :=
  Json.mkObj [
    ("fallback_receipt_sha256", match record.fallbackReceiptSha256 with
      | none => .null
      | some digest => .str (bytesLowerHex digest)),
    ("lower_offset", ratJson record.lowerOffset),
    ("lower_value", endpointJson record.lowerValue),
    ("resolver", .str (resolverText record.resolver)),
    ("upper_offset", ratJson record.upperOffset),
    ("upper_value", endpointJson record.upperValue)
  ]

private def eventJson (event : IsolationEvent) : Json :=
  Json.mkObj [
    ("left_sample", toJson event.leftSample),
    ("multiplicity", toJson event.multiplicity),
    ("right_sample", toJson event.rightSample)
  ]

private def streamJson (stream : Stream) : Json :=
  Json.mkObj [
    ("brackets", .arr (stream.brackets.map bracketJson).toArray),
    ("events", .arr (stream.events.map eventJson).toArray),
    ("left_boundary", endpointJson stream.leftBoundary),
    ("right_boundary", endpointJson stream.rightBoundary)
  ]

private def turingSideJson (side : TuringSidePayload) : Json :=
  Json.mkObj [
    ("count", toJson side.count),
    ("im_gamma_integral", intervalJson side.imGammaIntegral),
    ("log_pi", intervalJson side.logPi),
    ("pi", intervalJson side.pi),
    ("quotient", intervalJson side.quotient),
    ("s_bound", intervalJson side.sBound)
  ]

def canonicalJson (artifact : BlockArtifact) : Json :=
  Json.mkObj [
    ("block", toJson artifact.block),
    ("height_lower", toJson artifact.heightLower),
    ("height_upper", toJson artifact.heightUpper),
    ("required_sign_packet_sha256",
      .str (bytesLowerHex artifact.requiredSignPacketSha256)),
    ("schema", .str schema),
    ("source_trace_sha256", .str (bytesLowerHex artifact.sourceTraceSha256)),
    ("streams", Json.mkObj [
      ("left_flank", streamJson artifact.leftFlank),
      ("main", streamJson artifact.main),
      ("right_flank", streamJson artifact.rightFlank)
    ]),
    ("turing", Json.mkObj [
      ("lower", turingSideJson artifact.turing.lower),
      ("upper", turingSideJson artifact.turing.upper)
    ]),
    ("upstream_commit", .str upstreamCommit),
    ("window_center", toJson artifact.windowCenter)
  ]

def canonicalText (artifact : BlockArtifact) : String :=
  (canonicalJson artifact).compress

def canonicalBytes (artifact : BlockArtifact) : ByteArray :=
  (canonicalText artifact ++ "\n").toUTF8

/-! ## Allocation preflight and strict typed parser -/

private structure JsonScanState where
  depth : Nat := 0
  inString : Bool := false
  escaped : Bool := false
  valid : Bool := true

private def scanJsonChar
    (state : JsonScanState) (character : Char) : JsonScanState :=
  if !state.valid then state
  else if state.inString then
    if state.escaped then { state with escaped := false }
    else if character == '\\' then { state with escaped := true }
    else if character == '"' then { state with inString := false }
    else state
  else if character == '"' then
    { state with inString := true }
  else if character == '{' || character == '[' then
    let depth := state.depth + 1
    { state with depth, valid := decide (depth ≤ maximumJsonNesting) }
  else if character == '}' || character == ']' then
    if state.depth = 0 then { state with valid := false }
    else { state with depth := state.depth - 1 }
  else state

def jsonNestingWithinLimit (text : String) : Bool :=
  let state := text.foldl scanJsonChar {}
  state.valid && !state.inString && !state.escaped && state.depth == 0

private def exactFields
    (json : Json) (expected : List String) (what : String) : Except String Unit := do
  let object ← match json.getObj? with
    | .ok object => pure object
    | .error _ => throw s!"{what} must be an object"
  let keys := object.keys
  if keys.length = expected.length && keys.all expected.contains then pure ()
  else throw s!"{what} has the wrong field set"

private def field (json : Json) (name what : String) : Except String Json :=
  match json.getObjVal? name with
  | .ok value => pure value
  | .error _ => throw s!"{what} is missing field {name}"

private def natField (json : Json) (name what : String) : Except String Nat := do
  ( ← field json name what).getNat?

private def intField (json : Json) (name what : String) : Except String Int := do
  ( ← field json name what).getInt?

private def stringField
    (json : Json) (name what : String) : Except String String := do
  ( ← field json name what).getStr?

private def boolField (json : Json) (name what : String) : Except String Bool := do
  ( ← field json name what).getBool?

private def parseRat (json : Json) (what : String) : Except String ℚ := do
  exactFields json ["denominator", "numerator"] what
  let numerator ← intField json "numerator" what
  let denominator ← natField json "denominator" what
  if hdenominator : denominator ≠ 0 then
    let value := Rat.normalize numerator denominator hdenominator
    if value.num = numerator && value.den = denominator then pure value
    else throw s!"{what} is not in canonical lowest terms"
  else
    throw s!"{what}.denominator must be positive"

private def parseInterval (json : Json) (what : String) :
    Except String SparkInterval.Certificate.RatInterval := do
  exactFields json ["hi", "lo"] what
  let lo ← parseRat (← field json "lo" what) s!"{what}.lo"
  let hi ← parseRat (← field json "hi" what) s!"{what}.hi"
  pure ⟨lo, hi⟩

private def parseEndpoint (json : Json) (what : String) :
    Except String SignedEndpoint := do
  exactFields json ["enclosure", "positive"] what
  pure {
    enclosure := ← parseInterval (← field json "enclosure" what)
      s!"{what}.enclosure"
    positive := ← boolField json "positive" what
  }

private def parseResolver (json : Json) (what : String) : Except String Resolver := do
  match ← json.getStr? with
  | "direct" => pure .direct
  | "stationary_left" => pure .stationaryLeft
  | "stationary_right" => pure .stationaryRight
  | "pinned_arb_fallback" => pure .pinnedArbFallback
  | _ => throw s!"{what} is not a known resolver"

private def parseOptionalDigest (json : Json) (what : String) :
    Except String (Option (List UInt8)) := do
  if json.isNull then pure none
  else some <$> parseDigest json what

private def parseBracket (json : Json) (what : String) :
    Except String BracketRecord := do
  exactFields json
    ["fallback_receipt_sha256", "lower_offset", "lower_value", "resolver",
      "upper_offset", "upper_value"] what
  pure {
    lowerOffset := ← parseRat (← field json "lower_offset" what)
      s!"{what}.lower_offset"
    upperOffset := ← parseRat (← field json "upper_offset" what)
      s!"{what}.upper_offset"
    lowerValue := ← parseEndpoint (← field json "lower_value" what)
      s!"{what}.lower_value"
    upperValue := ← parseEndpoint (← field json "upper_value" what)
      s!"{what}.upper_value"
    resolver := ← parseResolver (← field json "resolver" what)
      s!"{what}.resolver"
    fallbackReceiptSha256 := ← parseOptionalDigest
      (← field json "fallback_receipt_sha256" what)
      s!"{what}.fallback_receipt_sha256"
  }

private def parseEvent (json : Json) (what : String) :
    Except String IsolationEvent := do
  exactFields json ["left_sample", "multiplicity", "right_sample"] what
  pure {
    leftSample := ← intField json "left_sample" what
    rightSample := ← intField json "right_sample" what
    multiplicity := ← natField json "multiplicity" what
  }

private def parseBoundedArray
    {T : Type} (json : Json) (what : String)
    (parseItem : Json → String → Except String T) : Except String (List T) := do
  let items ← json.getArr?
  if items.size ≤ maximumRecordsPerStream then
    items.toList.mapIdxM fun index item => parseItem item s!"{what}[{index}]"
  else throw s!"{what} exceeds the format limit"

private def parseStream (json : Json) (what : String) : Except String Stream := do
  exactFields json ["brackets", "events", "left_boundary", "right_boundary"] what
  pure {
    leftBoundary := ← parseEndpoint (← field json "left_boundary" what)
      s!"{what}.left_boundary"
    rightBoundary := ← parseEndpoint (← field json "right_boundary" what)
      s!"{what}.right_boundary"
    brackets := ← parseBoundedArray (← field json "brackets" what)
      s!"{what}.brackets" parseBracket
    events := ← parseBoundedArray (← field json "events" what)
      s!"{what}.events" parseEvent
  }

private def parseTuringSide (json : Json) (what : String) :
    Except String TuringSidePayload := do
  exactFields json
    ["count", "im_gamma_integral", "log_pi", "pi", "quotient", "s_bound"] what
  pure {
    sBound := ← parseInterval (← field json "s_bound" what) s!"{what}.s_bound"
    logPi := ← parseInterval (← field json "log_pi" what) s!"{what}.log_pi"
    imGammaIntegral := ← parseInterval
      (← field json "im_gamma_integral" what) s!"{what}.im_gamma_integral"
    pi := ← parseInterval (← field json "pi" what) s!"{what}.pi"
    quotient := ← parseInterval (← field json "quotient" what)
      s!"{what}.quotient"
    count := ← natField json "count" what
  }

private def parseArtifactJson (json : Json) : Except String BlockArtifact := do
  exactFields json
    ["block", "height_lower", "height_upper", "required_sign_packet_sha256",
      "schema", "source_trace_sha256", "streams", "turing",
      "upstream_commit", "window_center"] "PT21 block artifact"
  let schemaValue ← stringField json "schema" "PT21 block artifact"
  if schemaValue = schema then pure () else throw "PT21 schema differs"
  let commit ← stringField json "upstream_commit" "PT21 block artifact"
  if commit = upstreamCommit then pure () else throw "PT21 upstream commit differs"
  let streams ← field json "streams" "PT21 block artifact"
  exactFields streams ["left_flank", "main", "right_flank"] "PT21 streams"
  let turing ← field json "turing" "PT21 block artifact"
  exactFields turing ["lower", "upper"] "PT21 Turing payload"
  pure {
    block := ← natField json "block" "PT21 block artifact"
    heightLower := ← natField json "height_lower" "PT21 block artifact"
    heightUpper := ← natField json "height_upper" "PT21 block artifact"
    windowCenter := ← natField json "window_center" "PT21 block artifact"
    upstreamCommitSha1 := pinnedUpstreamCommitSha1
    requiredSignPacketSha256 := ← parseDigest
      (← field json "required_sign_packet_sha256" "PT21 block artifact")
      "required_sign_packet_sha256"
    sourceTraceSha256 := ← parseDigest
      (← field json "source_trace_sha256" "PT21 block artifact")
      "source_trace_sha256"
    main := ← parseStream (← field streams "main" "PT21 streams")
      "streams.main"
    leftFlank := ← parseStream
      (← field streams "left_flank" "PT21 streams") "streams.left_flank"
    rightFlank := ← parseStream
      (← field streams "right_flank" "PT21 streams") "streams.right_flank"
    turing := {
      lower := ← parseTuringSide (← field turing "lower" "PT21 Turing payload")
        "turing.lower"
      upper := ← parseTuringSide (← field turing "upper" "PT21 Turing payload")
        "turing.upper"
    }
  }

private def parseUnchecked (raw : ByteArray) : Except String BlockArtifact := do
  if 0 < raw.size && raw.size ≤ maximumArtifactBytes then pure ()
  else throw "PT21 block artifact has an invalid byte length"
  let text ← match String.fromUTF8? raw with
    | some text => pure text
    | none => throw "PT21 block artifact is not UTF-8"
  if text.endsWith "\n" then pure () else throw "PT21 block artifact lacks one final newline"
  let body := (text.dropEnd 1).toString
  if jsonNestingWithinLimit body then pure () else throw "PT21 JSON nesting is invalid"
  let json ← match Json.parse body with
    | .ok json => pure json
    | .error message => throw s!"invalid PT21 JSON: {message}"
  parseArtifactJson json

/-- Total decoder for exact canonical v2 artifact bytes. -/
def parse (raw : ByteArray) : Option BlockArtifact := do
  let artifact ← (parseUnchecked raw).toOption
  if canonicalBytes artifact = raw then some artifact else none

/-- Successful parsing fixes every byte, including exact EOF. -/
theorem parse_canonicalBytes {raw : ByteArray} {artifact : BlockArtifact}
    (hparse : parse raw = some artifact) : canonicalBytes artifact = raw := by
  unfold parse at hparse
  cases hcandidate : (parseUnchecked raw).toOption with
  | none => simp [hcandidate] at hparse
  | some candidate =>
      by_cases hcanonical : canonicalBytes candidate = raw
      · simp [hcandidate, hcanonical] at hparse
        cases hparse
        exact hcanonical
      · simp [hcandidate, hcanonical] at hparse

/-- One fail-closed Boolean over parsing, canonicality, and the existing exact
rational block checker. -/
def checkBytes (raw : ByteArray) : Bool :=
  match parse raw with
  | none => false
  | some artifact => artifact.check

def ValidatedBytes (raw : ByteArray) : Prop :=
  ∃ artifact : BlockArtifact,
    parse raw = some artifact ∧ artifact.check = true

theorem checkBytes_sound {raw : ByteArray} (hcheck : checkBytes raw = true) :
    ValidatedBytes raw := by
  unfold checkBytes at hcheck
  cases hparse : parse raw with
  | none => simp [hparse] at hcheck
  | some artifact => exact ⟨artifact, hparse, by simpa [hparse] using hcheck⟩

/-! ## Deterministic source finalizer -/

def checkerId : String :=
  "sparkinterval.zeta.pt21.block-artifact.canonical-v2"

def resultBytes : ByteArray := "true".toUTF8

def Accepts (inputBytes outputBytes : ByteArray) : Prop :=
  outputBytes = resultBytes ∧ ValidatedBytes inputBytes

def nativeChecker : NativeCheckerSemantics where
  checkerId := checkerId
  accepts := Accepts

def program : Program where
  contractId := checkerId
  run := fun inputBytes =>
    if checkBytes inputBytes then .returned resultBytes else .rejected 1

theorem program_refines : RefinesNativeChecker program nativeChecker := by
  constructor
  · rfl
  · intro inputBytes outputBytes hreturned
    simp only [Program.successBehavior, program] at hreturned
    split at hreturned
    · rename_i hcheck
      cases hreturned
      exact ⟨rfl, checkBytes_sound hcheck⟩
    · contradiction

def certificate : Certificate nativeChecker :=
  ⟨program, program_refines⟩

theorem validatedBytes_of_programRun {inputBytes : ByteArray}
    (hrun : program.run inputBytes = .returned resultBytes) :
    ValidatedBytes inputBytes :=
  (certificate.accepts hrun).2

end SparkInterval.Zeta.PT21BlockArtifactWire
