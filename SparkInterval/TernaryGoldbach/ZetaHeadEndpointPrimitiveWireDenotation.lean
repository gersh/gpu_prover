/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadEndpointApproximationDenotation

/-!
# Raw endpoint primitive and fixed enriched host loop

This module removes another free-form seam from the atom02 source.  A concrete
endpoint primitive returns exactly two canonical little-endian binary64 words
for each requested rational ordinate.  Lean decodes those words to an exact
rational interval, constructs all 44,982 fixed head endpoint requests, and
materializes the dependent right-flank bracket values from the same primitive.

The large loop is `List.ofFn` and every proof is pointwise or inductive.  No
endpoint primitive, table row, fixture, or receipt is evaluated by Lean.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

open SparkInterval.Certificate
open SparkInterval.Certified.ComplexDisk.Wire
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadEndpointApproximationDenotation
open ZetaHeadEnrichedEvaluatorDenotation
open ZetaHeadFiniteEvaluatorAdapter
open ZetaHeadOperationalProducerDenotation
open ZetaHeadTranscriptSerializerDenotation
open ZetaHeadUpperTuringSourceDenotation

/-- Literal low/high binary64 words returned by one endpoint primitive call. -/
structure RawIntervalValues where
  lo : Bytes8
  hi : Bytes8
  deriving Repr, DecidableEq, BEq

namespace RawIntervalValues

/-- Exact finite ordered rational decode. -/
def decode (raw : RawIntervalValues) : Option RatInterval :=
  (RawInterval.mk raw.lo.toNat raw.hi.toNat).decodeFinite

/-- Canonical signed-zero spelling required by the retained row parser. -/
def Canonical (raw : RawIntervalValues) : Prop :=
  raw.lo.toNat ≠ negativeZeroWord ∧ raw.hi.toNat ≠ negativeZeroWord

instance (raw : RawIntervalValues) : Decidable raw.Canonical := by
  unfold Canonical
  infer_instance

/-- Fail-closed word checker. -/
def check (raw : RawIntervalValues) : Bool :=
  decide raw.Canonical && raw.decode.isSome

theorem check_sound {raw : RawIntervalValues} (hcheck : raw.check = true) :
    raw.Canonical ∧ ∃ interval, raw.decode = some interval := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] using hcheck

/-- Total exact-rational view used only after the surrounding checker has
established successful decoding.  The zero interval is a fail-closed fallback
for source calls that can never occur in an accepted output. -/
def decoded (raw : RawIntervalValues) : RatInterval :=
  raw.decode.getD ⟨0, 0⟩

theorem decode_eq_some_decoded {raw : RawIntervalValues}
    (hcheck : raw.check = true) : raw.decode = some raw.decoded := by
  obtain ⟨_, interval, hdecode⟩ := raw.check_sound hcheck
  simp [decoded, hdecode]

end RawIntervalValues

/-- Deterministic raw endpoint primitive intended for source/Clight
refinement. -/
abbrev RawEndpointPrimitive := ℚ → RawIntervalValues

namespace RawEndpointPrimitive

/-- Exact rational interval denoted by the raw primitive words. -/
def decoded (primitive : RawEndpointPrimitive) : EndpointPrimitive :=
  fun ordinate ↦ (primitive ordinate).decoded

/-- Four-word retained row assembled from two endpoint calls. -/
def row (primitive : RawEndpointPrimitive) (lower upper : ℚ) :
    RawEndpointValues := {
  lowerLo := (primitive lower).lo
  lowerHi := (primitive lower).hi
  upperLo := (primitive upper).lo
  upperHi := (primitive upper).hi
}

theorem row_canonical
    {primitive : RawEndpointPrimitive} {lower upper : ℚ}
    (hlower : (primitive lower).check = true)
    (hupper : (primitive upper).check = true) :
    (primitive.row lower upper).Canonical := by
  rcases (RawIntervalValues.check_sound hlower).1 with ⟨hllo, hlhi⟩
  rcases (RawIntervalValues.check_sound hupper).1 with ⟨hulo, huhi⟩
  exact ⟨hllo, hlhi, hulo, huhi⟩

theorem row_decode
    {primitive : RawEndpointPrimitive} {lower upper : ℚ}
    (hlower : (primitive lower).check = true)
    (hupper : (primitive upper).check = true) :
    (primitive.row lower upper).decode = some {
      lowerValue := primitive.decoded lower
      upperValue := primitive.decoded upper
    } := by
  rw [RawEndpointValues.decode]
  change (do
    let lowerValue ← (primitive lower).decode
    let upperValue ← (primitive upper).decode
    pure ({ lowerValue := lowerValue, upperValue := upperValue } :
      EndpointValues)) = _
  rw [RawIntervalValues.decode_eq_some_decoded hlower,
    RawIntervalValues.decode_eq_some_decoded hupper]
  rfl

end RawEndpointPrimitive

/-- Exact raw row requested for one fixed table cell. -/
def rawRowAt (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : RawEndpointValues :=
  primitive.row (table.entries index).toCell.lower
    (table.entries index).toCell.upper

/-- Literal fixed head loop. -/
def rawRowsList {count : Nat}
    (rows : Fin count → RawEndpointValues) : List RawEndpointValues :=
  List.ofFn rows

theorem rawRowsList_eq {count : Nat}
    (rows : Fin count → RawEndpointValues) :
    rawRowsList rows = List.ofFn rows := rfl

attribute [irreducible] rawRowsList

@[simp] theorem rawRowsList_length {count : Nat}
    (rows : Fin count → RawEndpointValues) :
    (rawRowsList rows).length = count := by
  rw [rawRowsList_eq]
  simp

def headRows (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) : List RawEndpointValues :=
  rawRowsList (rawRowAt table primitive)

theorem headRows_eq_ofFn
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) :
    headRows table primitive = rawRowsList (rawRowAt table primitive) := rfl

@[simp] theorem headRows_length
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) :
    (headRows table primitive).length =
      ZetaHeadSourceSemantics.sourceCount := by
  simp [headRows]

/-- Exact finite word checks for the requests in the fixed table. -/
structure HeadChecks (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) : Prop where
  lower : ∀ index,
    (primitive (table.entries index).toCell.lower).check = true
  upper : ∀ index,
    (primitive (table.entries index).toCell.upper).check = true

namespace HeadChecks

theorem rowsCanonical
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    (checks : HeadChecks table primitive) :
    RowsCanonical (headRows table primitive) := by
  intro row hrow
  rw [headRows, rawRowsList_eq, List.mem_ofFn] at hrow
  obtain ⟨index, rfl⟩ := hrow
  exact primitive.row_canonical (checks.lower index) (checks.upper index)

end HeadChecks

/-- Pointwise successful row decoding implies exact decoding of a whole
`List.ofFn`.  The proof is independent of the list length. -/
theorem decodeRows_ofFn
    {count : Nat} (raw : Fin count → RawEndpointValues)
    (values : Fin count → EndpointValues)
    (hdecode : ∀ index, (raw index).decode = some (values index)) :
    decodeRows (List.ofFn raw) = some (List.ofFn values) := by
  induction count with
  | zero => rfl
  | succ count induction =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [decodeRows, hdecode 0]
      rw [induction (fun index ↦ raw index.succ)
        (fun index ↦ values index.succ) (fun index ↦ hdecode index.succ)]
      rfl

/-- Named-list version of `decodeRows_ofFn`.  Both constructors stay opaque
when this theorem is instantiated at the 22,491-row source count. -/
theorem decodeRows_rawRowsList
    {count : Nat} (raw : Fin count → RawEndpointValues)
    (values : Fin count → EndpointValues)
    (hdecode : ∀ index, (raw index).decode = some (values index)) :
    decodeRows (rawRowsList raw) = some (endpointValuesList values) := by
  rw [rawRowsList_eq, endpointValuesList_eq]
  exact decodeRows_ofFn raw values hdecode

/-- The fixed raw host loop decodes to precisely the canonical structured
transcript values. -/
theorem decodeRows_headRows
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    (checks : HeadChecks table primitive) :
    decodeRows (headRows table primitive) =
      some (structuredTranscript table primitive.decoded
        ZetaHeadSourceSemantics.sourceCount).values := by
  change decodeRows (rawRowsList (rawRowAt table primitive)) =
    some (endpointValuesList (endpointValuesAt table primitive.decoded))
  exact decodeRows_rawRowsList (rawRowAt table primitive)
    (endpointValuesAt table primitive.decoded) (fun index ↦
      primitive.row_decode (checks.lower index) (checks.upper index))

/-! ## Dependent right-flank materializer -/

/-- Coordinate-only right-flank output.  Endpoint intervals are deliberately
absent: the fixed wrapper obtains them from the same raw primitive used by the
head loop. -/
structure FlankCoordinates (slots : Nat) where
  lower : Fin slots → ℚ
  upper : Fin slots → ℚ

namespace FlankCoordinates

def family {slots : Nat} (coordinates : FlankCoordinates slots)
    (primitive : RawEndpointPrimitive) :
    TouchingRationalBracketFamily slots where
  entries index := {
    lower := coordinates.lower index
    upper := coordinates.upper index
    lowerValue := primitive.decoded (coordinates.lower index)
    upperValue := primitive.decoded (coordinates.upper index)
  }

@[simp] theorem family_lowerValue
    {slots : Nat}
    (coordinates : FlankCoordinates slots)
    (primitive : RawEndpointPrimitive) (index : Fin slots) :
    ((coordinates.family primitive).entries index).lowerValue =
      primitive.decoded (coordinates.lower index) := rfl

@[simp] theorem family_upperValue
    {slots : Nat}
    (coordinates : FlankCoordinates slots)
    (primitive : RawEndpointPrimitive) (index : Fin slots) :
    ((coordinates.family primitive).entries index).upperValue =
      primitive.decoded (coordinates.upper index) := rfl

end FlankCoordinates

/-- Small non-endpoint portion generated for the one-sided Turing closure. -/
structure UpperPacket where
  upper : UpperTuringCertificate
  slots : Nat
  coordinates : FlankCoordinates slots

namespace UpperPacket

def flank (packet : UpperPacket) (primitive : RawEndpointPrimitive) :
    UpperFlankCertificate packet.upper.input where
  slots := packet.slots
  family := packet.coordinates.family primitive

end UpperPacket

/-- The Turing/scalar/coordinate generator is separate from the 176
independent head shards. -/
abbrev UpperPacketGenerator := Unit → Option UpperPacket

/-- Exact enriched result built by the fixed host finalizer. -/
def resultOfPacket (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) (packet : UpperPacket) : Result where
  headRows := headRows table primitive
  upper := packet.upper
  flank := packet.flank primitive

/-- Canonical enriched generator: fixed head loop plus one small Turing
packet. -/
def generator (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (generatePacket : UpperPacketGenerator) : Generator :=
  fun _ ↦ (generatePacket ()).map (resultOfPacket table primitive)

/-- Typed inversion of the fixed generator. -/
theorem generator_eq_some_iff
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {generatePacket : UpperPacketGenerator} {result : Result} :
    generator table primitive generatePacket () = some result ↔
      ∃ packet, generatePacket () = some packet ∧
        result = resultOfPacket table primitive packet := by
  unfold generator
  cases hpacket : generatePacket () with
  | none => simp
  | some packet => simp [eq_comm]

/-- Pure finite checks needed for one coordinate/Turing packet after its
endpoint values have been materialized from the primitive. -/
def PacketAccepted (primitive : RawEndpointPrimitive)
    (packet : UpperPacket) : Prop :=
  packet.upper.check = true ∧
    PT21SourceScalarDenotation.check packet.upper.input = true ∧
    (packet.flank primitive).check = true ∧
    packet.upper.input.a = (20_000 : ℚ) ∧
    packet.upper.count = ZetaHeadSourceSemantics.sourceCount

instance (primitive : RawEndpointPrimitive) (packet : UpperPacket) :
    Decidable (PacketAccepted primitive packet) := by
  unfold PacketAccepted
  infer_instance

/-- The fixed raw head loop and dependent flank materializer discharge every
layout/equality field of `Result.FiniteAccepted`.  Only literal word checks
and the small Turing packet checks remain. -/
theorem resultOfPacket_finiteAccepted
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive} {packet : UpperPacket}
    (head : HeadChecks table primitive)
    (packetAccepted : PacketAccepted primitive packet) :
    (resultOfPacket table primitive packet).FiniteAccepted table
      primitive.decoded := by
  refine ⟨headRows_length table primitive, head.rowsCanonical,
    decodeRows_headRows head, packetAccepted.1, packetAccepted.2.1,
    packetAccepted.2.2.1, packetAccepted.2.2.2.1,
    packetAccepted.2.2.2.2, ?_⟩
  intro index
  exact ⟨rfl, rfl⟩

/-! ## Raw-primitive causal source package -/

/-- Preferred static package for a concrete endpoint implementation.  The
generator and every retained head/flank interval are now definitionally
constructed from `primitive`'s raw binary64 words.  `finite` is precisely the
shard-local interval-arithmetic theorem still owed by that implementation. -/
structure StaticSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  primitive : RawEndpointPrimitive
  generatePacket : UpperPacketGenerator
  approximation : Approximation
  finite : ShardedEndpointApproximationSourceDenotation table
    primitive.decoded (generator table primitive generatePacket) approximation
  analytic : AnalyticBridge approximation
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace StaticSource

def toApproximationScoped
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : ApproximationScopedStatic table where
  generate := generator table source.primitive source.generatePacket
  primitive := source.primitive.decoded
  approximation := source.approximation
  finite := source.finite
  analytic := source.analytic
  theta := source.theta
  S := source.S
  phase := source.phase
  counting := source.counting

def toSourceScoped
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : SourceScopedStatic table :=
  source.toApproximationScoped.toSourceScoped

/-- Exact source program whose sole dynamic theorem premise is a successful
linked-image execution after the ordinary compiler-chain refinement. -/
def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : StaticSource table) : SourceProgram table expectedCommitment :=
  source.toApproximationScoped.sourceProgram

end StaticSource

end SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

end
