/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadOneSidedTuringAdapter
import SparkInterval.TernaryGoldbach.ZetaHeadOperationalProducerDenotation
import SparkInterval.TernaryGoldbach.ZetaHeadTranscriptSerializerDenotation
import SparkInterval.TernaryGoldbach.ZetaHeadUpperTuringSourceDenotation

/-!
# Finite source adapter for the Platt-head evaluator loop

The operational producer consumes bytes.  An actual numerical source is more
naturally proved in two smaller stages:

1. one pointwise interval primitive encloses its exact source expression at
   every rational ordinate;
2. the host loop evaluates that primitive at the two fixed Q128 endpoints of
   every row and serializes the resulting structured transcript.

This module implements the complete structured host loop and proves its
denotation once.  A concrete CompCert/source refinement therefore only needs
to show that successful evaluator bytes parse as `structuredTranscript`; it
does not need to reprove list layout, endpoint selection, or the 22,491-row
family theorem.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadFiniteEvaluatorAdapter

open SparkInterval.Certificate
open SparkInterval.TernaryGoldbach
open ZetaHeadOperationalProducerDenotation

namespace Serializer

open ZetaHeadTranscriptSerializerDenotation

/-- Source-side row generator.  The expensive numerical loop is left opaque
to Lean; this adapter only serializes whichever fixed-width words it returns. -/
abbrev RawEndpointGenerator :=
  Unit → Option (List RawEndpointValues)

/-- Canonical serializer wrapper around a numerical row generator. -/
def encodedEvaluator (generate : RawEndpointGenerator) : RawEvaluator :=
  fun _ => (generate ()).map encodeArtifact

end Serializer

/-- Exact structured interval primitive implemented by the numerical source. -/
abbrev EndpointPrimitive := ℚ → RatInterval

/-- Pointwise mathematical meaning of that primitive.  For a Riemann--Siegel
implementation `sourceValue` should be `rotatedZetaRe`; its analytic identity
with `hardyZ` is already proved by
`ZetaHeadOperationalProducerDenotation.rotatedZetaAnalyticBridge`. -/
structure EndpointPrimitiveDenotation
    (primitive : EndpointPrimitive) (sourceValue : ℝ → ℝ) : Prop where
  contains : ∀ ordinate : ℚ,
    (primitive ordinate).ContainsReal (sourceValue (ordinate : ℝ))

/-- Minimal finite source theorem actually consumed by the fixed table.  A
concrete evaluator need not prove anything at unrelated rational ordinates. -/
structure EndpointTableDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (sourceValue : ℝ → ℝ) : Prop where
  lower : ∀ index,
    (primitive (table.entries index).toCell.lower).ContainsReal
      (sourceValue ((table.entries index).toCell.lower : ℝ))
  upper : ∀ index,
    (primitive (table.entries index).toCell.upper).ContainsReal
      (sourceValue ((table.entries index).toCell.upper : ℝ))

namespace EndpointPrimitiveDenotation

theorem toTable
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {sourceValue : ℝ → ℝ}
    (denotation : EndpointPrimitiveDenotation primitive sourceValue) :
    EndpointTableDenotation table primitive sourceValue :=
  ⟨fun _ ↦ denotation.contains _, fun _ ↦ denotation.contains _⟩

end EndpointPrimitiveDenotation

/-- Literal host-loop result for one fixed table row. -/
def endpointValuesAt
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : EndpointValues :=
  {
    lowerValue := primitive (table.entries index).toCell.lower
    upperValue := primitive (table.entries index).toCell.upper
  }

/-- Named symbolic list constructor for a finite endpoint loop.  Keeping this
as a generic combinator prevents downstream fixed-campaign proofs from
normalizing a 22,491-element `List.ofFn` merely to expose a structure
projection. -/
def endpointValuesList {count : Nat}
    (values : Fin count → EndpointValues) : List EndpointValues :=
  List.ofFn values

theorem endpointValuesList_eq {count : Nat}
    (values : Fin count → EndpointValues) :
    endpointValuesList values = List.ofFn values := rfl

attribute [irreducible] endpointValuesList

@[simp] theorem endpointValuesList_length {count : Nat}
    (values : Fin count → EndpointValues) :
    (endpointValuesList values).length = count := by
  rw [endpointValuesList_eq]
  simp

/-- Complete structured transcript produced by the finite host loop.  The
large list is a thunk in every theorem below; no proof evaluates its rows. -/
def structuredTranscript
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (countValue : Nat) : Transcript where
  header := {
    magic := transcriptMagic
    version := transcriptVersion
    declaredRows := ZetaHeadSourceSemantics.sourceCount
    declaredHeight := 20_000
    multiplicityCount := countValue
  }
  values := endpointValuesList (endpointValuesAt table primitive)

@[simp] theorem structuredTranscript_values_length
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (countValue : Nat) :
    (structuredTranscript table primitive countValue).values.length =
      ZetaHeadSourceSemantics.sourceCount := by
  simp [structuredTranscript]

theorem structuredTranscript_values_eq
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (countValue : Nat) :
    (structuredTranscript table primitive countValue).values =
      endpointValuesList (endpointValuesAt table primitive) := rfl

theorem endpointFamily_structuredTranscript_entry
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (countValue : Nat)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    (endpointFamily table
      (structuredTranscript table primitive countValue)).entries index =
      {
        lower := (table.entries index).toCell.lower
        upper := (table.entries index).toCell.upper
        lowerValue := primitive (table.entries index).toCell.lower
        upperValue := primitive (table.entries index).toCell.upper
      } := by
  simp only [endpointFamily, structuredTranscript, endpointValuesList_eq]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact index.isLt)]
  simp [endpointValuesAt]

/-- The pointwise primitive theorem automatically denotes the entire finite
host loop at exactly the fixed table endpoints. -/
theorem structuredTranscript_enclosesEndpoints
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {sourceValue : ℝ → ℝ}
    (primitiveDenotation :
      EndpointPrimitiveDenotation primitive sourceValue)
    (countValue : Nat) :
    ∀ index,
      (endpointFamily table
        (structuredTranscript table primitive countValue)).entries index
          |>.EnclosesEndpoints sourceValue := by
  intro index
  rw [endpointFamily_structuredTranscript_entry]
  exact ⟨primitiveDenotation.contains _, primitiveDenotation.contains _⟩

/-- Exact fixed-table form of the host-loop theorem. -/
theorem structuredTranscript_enclosesEndpointsOfTable
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {sourceValue : ℝ → ℝ}
    (primitiveDenotation :
      EndpointTableDenotation table primitive sourceValue)
    (countValue : Nat) :
    ∀ index,
      (endpointFamily table
        (structuredTranscript table primitive countValue)).entries index
          |>.EnclosesEndpoints sourceValue := by
  intro index
  rw [endpointFamily_structuredTranscript_entry]
  exact ⟨primitiveDenotation.lower index,
    primitiveDenotation.upper index⟩

/-- Finite serializer/parser theorem owed by an actual host implementation.
It contains no endpoint or zeta semantics: every successful byte artifact
must parse as the one deterministic structured transcript above. -/
structure ArtifactEncodingDenotation
    (evaluateRaw : RawEvaluator)
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (countValue : Nat) : Prop where
  parsed : ∀ {raw : ByteArray},
    evaluateRaw () = some raw →
    parse raw = some (structuredTranscript table primitive countValue)

/-! ## Proved canonical serializer route -/

/-- The finite relation owed by the numerical row loop before serialization.
It names only the returned raw words and their exact rational decode.  In
particular, it contains no zeta, Hardy-Z, Turing, or receipt proposition. -/
structure GeneratedRowsDenotation
    (generate : Serializer.RawEndpointGenerator)
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) : Prop where
  generated : ∀ {rows :
      List ZetaHeadTranscriptSerializerDenotation.RawEndpointValues},
    generate () = some rows →
      rows.length = ZetaHeadSourceSemantics.sourceCount ∧
      ZetaHeadTranscriptSerializerDenotation.RowsCanonical rows ∧
      ZetaHeadTranscriptSerializerDenotation.decodeRows rows =
        some (structuredTranscript table primitive
          ZetaHeadSourceSemantics.sourceCount).values

namespace GeneratedRowsDenotation

/-- The canonical serializer inverse removes the former free-form
`ArtifactEncodingDenotation` premise. -/
theorem artifactEncodingDenotation
    {generate : Serializer.RawEndpointGenerator}
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive}
    (rowsDenotation : GeneratedRowsDenotation generate table primitive) :
    ArtifactEncodingDenotation (Serializer.encodedEvaluator generate)
      table primitive ZetaHeadSourceSemantics.sourceCount where
  parsed := by
    intro raw hevaluate
    unfold Serializer.encodedEvaluator at hevaluate
    cases hgenerate : generate () with
    | none => simp [hgenerate] at hevaluate
    | some rows =>
        have hraw :
            ZetaHeadTranscriptSerializerDenotation.encodeArtifact rows =
              raw := by
          simpa [hgenerate] using hevaluate
        subst raw
        obtain ⟨hlength, hcanonical, hdecode⟩ :=
          rowsDenotation.generated hgenerate
        have hparse :=
          ZetaHeadTranscriptSerializerDenotation.parse_encodeArtifact
            hlength hcanonical hdecode
        simpa [structuredTranscript,
          ZetaHeadTranscriptSerializerDenotation.canonicalHeader] using hparse

end GeneratedRowsDenotation

namespace ArtifactEncodingDenotation

/-- Host-loop parsing plus pointwise primitive correctness supplies the exact
finite endpoint denotation consumed by the operational producer. -/
theorem finiteEndpointDenotation
    {evaluateRaw : RawEvaluator}
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {sourceValue : ℝ → ℝ}
    {countValue : Nat}
    (encoding : ArtifactEncodingDenotation evaluateRaw table primitive
      countValue)
    (primitiveDenotation :
      EndpointPrimitiveDenotation primitive sourceValue) :
    FiniteEndpointDenotation evaluateRaw table sourceValue where
  endpoints := by
    intro raw transcript hevaluate hparse
    have hcanonical := encoding.parsed hevaluate
    have hsame :
        structuredTranscript table primitive countValue = transcript :=
      Option.some.inj (hcanonical.symm.trans hparse)
    subst transcript
    exact structuredTranscript_enclosesEndpoints primitiveDenotation countValue

/-- Minimal fixed-table variant: only the endpoints the campaign actually
evaluates need a finite source theorem. -/
theorem finiteEndpointDenotationOfTable
    {evaluateRaw : RawEvaluator}
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {sourceValue : ℝ → ℝ}
    {countValue : Nat}
    (encoding : ArtifactEncodingDenotation evaluateRaw table primitive
      countValue)
    (primitiveDenotation :
      EndpointTableDenotation table primitive sourceValue) :
    FiniteEndpointDenotation evaluateRaw table sourceValue where
  endpoints := by
    intro raw transcript hevaluate hparse
    have hcanonical := encoding.parsed hevaluate
    have hsame :
        structuredTranscript table primitive countValue = transcript :=
      Option.some.inj (hcanonical.symm.trans hparse)
    subst transcript
    exact structuredTranscript_enclosesEndpointsOfTable
      primitiveDenotation countValue

/-- The same serializer theorem proves that the parsed count field is exactly
the named source count value. -/
theorem finiteCountDenotation
    {evaluateRaw : RawEvaluator}
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {countValue : Nat}
    (encoding : ArtifactEncodingDenotation evaluateRaw table primitive
      countValue) :
    FiniteCountDenotation evaluateRaw countValue where
  emitted := by
    intro raw transcript hevaluate hparse
    have hcanonical := encoding.parsed hevaluate
    have hsame :
        structuredTranscript table primitive countValue = transcript :=
      Option.some.inj (hcanonical.symm.trans hparse)
    subst transcript
    rfl

end ArtifactEncodingDenotation

/-- Complete static source package in the preferred separated form. -/
structure StructuredEvaluatorSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  evaluateRaw : RawEvaluator
  primitive : EndpointPrimitive
  sourceValue : ℝ → ℝ
  countValue : Nat
  encoding : ArtifactEncodingDenotation evaluateRaw table primitive countValue
  primitiveDenotation : EndpointPrimitiveDenotation primitive sourceValue
  analytic : EndpointAnalyticBridge sourceValue
  turing : TuringCountAnalyticBridge countValue

namespace StructuredEvaluatorSource

def denotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StructuredEvaluatorSource table) :
    RawEvaluatorDenotation source.evaluateRaw table where
  sourceValue := source.sourceValue
  finite := source.encoding.finiteEndpointDenotation
    source.primitiveDenotation
  analytic := source.analytic
  countValue := source.countValue
  finiteCount := source.encoding.finiteCountDenotation
  turing := source.turing

/-- Exact operational source program ready for a compiler/ELF/Phala chain. -/
def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : StructuredEvaluatorSource table) :
    SourceProgram table expectedCommitment :=
  sourceProgramOfRawEvaluator source.evaluateRaw source.denotation

end StructuredEvaluatorSource

/-- Production specialization for an evaluator of the rotated zeta real
part.  The Hardy-Z identity is filled by the proved analytic theorem, so a
caller supplies only the source serializer, pointwise numerical enclosure,
and one-sided Turing upper-count denotations. -/
structure RotatedZetaEvaluatorSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  evaluateRaw : RawEvaluator
  primitive : EndpointPrimitive
  countValue : Nat
  encoding : ArtifactEncodingDenotation evaluateRaw table primitive countValue
  primitiveDenotation :
    EndpointPrimitiveDenotation primitive rotatedZetaRe
  turing : TuringCountAnalyticBridge countValue

namespace RotatedZetaEvaluatorSource

def toStructured
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : RotatedZetaEvaluatorSource table) :
    StructuredEvaluatorSource table where
  evaluateRaw := source.evaluateRaw
  primitive := source.primitive
  sourceValue := rotatedZetaRe
  countValue := source.countValue
  encoding := source.encoding
  primitiveDenotation := source.primitiveDenotation
  analytic := rotatedZetaAnalyticBridge
  turing := source.turing

def denotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : RotatedZetaEvaluatorSource table) :
    RawEvaluatorDenotation source.evaluateRaw table :=
  source.toStructured.denotation

def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : RotatedZetaEvaluatorSource table) :
    SourceProgram table expectedCommitment :=
  source.toStructured.sourceProgram

end RotatedZetaEvaluatorSource

/-! ## Canonically encoded production specialization -/

/-- Preferred source package after the serializer proof in this module.  The
raw evaluator is no longer an arbitrary byte producer: it is definitionally
the canonical encoder around the numerical row generator.  The only finite
numerical theorem is restricted to the 44,982 table endpoints. -/
structure CanonicallyEncodedRotatedZetaSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Serializer.RawEndpointGenerator
  primitive : EndpointPrimitive
  rows : GeneratedRowsDenotation generate table primitive
  primitiveDenotation :
    EndpointTableDenotation table primitive rotatedZetaRe
  turing : TuringCountAnalyticBridge ZetaHeadSourceSemantics.sourceCount

namespace CanonicallyEncodedRotatedZetaSource

def denotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : CanonicallyEncodedRotatedZetaSource table) :
    RawEvaluatorDenotation
      (Serializer.encodedEvaluator source.generate) table where
  sourceValue := rotatedZetaRe
  finite := source.rows.artifactEncodingDenotation
    |>.finiteEndpointDenotationOfTable source.primitiveDenotation
  analytic := rotatedZetaAnalyticBridge
  countValue := ZetaHeadSourceSemantics.sourceCount
  finiteCount := source.rows.artifactEncodingDenotation
    |>.finiteCountDenotation
  turing := source.turing

def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : CanonicallyEncodedRotatedZetaSource table) :
    SourceProgram table expectedCommitment :=
  sourceProgramOfRawEvaluator
    (Serializer.encodedEvaluator source.generate) source.denotation

end CanonicallyEncodedRotatedZetaSource

/-- Same canonical production package, with the one-sided count supplied by
the checked paired-Turing route rather than as an arbitrary inequality. -/
structure CheckedTuringRotatedZetaSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Serializer.RawEndpointGenerator
  primitive : EndpointPrimitive
  rows : GeneratedRowsDenotation generate table primitive
  primitiveDenotation :
    EndpointTableDenotation table primitive rotatedZetaRe
  turing : ZetaHeadOneSidedTuringAdapter.CheckedUpperEvidence
    ZetaHeadSourceSemantics.sourceCount

namespace CheckedTuringRotatedZetaSource

def toCanonical
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : CheckedTuringRotatedZetaSource table) :
    CanonicallyEncodedRotatedZetaSource table where
  generate := source.generate
  primitive := source.primitive
  rows := source.rows
  primitiveDenotation := source.primitiveDenotation
  turing := source.turing.toPositiveCountUpperSourceBridge

def denotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : CheckedTuringRotatedZetaSource table) :
    RawEvaluatorDenotation
      (Serializer.encodedEvaluator source.generate) table :=
  source.toCanonical.denotation

def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : CheckedTuringRotatedZetaSource table) :
    SourceProgram table expectedCommitment :=
  source.toCanonical.sourceProgram

end CheckedTuringRotatedZetaSource

/-- Canonically encoded atom02 source with the emitted count proved from the
direct checked upper-Turing computation.  Unlike
`CheckedTuringRotatedZetaSource`, this interface has no analytic count-bound
field: the bound is derived from scalar replay, the checked right-flank
staircase, and the reusable phase/counting bridges. -/
structure SourceTuringRotatedZetaSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Serializer.RawEndpointGenerator
  primitive : EndpointPrimitive
  rows : GeneratedRowsDenotation generate table primitive
  primitiveDenotation :
    EndpointTableDenotation table primitive rotatedZetaRe
  turing : ZetaHeadUpperTuringSourceDenotation.SourceInputs
    ZetaHeadSourceSemantics.sourceCount

namespace SourceTuringRotatedZetaSource

def toCanonical
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : SourceTuringRotatedZetaSource table) :
    CanonicallyEncodedRotatedZetaSource table where
  generate := source.generate
  primitive := source.primitive
  rows := source.rows
  primitiveDenotation := source.primitiveDenotation
  turing := source.turing.toPositiveCountUpperSourceBridge

def denotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : SourceTuringRotatedZetaSource table) :
    RawEvaluatorDenotation
      (Serializer.encodedEvaluator source.generate) table :=
  source.toCanonical.denotation

def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceTuringRotatedZetaSource table) :
    SourceProgram table expectedCommitment :=
  source.toCanonical.sourceProgram

end SourceTuringRotatedZetaSource

end SparkInterval.TernaryGoldbach.ZetaHeadFiniteEvaluatorAdapter

end
