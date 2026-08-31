/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadCausalEvaluatorDenotation
import SparkInterval.TernaryGoldbach.ZetaHeadFiniteEvaluatorAdapter

/-!
# Enriched causal atom02 evaluator

The original atom02 transcript carries the head rows and one unverified count
integer.  A causal replacement must also compute and check the one-sided
Turing data on `[20000,20021]`.  This module defines that enriched source
interface without enlarging Lean's proof-time computation:

* the generator returns raw head words, a checked upper-Turing packet, and a
  checked touching bracket family for the right flank;
* the wrapper checks every finite equality, scalar formula, flank geometry,
  and staircase weight before serializing the head rows;
* successful generation yields both endpoint enclosures and the actual
  multiplicity-count upper theorem for that exact run; and
* the physical acceptance proposition remains deterministic program byte
  execution, so the existing CompCert/ELF/Phala chain applies unchanged.

The only static numerical theorem is `EndpointPrimitiveDenotation` for the
named endpoint primitive.  It is shared by the 44,982 head endpoints and the
small right flank.  The phase/counting fields are reusable analytic laws, not
run-selected facts.  No receipt or production evaluation occurs here.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadEnrichedEvaluatorDenotation

open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadCausalEvaluatorDenotation
open ZetaHeadFiniteEvaluatorAdapter
open ZetaHeadOperationalProducerDenotation
open ZetaHeadTranscriptSerializerDenotation
open ZetaHeadUpperTuringSourceDenotation

/-- Complete finite result of one enriched numerical generation.  The upper
flank certificate is dependent on the exact Turing input it justifies. -/
structure Result where
  headRows : List RawEndpointValues
  upper : UpperTuringCertificate
  flank : UpperFlankCertificate upper.input

namespace Result

/-- Every finite relation checked before the source may return success.  The
endpoint equalities bind both the head transcript and right flank to the same
named primitive. -/
def FiniteAccepted
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (result : Result) : Prop :=
  result.headRows.length = ZetaHeadSourceSemantics.sourceCount ∧
    RowsCanonical result.headRows ∧
    decodeRows result.headRows =
      some (structuredTranscript table primitive
        ZetaHeadSourceSemantics.sourceCount).values ∧
    result.upper.check = true ∧
    PT21SourceScalarDenotation.check result.upper.input = true ∧
    result.flank.check = true ∧
    result.upper.input.a = (20_000 : ℚ) ∧
    result.upper.count = ZetaHeadSourceSemantics.sourceCount ∧
    ∀ index,
      (result.flank.family.entries index).lowerValue =
          primitive (result.flank.family.entries index).lower ∧
        (result.flank.family.entries index).upperValue =
          primitive (result.flank.family.entries index).upper

instance (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (result : Result) :
    Decidable (result.FiniteAccepted table primitive) := by
  unfold FiniteAccepted RowsCanonical
  infer_instance

/-- Executable enriched-result checker.  Large loops run only in the compiled
program, never by reduction in the proofs below. -/
def check (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (result : Result) : Bool :=
  decide (result.FiniteAccepted table primitive)

@[simp] theorem check_eq_true
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {result : Result} :
    result.check table primitive = true ↔
      result.FiniteAccepted table primitive := by
  simp [check]

/-- The finite flank-to-primitive binding plus the one universal primitive
theorem supplies genuine Hardy-Z endpoint meaning. -/
theorem flankEndpointDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {result : Result}
    (accepted : result.FiniteAccepted table primitive)
    (primitiveDenotation :
      EndpointPrimitiveDenotation primitive rotatedZetaRe) :
    result.flank.EndpointDenotation := by
  constructor
  intro index
  rw [RationalBracket.EnclosesEndpoints,
    ← ZetaHeadOperationalProducerDenotation.rotatedZetaRe_eq_hardyZ]
  rw [accepted.2.2.2.2.2.2.2.2 index |>.1,
    accepted.2.2.2.2.2.2.2.2 index |>.2]
  exact ⟨primitiveDenotation.contains _, primitiveDenotation.contains _⟩

/-- Minimal endpoint meaning of one accepted enriched result.  It is scoped
to the fixed head table and this result's finite right flank. -/
structure EndpointDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (result : Result) : Prop where
  head : EndpointTableDenotation table primitive rotatedZetaRe
  flank : result.flank.EndpointDenotation

end Result

/-- Expensive enriched row/Turing generator. -/
abbrev Generator := Unit → Option Result

/-- Universal finite denotation owed by the concrete generator source.  It is
quantified over every accepted generator output, so an individual signed run
cannot choose its mathematical interpretation.  Unlike the older primitive
interface it makes no assertion at unused rational ordinates. -/
structure EndpointSourceDenotation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator) : Prop where
  produced : ∀ {result : Result},
    generate () = some result →
    result.FiniteAccepted table primitive →
    result.EndpointDenotation table primitive

/-- Fail-closed evaluator used by the operational source program.  Turing
data need not be repeated in the retained head artifact: it is checked in the
same compiled execution before the canonical head bytes are returned. -/
def evaluateRaw
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator) : RawEvaluator :=
  fun _ ↦
    match generate () with
    | none => none
    | some result =>
        if result.check table primitive then
          some (encodeArtifact result.headRows)
        else none

/-- Typed inversion of one successful enriched generation. -/
structure SuccessfulOutput
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : EndpointPrimitive) (generate : Generator)
    (raw : ByteArray) : Type where
  result : Result
  generated : generate () = some result
  accepted : result.FiniteAccepted table primitive
  raw_eq : raw = encodeArtifact result.headRows

def successfulOutputOfEvaluate
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {generate : Generator}
    {raw : ByteArray}
    (hevaluate : evaluateRaw table primitive generate () = some raw) :
    SuccessfulOutput table primitive generate raw := by
  unfold evaluateRaw at hevaluate
  cases hgenerate : generate () with
  | none => simp [hgenerate] at hevaluate
  | some result =>
      by_cases hcheck : result.check table primitive = true
      · have hraw : encodeArtifact result.headRows = raw := by
          simpa [hgenerate, hcheck] using hevaluate
        exact ⟨result, hgenerate, Result.check_eq_true.mp hcheck, hraw.symm⟩
      · simp [hgenerate, hcheck] at hevaluate

namespace SuccessfulOutput

/-- Canonical serializer recovery for the exact successful result. -/
theorem parsed
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : EndpointPrimitive} {generate : Generator}
    {raw : ByteArray}
    (output : SuccessfulOutput table primitive generate raw) :
    parse raw = some (structuredTranscript table primitive
      ZetaHeadSourceSemantics.sourceCount) := by
  rw [output.raw_eq]
  have hparse := parse_encodeArtifact output.accepted.1
    output.accepted.2.1 output.accepted.2.2.1
  simpa [structuredTranscript, canonicalHeader] using hparse

end SuccessfulOutput

/-- Universal static source package.  It contains no successful run and no
count theorem: the count bridge is constructed only after a particular
enriched result has passed `Result.check`. -/
structure StaticSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Generator
  primitive : EndpointPrimitive
  primitiveDenotation :
    EndpointPrimitiveDenotation primitive rotatedZetaRe
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace StaticSource

/-- Restrict a globally verified primitive theorem to the actual successful
generator outputs. -/
theorem endpointSourceDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) :
    EndpointSourceDenotation table source.primitive source.generate where
  produced := by
    intro result _generated accepted
    exact {
      head := source.primitiveDenotation.toTable
      flank := result.flankEndpointDenotation accepted
        source.primitiveDenotation
    }

def rawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : RawEvaluator :=
  evaluateRaw table source.primitive source.generate

def causalDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) :
    CausalRawEvaluatorDenotation source.rawEvaluator table where
  sourceValue := rotatedZetaRe
  finite := {
    endpoints := by
      intro raw transcript hevaluate hparse
      let output := successfulOutputOfEvaluate hevaluate
      have hcanonical := output.parsed
      have hsame :
          structuredTranscript table source.primitive
              ZetaHeadSourceSemantics.sourceCount = transcript :=
        Option.some.inj (hcanonical.symm.trans hparse)
      subst transcript
      exact structuredTranscript_enclosesEndpoints
        source.primitiveDenotation ZetaHeadSourceSemantics.sourceCount
  }
  analytic := rotatedZetaAnalyticBridge
  count := by
    intro raw transcript hevaluate hparse
    let output := successfulOutputOfEvaluate hevaluate
    have hcanonical := output.parsed
    have hsame :
        structuredTranscript table source.primitive
            ZetaHeadSourceSemantics.sourceCount = transcript :=
      Option.some.inj (hcanonical.symm.trans hparse)
    subst transcript
    let inputs : ZetaHeadUpperTuringSourceDenotation.SourceInputs
        ZetaHeadSourceSemantics.sourceCount := {
      certificate := output.result.upper
      certificateChecked := output.accepted.2.2.2.1
      scalarChecked := output.accepted.2.2.2.2.1
      flank := output.result.flank
      flankChecked := output.accepted.2.2.2.2.2.1
      flankEndpoints := output.result.flankEndpointDenotation
        output.accepted source.primitiveDenotation
      theta := source.theta
      S := source.S
      phase := source.phase
      counting := source.counting
      upperHeight := by
        rw [output.accepted.2.2.2.2.2.2.1]
        rfl
      emittedCount := output.accepted.2.2.2.2.2.2.2.1
    }
    exact inputs.toPositiveCountUpperSourceBridge

/-- Exact operational source program.  Once this static structure has been
inhabited from the verified primitive implementation, its sole remaining
dynamic premise is the ordinary signed CompCert/ELF run. -/
def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : StaticSource table) : SourceProgram table expectedCommitment :=
  sourceProgramOfCausalRawEvaluator source.rawEvaluator
    source.causalDenotation

end StaticSource

/-! ## Preferred source-scoped endpoint interface -/

/-- Preferred static package for CompCert refinement.  Endpoint correctness
is required only for successful checked outputs of this exact generator,
rather than pointwise over all rationals. -/
structure SourceScopedStatic
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  generate : Generator
  primitive : EndpointPrimitive
  endpoints : EndpointSourceDenotation table primitive generate
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace SourceScopedStatic

def rawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : SourceScopedStatic table) : RawEvaluator :=
  evaluateRaw table source.primitive source.generate

def causalDenotation
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : SourceScopedStatic table) :
    CausalRawEvaluatorDenotation source.rawEvaluator table where
  sourceValue := rotatedZetaRe
  finite := {
    endpoints := by
      intro raw transcript hevaluate hparse
      let output := successfulOutputOfEvaluate hevaluate
      have hcanonical := output.parsed
      have hsame :
          structuredTranscript table source.primitive
              ZetaHeadSourceSemantics.sourceCount = transcript :=
        Option.some.inj (hcanonical.symm.trans hparse)
      subst transcript
      exact structuredTranscript_enclosesEndpointsOfTable
        (source.endpoints.produced output.generated output.accepted).head
        ZetaHeadSourceSemantics.sourceCount
  }
  analytic := rotatedZetaAnalyticBridge
  count := by
    intro raw transcript hevaluate hparse
    let output := successfulOutputOfEvaluate hevaluate
    have hcanonical := output.parsed
    have hsame :
        structuredTranscript table source.primitive
            ZetaHeadSourceSemantics.sourceCount = transcript :=
      Option.some.inj (hcanonical.symm.trans hparse)
    subst transcript
    have endpointMeaning :=
      source.endpoints.produced output.generated output.accepted
    let inputs : ZetaHeadUpperTuringSourceDenotation.SourceInputs
        ZetaHeadSourceSemantics.sourceCount := {
      certificate := output.result.upper
      certificateChecked := output.accepted.2.2.2.1
      scalarChecked := output.accepted.2.2.2.2.1
      flank := output.result.flank
      flankChecked := output.accepted.2.2.2.2.2.1
      flankEndpoints := endpointMeaning.flank
      theta := source.theta
      S := source.S
      phase := source.phase
      counting := source.counting
      upperHeight := by
        rw [output.accepted.2.2.2.2.2.2.1]
        rfl
      emittedCount := output.accepted.2.2.2.2.2.2.2.1
    }
    exact inputs.toPositiveCountUpperSourceBridge

def sourceProgram
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceScopedStatic table) :
    SourceProgram table expectedCommitment :=
  sourceProgramOfCausalRawEvaluator source.rawEvaluator
    source.causalDenotation

/-! ### Exact CompCert/ELF handoff for the enriched source -/

/-- Compiler-chain proposition specialized to this exact enriched evaluator.
It remains entirely computation-shaped: linked-image, CompCert assembly, and
Clight behaviors refine the four-event finite source relation. -/
abbrev CompilerChain
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceScopedStatic table)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop :=
  @CompCertChain table expectedCommitment source.rawEvaluator
    linkedImageBehavior compCertAsmBehavior clightBehavior

/-- A successful canonical linked-image execution crosses the proved
CompCert chain and yields the exact checked head evidence.  Once `source` and
the compiler refinement are proved statically, the only premise here is the
physical linked-image behavior. -/
def checkedEvidence_of_linkedImage
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceScopedStatic table)
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : CompilerChain (expectedCommitment := expectedCommitment) source
      linkedImageBehavior compCertAsmBehavior clightBehavior)
    (run : linkedImageBehavior
      ZetaHeadCompactChecker.canonicalInputBytes
      ZetaHeadCompactChecker.canonicalResultBytes) :
    ZetaHeadSourceSemantics.CheckedQ128HeadEvidence table
      expectedCommitment := by
  apply source.sourceProgram.checkedEvidence_of_run
  exact chain.linkedImage_refines_program run

/-- Signature-facing theorem: the same successful linked-image behavior
produces the literal table's multiplicity-preserving source claim. -/
theorem sourceClaim_of_linkedImage
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceScopedStatic table)
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : CompilerChain (expectedCommitment := expectedCommitment) source
      linkedImageBehavior compCertAsmBehavior clightBehavior)
    (run : linkedImageBehavior
      ZetaHeadCompactChecker.canonicalInputBytes
      ZetaHeadCompactChecker.canonicalResultBytes) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  ZetaHeadSourceSemantics.q128SourceClaim_of_checked_evidence
    (source.checkedEvidence_of_linkedImage chain run)

end SourceScopedStatic

end SparkInterval.TernaryGoldbach.ZetaHeadEnrichedEvaluatorDenotation

end
