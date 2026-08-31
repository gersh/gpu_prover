/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.DeterministicProgramStaticCPUCertificate
import SparkInterval.Zeta.PT21EndpointApproximationDenotation
import SparkInterval.Zeta.PT21OperationalRequestWire
import SparkInterval.Zeta.PT21ShardArtifactFinalizer

/-!
# Causal source denotation for an operational PT21 shard producer

The semantic shard finalizer accepts an archive supplied as input.  That is a
useful certificate checker, but by itself it cannot prove where the endpoint
intervals came from.  This module gives the production computation the right
causal shape: a deterministic program receives a canonical shard request and
*returns* the checked semantic archive.

`SourceProgram.produced` is the one universal theorem to prove about the
actual evaluator source.  It says every successful output parses as the
requested valid shard and its endpoint intervals enclose the exact rotated
zeta value.  Scalar packet meaning is absent from this field because the
shard validity proof already contains executable replay of the literal PT21
scalar formulas.

The native-checker relation below is exactly the deterministic program's byte
behavior.  Thus a future attestation may assert only a concrete input/output
execution of that fixed program; it cannot select a mathematical proposition.
No receipt or production computation is run here.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21OperationalProducerDenotation

open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.X86ELF
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open PT21ShardArtifactFinalizer

/-- Typed meaning of one archive returned by the operational producer. -/
structure ProducedShard (request : Request) (archiveBytes : ByteArray) : Type where
  shard : ShardArtifact
  parsed : parse archiveBytes = some shard
  valid : shard.IsValid
  requested : shard.shard = request.shard
  endpoints : EndpointEvaluatorDenotation shard

/-- Exact source program plus its universal output denotation.

An inhabitant must be proved from the actual evaluator/checker source code.
The theorem is universal over requests and outputs, so neither an enclave
signature nor one chosen archive can manufacture it. -/
structure SourceProgram : Type where
  program : Program
  produced : ∀ {inputBytes outputBytes : ByteArray} {request : Request},
    parseRequest inputBytes = some request →
    program.successBehavior inputBytes outputBytes →
    ProducedShard request outputBytes

/-! ## Canonical executable evaluator shape -/

/-- Turn a pure, potentially expensive shard evaluator into the exact total
byte program compiled for deployment.  Lean does not evaluate `evaluate` in
any theorem below; CompCert/Phala executes its implementation. -/
def evaluatorProgram (contractId : String)
    (evaluate : Request → Option ByteArray) : Program where
  contractId := contractId
  run := fun inputBytes =>
    match parseRequest inputBytes with
    | none => .rejected 1
    | some request =>
        match evaluate request with
        | none => .rejected 2
        | some outputBytes => .returned outputBytes

/-- Denotation theorem owed by the actual pure evaluator implementation. -/
structure EvaluatorDenotation
    (evaluate : Request → Option ByteArray) : Type where
  produced : ∀ {request : Request} {outputBytes : ByteArray},
    evaluate request = some outputBytes →
    ProducedShard request outputBytes

/-! ## Fail-closed wrapper around the expensive endpoint evaluator

The expensive implementation should only construct candidate archive bytes.
All structural, scalar, ordering, and request-index checks can be imposed by a
fixed wrapper whose denotation is proved here once.  Consequently the only
semantic obligation left on the raw evaluator is the genuine endpoint
enclosure theorem; it does not get to assume that its JSON parsed, that scalar
packets were correct, or that it returned the requested shard. -/

/-- Streaming acceptance for one requested shard.  The header comparison is
constant-memory and `streamCheckBytes` retains only one bounded block frame at
a time. -/
def outputCheck (request : Request) (outputBytes : ByteArray) : Bool :=
  match parseHeader outputBytes with
  | none => false
  | some header =>
      decide (header.shard = request.shard) && streamCheckBytes outputBytes

/-- Successful operational output checking produces the exact typed shard
facts needed downstream.  The list-valued parse appears only in the theorem;
the executable check is the tail-recursive streaming pass. -/
structure CheckedOutput (request : Request) (outputBytes : ByteArray) : Type where
  shard : ShardArtifact
  parsed : parse outputBytes = some shard
  valid : shard.IsValid
  requested : shard.shard = request.shard

def outputCheck_sound {request : Request} {outputBytes : ByteArray}
    (hcheck : outputCheck request outputBytes = true) :
    CheckedOutput request outputBytes := by
  unfold outputCheck at hcheck
  cases hheader : parseHeader outputBytes with
  | none => simp [hheader] at hcheck
  | some header =>
      simp only [hheader, Bool.and_eq_true] at hcheck
      let validation := streamCheckBytes_sound hcheck.2
      let shard := Classical.choose validation
      have hvalidated := Classical.choose_spec validation
      have hparse : parse outputBytes = some shard := hvalidated.1
      have hvalid : shard.IsValid := hvalidated.2
      exact {
        shard := shard
        parsed := hparse
        valid := hvalid
        requested :=
          (shard_eq_of_parseHeader_parse hheader hparse).trans
            (of_decide_eq_true hcheck.1)
      }

/-- Raw expensive evaluator followed by the fixed streaming checker.  Lean
never reduces `evaluateRaw` in the proofs below; its implementation runs only
in the compiled computation. -/
def checkedEvaluator (evaluateRaw : Request → Option ByteArray) :
    Request → Option ByteArray := fun request =>
  match evaluateRaw request with
  | none => none
  | some outputBytes =>
      if outputCheck request outputBytes then some outputBytes else none

/-- Small relational specification presented to a Clight/CompCert proof of
the host evaluator.  The expensive function is named but never reduced: a
successful source execution must have parsed one canonical request, obtained
the returned bytes from that exact raw evaluator, and passed the fixed
streaming output checker. -/
def RawSuccessfulEvaluation
    (evaluateRaw : Request → Option ByteArray)
    (inputBytes outputBytes : ByteArray) : Prop :=
  ∃ request : Request,
    parseRequest inputBytes = some request ∧
      evaluateRaw request = some outputBytes ∧
      outputCheck request outputBytes = true

/-- Exact source behavior of the checked evaluator.  This theorem is the
memory-bounded CompCert handoff: compiler verification targets three simple
source events rather than unfolding the mathematical denotation or executing
a production shard in Lean. -/
theorem evaluatorProgram_successBehavior_iff
    (contractId : String) (evaluateRaw : Request → Option ByteArray)
    (inputBytes outputBytes : ByteArray) :
    (evaluatorProgram contractId (checkedEvaluator evaluateRaw)).successBehavior
        inputBytes outputBytes ↔
      RawSuccessfulEvaluation evaluateRaw inputBytes outputBytes := by
  constructor
  · intro hreturned
    simp only [Program.successBehavior, evaluatorProgram] at hreturned
    cases hrequest : parseRequest inputBytes with
    | none => simp [hrequest] at hreturned
    | some request =>
        simp only [hrequest] at hreturned
        cases hraw : evaluateRaw request with
        | none => simp [checkedEvaluator, hraw] at hreturned
        | some candidate =>
            by_cases hcheck : outputCheck request candidate
            · have hreturned' :
                  Outcome.returned candidate = Outcome.returned outputBytes := by
                simpa [checkedEvaluator, hraw, hcheck] using hreturned
              have hsame : candidate = outputBytes :=
                Outcome.returned.inj hreturned'
              subst candidate
              exact ⟨request, hrequest, hraw, hcheck⟩
            · simp [checkedEvaluator, hraw, hcheck] at hreturned
  · rintro ⟨request, hrequest, hraw, hcheck⟩
    simp only [Program.successBehavior, evaluatorProgram, hrequest]
    simp [checkedEvaluator, hraw, hcheck]

/-- Complete endpoint denotation expected by the fail-closed wrapper.

Everything in this proposition is universal over evaluator outputs.  Its
conclusion is only that the endpoint intervals contain the actual rotated
zeta values.  Parsing, block geometry, scalar replay, shard ordering, and the
requested index are intentionally absent: the proved wrapper supplies them.

`RawFiniteEndpointDenotation` and `EndpointAnalyticBridge` below split this
interface further into the program-arithmetic theorem and the genuinely
analytic source-expression identity. -/
structure RawEndpointDenotation
    (evaluateRaw : Request → Option ByteArray) : Type where
  endpoints : ∀ {request : Request} {outputBytes : ByteArray}
      {shard : ShardArtifact},
    evaluateRaw request = some outputBytes →
    parse outputBytes = some shard →
    shard.IsValid → EndpointEvaluatorDenotation shard

/-- Finite/program-side theorem for a named exact source evaluator.  This is
the statement to prove from the evaluator implementation and its CompCert
denotation: emitted endpoint intervals contain `sourceValue`.  It mentions no
zeta identity or Turing theorem. -/
structure RawFiniteEndpointDenotation
    (evaluateRaw : Request → Option ByteArray)
    (sourceValue : ℝ → ℝ) : Type where
  endpoints : ∀ {request : Request} {outputBytes : ByteArray}
      {shard : ShardArtifact},
    evaluateRaw request = some outputBytes →
    parse outputBytes = some shard →
    shard.IsValid →
      ∀ artifact ∈ shard.artifacts,
        artifact.EndpointRealization sourceValue

/-- Finite/program-side theorem in the source's natural approximation-ball
form.  Unlike `RawFiniteEndpointDenotation`, it does not force an analytic
Riemann--Siegel or interpolation remainder into the compiler theorem. -/
structure RawApproximateEndpointDenotation
    (evaluateRaw : Request → Option ByteArray)
    (approximation : PT21EndpointApproximationDenotation.Approximation) :
    Type where
  endpoints : ∀ {request : Request} {outputBytes : ByteArray}
      {shard : ShardArtifact},
    evaluateRaw request = some outputBytes →
    parse outputBytes = some shard →
    shard.IsValid →
      ∀ artifact ∈ shard.artifacts,
        PT21EndpointApproximationDenotation.ApproximationRealization artifact
          approximation

/-- Genuinely analytic identity for the exact expression implemented by the
raw evaluator.  For the production Riemann--Siegel source this is where the
remainder theorem and branch convention belong; compiler correctness and
interval arithmetic do not belong here. -/
structure EndpointAnalyticBridge (sourceValue : ℝ → ℝ) : Prop where
  eq_rotatedZeta : sourceValue =
    PT21BlockAnalyticDenotation.rotatedZetaRe

/-- Program arithmetic plus the single analytic source identity supply the
complete rotated-zeta endpoint denotation. -/
def RawFiniteEndpointDenotation.toRawEndpointDenotation
    {evaluateRaw : Request → Option ByteArray} {sourceValue : ℝ → ℝ}
    (finite : RawFiniteEndpointDenotation evaluateRaw sourceValue)
    (analytic : EndpointAnalyticBridge sourceValue) :
    RawEndpointDenotation evaluateRaw where
  endpoints := by
    intro request outputBytes shard hraw hparse hvalid
    exact {
      block := fun artifact hartifact => by
        rw [← analytic.eq_rotatedZeta]
        exact finite.endpoints hraw hparse hvalid artifact hartifact
    }

/-- Preferred production composition: exact finite source arithmetic remains
in the evaluator/CompCert theorem and only the pointwise analytic remainder
is supplied by the Hardy--Z bridge. -/
def RawApproximateEndpointDenotation.toRawEndpointDenotation
    {evaluateRaw : Request → Option ByteArray}
    {approximation : PT21EndpointApproximationDenotation.Approximation}
    (finite : RawApproximateEndpointDenotation evaluateRaw approximation)
    (analytic :
      PT21EndpointApproximationDenotation.AnalyticBridge approximation) :
    RawEndpointDenotation evaluateRaw where
  endpoints := by
    intro request outputBytes shard hraw hparse hvalid
    exact {
      block := fun artifact hartifact =>
        (finite.endpoints hraw hparse hvalid artifact hartifact).toEndpointRealization
          analytic
    }

/-- The fail-closed wrapper turns the raw evaluator's endpoint-only theorem
into the complete operational evaluator denotation. -/
def checkedEvaluatorDenotation
    {evaluateRaw : Request → Option ByteArray}
    (raw : RawEndpointDenotation evaluateRaw) :
    EvaluatorDenotation (checkedEvaluator evaluateRaw) where
  produced := by
    intro request outputBytes hreturned
    cases hraw : evaluateRaw request with
    | none => simp [checkedEvaluator, hraw] at hreturned
    | some candidate =>
        have hreturned' :
            (if outputCheck request candidate then some candidate else none) =
              some outputBytes := by
          simpa only [checkedEvaluator, hraw] using hreturned
        by_cases hcheck : outputCheck request candidate
        · rw [if_pos hcheck] at hreturned'
          have hsame : candidate = outputBytes := Option.some.inj hreturned'
          subst candidate
          let checked := outputCheck_sound hcheck
          exact {
            shard := checked.shard
            parsed := checked.parsed
            valid := checked.valid
            requested := checked.requested
            endpoints := raw.endpoints hraw checked.parsed checked.valid
          }
        · rw [if_neg hcheck] at hreturned'
          contradiction

/-- Package an exact evaluator function and its symbolic denotation as the
universal operational source program. -/
def sourceProgramOfEvaluator (contractId : String)
    (evaluate : Request → Option ByteArray)
    (denotation : EvaluatorDenotation evaluate) : SourceProgram where
  program := evaluatorProgram contractId evaluate
  produced := by
    intro inputBytes outputBytes request hrequest hreturned
    simp only [Program.successBehavior, evaluatorProgram] at hreturned
    simp only [hrequest] at hreturned
    cases hevaluate : evaluate request with
    | none =>
        simp only [hevaluate] at hreturned
        cases hreturned
    | some archiveBytes =>
        simp only [hevaluate] at hreturned
        have houtput : archiveBytes = outputBytes := by
          exact Outcome.returned.inj hreturned
        subst archiveBytes
        exact denotation.produced hevaluate

/-- Ready-to-compile operational source program for a raw evaluator.  The
only theorem parameter is `RawEndpointDenotation`; all other successful-run
meaning follows from executable checking. -/
def sourceProgramOfRawEvaluator (contractId : String)
    (evaluateRaw : Request → Option ByteArray)
    (denotation : RawEndpointDenotation evaluateRaw) : SourceProgram :=
  sourceProgramOfEvaluator contractId (checkedEvaluator evaluateRaw)
    (checkedEvaluatorDenotation denotation)

/-- Complete reusable source package in the production approximation form.

The evaluator implementation and its finite denotation are static program
objects.  The analytic bridge is likewise universal over ordinates.  A
physical run of the resulting program therefore supplies only input/output
bytes; it cannot choose either theorem. -/
structure ApproximateEvaluatorSource : Type where
  contractId : String
  evaluateRaw : Request → Option ByteArray
  approximation : PT21EndpointApproximationDenotation.Approximation
  finite : RawApproximateEndpointDenotation evaluateRaw approximation
  analytic : PT21EndpointApproximationDenotation.AnalyticBridge approximation

namespace ApproximateEvaluatorSource

/-- The fail-closed checked evaluator denotation obtained without evaluating
the heavy source function in Lean. -/
def evaluatorDenotation (source : ApproximateEvaluatorSource) :
    EvaluatorDenotation (checkedEvaluator source.evaluateRaw) :=
  checkedEvaluatorDenotation
    (source.finite.toRawEndpointDenotation source.analytic)

/-- Exact deterministic source program to compile.  All parser, scalar,
ordering, approximation-ball, and analytic-remainder meaning is already
attached before any CompCert chain or run signature is introduced. -/
def sourceProgram (source : ApproximateEvaluatorSource) : SourceProgram :=
  sourceProgramOfEvaluator source.contractId
    (checkedEvaluator source.evaluateRaw) source.evaluatorDenotation

end ApproximateEvaluatorSource

namespace SourceProgram

/-- A successful return on the canonical request bytes has the exact typed
request/output meaning.  No caller supplies a parser witness or shard-index
equality: both are discharged by `PT21OperationalRequestWire`. -/
def produced_of_canonicalRequest
    (source : SourceProgram)
    {i : Fin PT21Ladder.sourceShardCount} {outputBytes : ByteArray}
    (returned : source.program.run (canonicalRequestBytes i) =
      .returned outputBytes) :
    ProducedShard (requestForShard i) outputBytes :=
  source.produced (parseRequest_canonicalRequestBytes i) returned

/-- Computation-only checker relation used by the architecture/attestation
layer.  It is definitionally the exact deterministic byte behavior. -/
def nativeChecker (source : SourceProgram) : NativeCheckerSemantics where
  checkerId := source.program.contractId
  accepts := source.program.successBehavior

theorem refinesNativeChecker (source : SourceProgram) :
    RefinesNativeChecker source.program source.nativeChecker where
  contractId := rfl
  successful := fun returned => returned

def certificate (source : SourceProgram) :
    Certificate source.nativeChecker :=
  ⟨source.program, source.refinesNativeChecker⟩

/-- Static ELF/ISA/assembler/compiler carrier pinned to this exact producer
program rather than to the archive-only finalizer. -/
abbrev StaticCPUCertificate
    (source : SourceProgram)
    (invocation : RegisteredArchitectureInvocation)
    (reviewed : ReviewedArchitectureRun invocation) : Type 1 :=
  SparkInterval.Execution.Architecture.DeterministicProgramStaticCPUCertificate.Certificate
    invocation reviewed source.nativeChecker source.certificate

theorem staticCPUArchitectureRefinement
    {source : SourceProgram}
    {invocation : RegisteredArchitectureInvocation}
    {reviewed : ReviewedArchitectureRun invocation}
    (compiled : source.StaticCPUCertificate invocation reviewed) :
    ArchitectureRefinesNativeChecker
      registeredSHA256MeasurementScheme reviewed.machine source.nativeChecker
      reviewed.executableArtifact reviewed.compactPins.entryPoint :=
  compiled.architectureRefinement

end SourceProgram

/-! ## Explicit Clight/CompCert/linked-image route -/

abbrev IOBehavior := SparkInterval.Execution.Architecture.X86ELF.IOBehavior
abbrev BehaviorRefines :=
  SparkInterval.Execution.Architecture.X86ELF.BehaviorRefines

/-- Universal compiler chain for the operational producer.  Each arrow is
execution behavior toward the exact Lean source program; there is no
receipt-selected semantic proposition in this structure. -/
structure CompCertChain (source : SourceProgram)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToLean :
    BehaviorRefines clightBehavior source.program.successBehavior

namespace CompCertChain

theorem linkedImage_refines_source
    {source : SourceProgram}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : CompCertChain source linkedImageBehavior compCertAsmBehavior
      clightBehavior) :
    BehaviorRefines linkedImageBehavior source.program.successBehavior := by
  intro inputBytes outputBytes returned
  exact chain.clightToLean (chain.compCert (chain.assemblerLinker returned))

end CompCertChain

/-! ## Exact machine/compiler-chain adapter -/

/-- Full exact-machine refinement for one operational source program.

Unlike the three abstract arrows in `CompCertChain`, this package begins at
an exact measured executable and formal CPU trace through
`PureEntryRefinementChain`.  Its final neutral contract is definitionally the
native checker of this exact `SourceProgram`, hence the program's literal
successful byte behavior. -/
structure MachineCompCertChain
    (source : SourceProgram)
    (scheme : MeasurementScheme)
    (model : PureEntryModel)
    (executable : MeasuredBlob)
    (entryPoint : String) : Type 1 where
  chain : PureEntryRefinementChain scheme model source.nativeChecker
    executable entryPoint

namespace MachineCompCertChain

/-- Forget only the exact ELF/ISA prefix, retaining the same linked-image,
Asm, and Clight behaviors as the generic source compiler chain. -/
theorem toCompCertChain
    {source : SourceProgram}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompCertChain source scheme model executable entryPoint) :
    CompCertChain source machine.chain.linkedImageBehavior
      machine.chain.compCertAsmBehavior machine.chain.clightBehavior where
  assemblerLinker := machine.chain.assemblerLinker
  compCert := machine.chain.compCert
  clightToLean := machine.chain.vstAndNeutralContract

/-- Exact ELF loading and every formal ISA trace reach the operational
source program's successful byte behavior. -/
theorem elfISA_refines_source
    {source : SourceProgram}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompCertChain source scheme model executable entryPoint) :
    ELFISARefinesLinkedBehavior scheme model executable entryPoint
      machine.chain.linkedImageBehavior :=
  machine.chain.elfAndISA

end MachineCompCertChain

/-- Compiler chain whose source-facing obligation is the explicit finite
three-event relation rather than an opaque mathematical postcondition.  This
is the preferred adapter for `ApproximateEvaluatorSource`: Clight proves only
that it parsed the request, ran the named heavy evaluator, and accepted the
fixed streaming check. -/
structure ApproximateCompCertChain (source : ApproximateEvaluatorSource)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToFiniteRelation :
    BehaviorRefines clightBehavior
      (RawSuccessfulEvaluation source.evaluateRaw)

namespace ApproximateCompCertChain

/-- The explicit source-relation compiler chain is exactly strong enough to
construct the generic operational `CompCertChain`. -/
theorem toCompCertChain
    {source : ApproximateEvaluatorSource}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : ApproximateCompCertChain source linkedImageBehavior
      compCertAsmBehavior clightBehavior) :
    CompCertChain source.sourceProgram linkedImageBehavior
      compCertAsmBehavior clightBehavior where
  assemblerLinker := chain.assemblerLinker
  compCert := chain.compCert
  clightToLean := by
    intro inputBytes outputBytes returned
    change
      (evaluatorProgram source.contractId
        (checkedEvaluator source.evaluateRaw)).successBehavior
          inputBytes outputBytes
    exact (evaluatorProgram_successBehavior_iff source.contractId
      source.evaluateRaw inputBytes outputBytes).2
        (chain.clightToFiniteRelation returned)

/-- Linked-image execution reaches the fully denoted source program without
placing endpoint or Hardy-Z propositions in the compiler theorem. -/
theorem linkedImage_refines_source
    {source : ApproximateEvaluatorSource}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : ApproximateCompCertChain source linkedImageBehavior
      compCertAsmBehavior clightBehavior) :
    BehaviorRefines linkedImageBehavior
      source.sourceProgram.program.successBehavior :=
  chain.toCompCertChain.linkedImage_refines_source

end ApproximateCompCertChain

/-- One physical run of an operational producer for canonical shard `i`.
Only the byte execution and the finite request parse vary per run. -/
structure Run (i : Fin PT21Ladder.sourceShardCount)
    (source : SourceProgram) : Type where
  inputBytes : ByteArray
  outputBytes : ByteArray
  request : Request
  parsedRequest : parseRequest inputBytes = some request
  requestIndex : request.shard = i.val
  returned : source.program.run inputBytes = .returned outputBytes

/-- One concrete linked-image execution with the universal Clight/CompCert
chain kept separate from the source denotation theorem. -/
structure CompiledRun (i : Fin PT21Ladder.sourceShardCount)
    (source : SourceProgram)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Type where
  chain : CompCertChain source linkedImageBehavior compCertAsmBehavior
    clightBehavior
  inputBytes : ByteArray
  outputBytes : ByteArray
  request : Request
  parsedRequest : parseRequest inputBytes = some request
  requestIndex : request.shard = i.val
  returned : linkedImageBehavior inputBytes outputBytes

/-- Native-checker acceptance is the exact source-program byte return, so a
compact architecture/attestation layer can feed it into the same `Run`
theorem without carrying a mathematical proposition in the receipt. -/
structure AcceptedRun (i : Fin PT21Ladder.sourceShardCount)
    (source : SourceProgram) : Type where
  inputBytes : ByteArray
  outputBytes : ByteArray
  request : Request
  parsedRequest : parseRequest inputBytes = some request
  requestIndex : request.shard = i.val
  accepted : source.nativeChecker.accepts inputBytes outputBytes

namespace CompiledRun

def toRun
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledRun i source linkedImageBehavior compCertAsmBehavior
      clightBehavior) : Run i source where
  inputBytes := run.inputBytes
  outputBytes := run.outputBytes
  request := run.request
  parsedRequest := run.parsedRequest
  requestIndex := run.requestIndex
  returned := run.chain.linkedImage_refines_source run.returned

end CompiledRun

namespace AcceptedRun

def toRun {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    (run : AcceptedRun i source) : Run i source where
  inputBytes := run.inputBytes
  outputBytes := run.outputBytes
  request := run.request
  parsedRequest := run.parsedRequest
  requestIndex := run.requestIndex
  returned := run.accepted

end AcceptedRun

namespace Run

/-- Exact source-program execution, the global phase/counting laws, and no
receipt-selected theorem prove the requested canonical shard proposition. -/
theorem shardRun
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {theta S : ℝ → ℝ} (run : Run i source)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i := by
  let produced := source.produced run.parsedRequest run.returned
  have hindex : produced.shard.shard = i.val :=
    produced.requested.trans run.requestIndex
  have hfinite := produced.endpoints.toFiniteRunDenotation
    produced.valid phase
  intro block howns
  apply blockCriticalLine_of_checkedShardFiniteRun
    produced.shard produced.valid hfinite counting block
  simpa [PT21CanonicalSemanticCampaign.Owns,
    PT21CanonicalSemanticCampaign.firstBlock,
    PT21CanonicalSemanticCampaign.endBlock,
    firstBlockNat, endBlockNat, hindex] using howns

end Run

theorem CompiledRun.shardRun
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {theta S : ℝ → ℝ}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledRun i source linkedImageBehavior compCertAsmBehavior
      clightBehavior)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i :=
  run.toRun.shardRun phase counting

/-- Canonical source return to one shard theorem, with the request parser and
index hidden behind their foundation-only proofs. -/
theorem SourceProgram.shardRun_of_canonicalReturned
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {outputBytes : ByteArray} {theta S : ℝ → ℝ}
    (returned : source.program.run (canonicalRequestBytes i) =
      .returned outputBytes)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i := by
  exact (Run.mk (canonicalRequestBytes i) outputBytes (requestForShard i)
    (parseRequest_canonicalRequestBytes i) rfl returned).shardRun phase counting

/-- Canonical linked-image behavior plus the universal compiler chain proves
one exact shard theorem.  The physical proposition is only the linked-image
input/output behavior on the canonical bytes. -/
theorem CompCertChain.shardRun_of_canonicalLinked
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    {outputBytes : ByteArray} {theta S : ℝ → ℝ}
    (chain : CompCertChain source linkedImageBehavior compCertAsmBehavior
      clightBehavior)
    (returned : linkedImageBehavior (canonicalRequestBytes i) outputBytes)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i :=
  source.shardRun_of_canonicalReturned
    (chain.linkedImage_refines_source returned) phase counting

theorem AcceptedRun.shardRun
    {i : Fin PT21Ladder.sourceShardCount} {source : SourceProgram}
    {theta S : ℝ → ℝ} (run : AcceptedRun i source)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i :=
  run.toRun.shardRun phase counting

/-- Complete source-scale deployment package.  The source program and the
global analytic laws are shared; only one physical producer run is required
per canonical shard. -/
structure Campaign (source : SourceProgram) : Type where
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S
  prefixRun : PT21CanonicalSemanticCampaign.PrefixRun
  shard : ∀ i : Fin PT21Ladder.sourceShardCount, Run i source

theorem Campaign.toSignedCampaign {source : SourceProgram}
    (campaign : Campaign source) :
    PT21CanonicalSemanticCampaign.SignedCampaign where
  prefixRun := campaign.prefixRun
  shardRun := fun i => (campaign.shard i).shardRun
    campaign.phase campaign.counting

theorem Campaign.registeredSourceClaim {source : SourceProgram}
    (campaign : Campaign source) :
    SparkInterval.TernaryGoldbach.ZetaRHSourceSemantics.SourceClaim :=
  PT21CanonicalSemanticCampaign.registeredSourceClaim_of_signedCampaign
    campaign.toSignedCampaign

end SparkInterval.Zeta.PT21OperationalProducerDenotation

end
