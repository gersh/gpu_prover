/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.DeterministicCompCertChain
import SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorWire

/-!
# Signed, shardable A.7 interval-evaluator campaign

This file completes the reusable signature-to-theorem route for the rich
`TGA7EVL1` output.  The deterministic source program asks a concrete producer
for one output artifact, parses and exact-checks that artifact, and returns
the artifact bytes themselves.  A signed execution therefore binds both the
complete shard request and every interval ball used by the proof.

The boundaries are intentionally explicit:

* `OutputDenotation` is the missing proof that the concrete source producer's
  stored rows are the rows produced by its typed finite evaluator;
* `SourceDenotation` (from the preceding module) is the missing proof that
  those finite-evaluator disks contain the exact finite formulas;
* `AnalyticBridge` is the static Euler--Maclaurin/reflection theorem from the
  exact finite formulas to Mathlib `riemannZeta` and `rawG`; and
* `EvaluatorCompilerChain` / `MachineCompiledProgram` require the real
  Clight, CompCert Asm, linked-image, ELF, and ISA refinements.

None of those obligations is silently inhabited here.  Once they are
supplied, independently signed executions of bounded shards assemble to the
literal live `A7BoundaryCertificate.AnalyticRealization` proposition.

No retained leaf, receipt, or evaluator is executed in this module.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorCampaign

open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open SparkInterval.Execution.Architecture.DeterministicCompCertChain
open A7BoundaryCertificate
open A7BoundaryIntervalEvaluatorDenotation
open A7BoundaryIntervalEvaluatorWire

/-! ## Deterministic source byte program -/

/-- Concrete implementation boundary: a deterministic request-to-output
producer.  A future implementation defines this function by its actual
bounded interval algorithm. -/
abbrev ByteProducer := ByteArray → Option ByteArray

def evaluatorContractId : String :=
  "sparkinterval.ternary-goldbach.a7.direct-interval-evaluator.v1"

/-- Exact source program.  The producer performs the expensive finite
interval work; the wrapper performs only bounded parsing and rational checks.
It returns the rich artifact, not a lossy Boolean summary. -/
def evaluatorProgram (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (produce : ByteProducer) : Program where
  contractId := evaluatorContractId
  run := fun requestRaw =>
    match produce requestRaw with
    | none => .rejected 1
    | some outputRaw =>
        match validate manifest certificate approximation requestRaw
            outputRaw with
        | none => .rejected 2
        | some _ => .returned outputRaw

/-- Purely computational Clight-facing relation.  It mentions only byte
production, parsing, SHA-256 binding, and exact rational checks. -/
def SuccessfulEvaluation (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (produce : ByteProducer)
    (requestRaw outputRaw : ByteArray) : Prop :=
  produce requestRaw = some outputRaw ∧
    ∃ parsed, validate manifest certificate approximation requestRaw
      outputRaw = some parsed

theorem evaluatorProgram_successBehavior_iff
    (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (produce : ByteProducer)
    (requestRaw outputRaw : ByteArray) :
    (evaluatorProgram manifest certificate approximation produce).successBehavior
        requestRaw outputRaw ↔
      SuccessfulEvaluation manifest certificate approximation produce
        requestRaw outputRaw := by
  constructor
  · intro returned
    simp only [Program.successBehavior, evaluatorProgram] at returned
    cases hproduce : produce requestRaw with
    | none => simp [hproduce] at returned
    | some produced =>
        cases hvalidate : validate manifest certificate approximation
            requestRaw produced with
        | none => simp [hproduce, hvalidate] at returned
        | some parsed =>
            have houtput : produced = outputRaw := by
              simpa [hproduce, hvalidate] using returned
            subst outputRaw
            exact ⟨hproduce, parsed, hvalidate⟩
  · rintro ⟨hproduce, parsed, hvalidate⟩
    simp [Program.successBehavior, evaluatorProgram, hproduce, hvalidate]

/-! ## Stored-row source denotation -/

/-- Every successful requested leaf is witnessed by one interval row that is
literally present in the returned parsed artifact. -/
structure StoredShardDenotation (certificate : Certificate)
    (approximation : Approximation) (evaluate : Evaluator)
    (request : Request) (artifact : Artifact) : Prop where
  wellFormed : request.shard.WellFormed certificate
  stored : ∀ index : Fin certificate.leaves.length,
    request.shard.Includes index.val →
      ∃ witness, witness ∈ artifact.records ∧
        checkedEvaluate approximation evaluate
          (certificate.leaves.get index) = some witness

namespace StoredShardDenotation

theorem toSuccessfulShard
    {certificate : Certificate} {approximation : Approximation}
    {evaluate : Evaluator} {request : Request} {artifact : Artifact}
    (denotation : StoredShardDenotation certificate approximation evaluate
      request artifact) :
    SuccessfulShard certificate approximation evaluate request.shard where
  wellFormed := denotation.wellFormed
  successful := by
    intro index hincludes
    obtain ⟨witness, _, hsuccess⟩ := denotation.stored index hincludes
    exact ⟨witness, hsuccess⟩

end StoredShardDenotation

/-- Source serializer/index theorem before rational acceptance is recovered.
For every global index owned by the request, the row at the exact local
`index - offset` position is the typed evaluator's output for that leaf. -/
structure StoredRowMapping (certificate : Certificate)
    (evaluate : Evaluator) (request : Request) (artifact : Artifact) : Prop where
  mapped : ∀ index : Fin certificate.leaves.length,
    request.shard.Includes index.val →
      ∃ witness,
        RowsAt (index.val - request.shard.offset)
          (expectedLeaves certificate request) artifact.records
          (certificate.leaves.get index) witness ∧
        evaluate (certificate.leaves.get index) = some witness

namespace StoredRowMapping

/-- The fail-closed parser/checker supplies every acceptance fact; the source
mapping supplies only row identity and evaluator production. -/
theorem toStoredShardDenotation
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {evaluate : Evaluator}
    {requestRaw outputRaw : ByteArray} {request : Request}
    {artifact : Artifact}
    (mapping : StoredRowMapping certificate evaluate request artifact)
    (hvalidate : validate manifest certificate approximation requestRaw
      outputRaw = some (request, artifact)) :
    StoredShardDenotation certificate approximation evaluate request artifact := by
  have hcomponents := validate_components hvalidate
  exact {
    wellFormed := hcomponents.1.2.2.2.2
    stored := by
      intro index hincludes
      obtain ⟨witness, hat, hevaluate⟩ := mapping.mapped index hincludes
      have haccepted := hat.accepted hcomponents.2
      refine ⟨witness, hat.witness_mem, ?_⟩
      exact checkedEvaluate_of_generated_accepted hevaluate haccepted
  }

end StoredRowMapping

/-- Exact source implementation obligation for serialization and indexing.
It connects the output of `produce` to the stored rows of the typed evaluator
without mentioning zeta, `rawG`, or an analytic proposition. -/
structure OutputDenotation (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (evaluate : Evaluator)
    (produce : ByteProducer) : Prop where
  produced : ∀ {requestRaw outputRaw request artifact},
    produce requestRaw = some outputRaw →
    validate manifest certificate approximation requestRaw outputRaw =
      some (request, artifact) →
    StoredRowMapping certificate evaluate request artifact

/-! ## Preferred Clight/CompCert interface -/

/-- The preferred compiler boundary proves the explicit finite byte relation,
not `AnalyticRealization` and not a pointwise zeta fact. -/
structure EvaluatorCompilerChain
    (manifest : Manifest) (certificate : Certificate)
    (approximation : Approximation) (produce : ByteProducer)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToFinite : BehaviorRefines clightBehavior
    (SuccessfulEvaluation manifest certificate approximation produce)

namespace EvaluatorCompilerChain

theorem toCompilerChain
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {produce : ByteProducer}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : EvaluatorCompilerChain manifest certificate approximation produce
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompilerChain (evaluatorProgram manifest certificate approximation produce)
      linkedImageBehavior compCertAsmBehavior clightBehavior where
  assemblerLinker := chain.assemblerLinker
  compCert := chain.compCert
  clightToLean := by
    intro inputBytes outputBytes returned
    exact (evaluatorProgram_successBehavior_iff manifest certificate
      approximation produce inputBytes outputBytes).2
        (chain.clightToFinite returned)

end EvaluatorCompilerChain

namespace CompiledProgram

def ofEvaluatorChain
    {manifest : Manifest} {certificate : Certificate}
    {approximation : Approximation} {produce : ByteProducer}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : EvaluatorCompilerChain manifest certificate approximation produce
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompiledProgram
      (evaluatorProgram manifest certificate approximation produce) where
  linkedImageBehavior := linkedImageBehavior
  compCertAsmBehavior := compCertAsmBehavior
  clightBehavior := clightBehavior
  chain := chain.toCompilerChain

end CompiledProgram

/-! ## Static implementation and analytic package -/

/-- Everything proved before any signed run.  The two denotation fields are
the concrete source implementation obligations; `analytic` is the reusable
mathematical approximation theorem. -/
structure StaticSource (certificate : Certificate) : Type where
  manifest : Manifest
  approximation : Approximation
  analytic : CertificateAnalyticBridge certificate approximation
  evaluate : Evaluator
  evaluatorDenotation : SourceDenotation approximation evaluate
  produce : ByteProducer
  outputDenotation : OutputDenotation manifest certificate approximation
    evaluate produce

def programFor {certificate : Certificate}
    (source : StaticSource certificate) : Program :=
  evaluatorProgram source.manifest certificate source.approximation
    source.produce

namespace StaticSource

/-- Recover one stored, checked typed shard from source byte behavior. -/
theorem storedShard_of_sourceBehavior
    {certificate : Certificate} (source : StaticSource certificate)
    {requestRaw outputRaw : ByteArray} {request : Request}
    (hrequest : parseRequest requestRaw = some request)
    (returned : (programFor source).successBehavior requestRaw outputRaw) :
    ∃ artifact,
      validate source.manifest certificate source.approximation requestRaw
          outputRaw = some (request, artifact) ∧
        StoredShardDenotation certificate source.approximation source.evaluate
          request artifact := by
  have finite :=
    (evaluatorProgram_successBehavior_iff source.manifest certificate
      source.approximation source.produce requestRaw outputRaw).1 returned
  rcases finite with ⟨hproduce, ⟨parsed, hvalidate⟩⟩
  rcases parsed with ⟨parsedRequest, artifact⟩
  have hparsedRequest := validate_request hvalidate
  rw [hrequest] at hparsedRequest
  have heq : request = parsedRequest := Option.some.inj hparsedRequest
  subst parsedRequest
  have mapping := source.outputDenotation.produced hproduce hvalidate
  exact ⟨artifact, hvalidate,
    mapping.toStoredShardDenotation hvalidate⟩

end StaticSource

/-! ## Complete shard executions -/

/-- Source-level successful executions for a finite set of exact request
bytes.  The `cover` field is purely index arithmetic; each request remains
bounded by the parser and `StoredShardDenotation`. -/
structure CompleteSourceExecutions
    {certificate : Certificate} (source : StaticSource certificate) : Type where
  requestInputs : List ByteArray
  outputFor : ByteArray → ByteArray
  typedRequest : ByteArray → Request
  parsed : ∀ requestRaw, requestRaw ∈ requestInputs →
    parseRequest requestRaw = some (typedRequest requestRaw)
  cover : ∀ index : Fin certificate.leaves.length,
    ∃ requestRaw, requestRaw ∈ requestInputs ∧
      (typedRequest requestRaw).shard.Includes index.val
  returned : ∀ requestRaw, requestRaw ∈ requestInputs →
    (programFor source).successBehavior requestRaw (outputFor requestRaw)

namespace CompleteSourceExecutions

def toCompleteShardedRuns
    {certificate : Certificate} {source : StaticSource certificate}
    (executions : CompleteSourceExecutions source) :
    CompleteShardedRuns certificate source.approximation source.evaluate where
  requests := executions.requestInputs.map
    (fun requestRaw => (executions.typedRequest requestRaw).shard)
  cover := by
    intro index
    obtain ⟨requestRaw, hmem, hincludes⟩ := executions.cover index
    exact ⟨(executions.typedRequest requestRaw).shard,
      List.mem_map.mpr ⟨requestRaw, hmem, rfl⟩, hincludes⟩
  successful := by
    intro request hmem
    simp only [List.mem_map] at hmem
    obtain ⟨requestRaw, hraw, hrequest⟩ := hmem
    subst request
    obtain ⟨artifact, _, stored⟩ := source.storedShard_of_sourceBehavior
      (executions.parsed requestRaw hraw)
      (executions.returned requestRaw hraw)
    exact stored.toSuccessfulShard

/-- The complete static/source/signed route yields exactly the live atom04
analytic-realization proposition. -/
theorem analyticRealization
    {certificate : Certificate} {source : StaticSource certificate}
    (executions : CompleteSourceExecutions source) :
    AnalyticRealization certificate :=
  analyticRealization_of_sharded_runs_on source.analytic
    source.evaluatorDenotation executions.toCompleteShardedRuns

end CompleteSourceExecutions

/-! ## Signed linked-image and measured-machine adapters -/

/-- One statically compiled program reused for every bounded request.  The
only per-shard signed propositions are exact linked-image byte executions. -/
structure CompiledDeployment
    {certificate : Certificate} (source : StaticSource certificate) : Type 1 where
  compiled : CompiledProgram (programFor source)
  requestInputs : List ByteArray
  outputFor : ByteArray → ByteArray
  typedRequest : ByteArray → Request
  parsed : ∀ requestRaw, requestRaw ∈ requestInputs →
    parseRequest requestRaw = some (typedRequest requestRaw)
  cover : ∀ index : Fin certificate.leaves.length,
    ∃ requestRaw, requestRaw ∈ requestInputs ∧
      (typedRequest requestRaw).shard.Includes index.val
  execution : ∀ requestRaw, requestRaw ∈ requestInputs →
    compiled.SignedExecutionAt requestRaw (outputFor requestRaw)

namespace CompiledDeployment

def toSourceExecutions
    {certificate : Certificate} {source : StaticSource certificate}
    (deployment : CompiledDeployment source) :
    CompleteSourceExecutions source where
  requestInputs := deployment.requestInputs
  outputFor := deployment.outputFor
  typedRequest := deployment.typedRequest
  parsed := deployment.parsed
  cover := deployment.cover
  returned := by
    intro requestRaw hmem
    exact deployment.compiled.sourceBehavior_of_signedExecutionAt
      (deployment.execution requestRaw hmem)

theorem analyticRealization
    {certificate : Certificate} {source : StaticSource certificate}
    (deployment : CompiledDeployment source) :
    AnalyticRealization certificate :=
  deployment.toSourceExecutions.analyticRealization

end CompiledDeployment

/-- Measured ELF/ISA counterpart of `CompiledDeployment`. -/
structure MachineDeployment
    {certificate : Certificate} (source : StaticSource certificate) : Type 1 where
  compiled : MachineCompiledProgram (programFor source)
  requestInputs : List ByteArray
  outputFor : ByteArray → ByteArray
  typedRequest : ByteArray → Request
  parsed : ∀ requestRaw, requestRaw ∈ requestInputs →
    parseRequest requestRaw = some (typedRequest requestRaw)
  cover : ∀ index : Fin certificate.leaves.length,
    ∃ requestRaw, requestRaw ∈ requestInputs ∧
      (typedRequest requestRaw).shard.Includes index.val
  execution : ∀ requestRaw, requestRaw ∈ requestInputs →
    compiled.MachineExecutionAt requestRaw (outputFor requestRaw)

namespace MachineDeployment

def toSourceExecutions
    {certificate : Certificate} {source : StaticSource certificate}
    (deployment : MachineDeployment source) :
    CompleteSourceExecutions source where
  requestInputs := deployment.requestInputs
  outputFor := deployment.outputFor
  typedRequest := deployment.typedRequest
  parsed := deployment.parsed
  cover := deployment.cover
  returned := by
    intro requestRaw hmem
    exact deployment.compiled.sourceBehavior_of_machineExecutionAt
      (deployment.execution requestRaw hmem)

theorem analyticRealization
    {certificate : Certificate} {source : StaticSource certificate}
    (deployment : MachineDeployment source) :
    AnalyticRealization certificate :=
  deployment.toSourceExecutions.analyticRealization

end MachineDeployment

end SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorCampaign

end
