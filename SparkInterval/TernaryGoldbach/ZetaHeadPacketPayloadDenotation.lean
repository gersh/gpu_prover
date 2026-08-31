/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadExecutableEndpointCampaign
import SparkInterval.TernaryGoldbach.ZetaHeadUpperPacketWire

/-!
# Byte-causal upper-packet execution for the Platt-head campaign

The earlier campaign accepted a compile-time `Unit → Option UpperPacket`
provider.  That is useful as a mathematical factoring device, but it is not
the right boundary for a signed execution: a receipt must bind the bytes
which supplied the Turing window and right-flank coordinates.

This module supplies the physical boundary.  The packet program parses one
bounded, exactly framed byte payload and runs the ordinary finite packet
checker on the parsed value.  Its successful-evaluation theorem mentions
only input/output bytes, parsing, exact rational arithmetic, and finite
checks.  The analytic approximation, Hardy-Z, and one-sided Turing theorems
remain static and are applied only after source execution has been recovered
through a compiler chain.

No packet, endpoint, fixture, receipt, or production computation is
evaluated here.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadPacketPayloadDenotation

open SparkInterval.Certificate
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.X86ELF
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadEndpointApproximationDenotation
open ZetaHeadEndpointPrimitiveWireDenotation
open ZetaHeadExecutableEndpointCampaign
open ZetaHeadOperationalProducerDenotation

/-! ## Exact byte program -/

def packetPayloadContractId : String :=
  "sparkinterval.ternary-goldbach.platt-head.upper-packet-wire.v1"

/-- The actual packet checker input is the signed byte payload.  Parsing is
fail closed; malformed input and a well-formed but rejected packet have
different deterministic rejection codes. -/
def packetPayloadProgram (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation) : Program where
  contractId := packetPayloadContractId
  run := fun inputBytes =>
    match ZetaHeadUpperPacketWire.parse inputBytes with
    | none => .rejected 1
    | some packet =>
        if packetBallCheck primitive approximation packet then
          .returned ZetaHeadCompactChecker.canonicalResultBytes
        else .rejected 2

/-- Explicit finite relation presented at the Clight boundary.  In
particular, no endpoint-denotation or zeta-counting proposition occurs in
this relation. -/
def PacketPayloadSuccessfulEvaluation
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (inputBytes outputBytes : ByteArray) : Prop :=
  outputBytes = ZetaHeadCompactChecker.canonicalResultBytes ∧
    ∃ packet, ZetaHeadUpperPacketWire.parse inputBytes = some packet ∧
      PacketBallAccepted primitive approximation packet

theorem packetPayloadProgram_successBehavior_iff
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (inputBytes outputBytes : ByteArray) :
    (packetPayloadProgram primitive approximation).successBehavior
        inputBytes outputBytes ↔
      PacketPayloadSuccessfulEvaluation primitive approximation
        inputBytes outputBytes := by
  constructor
  · intro returned
    simp only [Program.successBehavior, packetPayloadProgram] at returned
    cases hparse : ZetaHeadUpperPacketWire.parse inputBytes with
    | none => simp [hparse] at returned
    | some packet =>
        cases hcheck : packetBallCheck primitive approximation packet with
        | false => simp [hparse, hcheck] at returned
        | true =>
            have houtput :
                ZetaHeadCompactChecker.canonicalResultBytes = outputBytes := by
              simpa [hparse, hcheck] using returned
            exact ⟨houtput.symm, packet, hparse,
              packetBallCheck_eq_true.mp hcheck⟩
  · rintro ⟨rfl, packet, hparse, accepted⟩
    simp only [Program.successBehavior, packetPayloadProgram, hparse]
    rw [if_pos (packetBallCheck_eq_true.mpr accepted)]

/-- Typed recovery of the exact parsed packet from one successful physical
byte execution. -/
structure CheckedPayloadPacket (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation) (inputBytes : ByteArray) : Type where
  packet : UpperPacket
  parsed : ZetaHeadUpperPacketWire.parse inputBytes = some packet
  accepted : PacketBallAccepted primitive approximation packet

def checkedPayloadPacket_of_returned
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {inputBytes : ByteArray}
    (returned : (packetPayloadProgram primitive approximation).run inputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    CheckedPayloadPacket primitive approximation inputBytes := by
  simp only [packetPayloadProgram] at returned
  cases hparse : ZetaHeadUpperPacketWire.parse inputBytes with
  | none => simp [hparse] at returned
  | some packet =>
      cases hcheck : packetBallCheck primitive approximation packet with
      | false => simp [hparse, hcheck] at returned
      | true =>
          exact ⟨packet, hparse, packetBallCheck_eq_true.mp hcheck⟩

namespace CheckedPayloadPacket

/-- Compatibility adapter used only by the already-proved mathematical
assembly.  The packet is not assumed: it has first been recovered from the
signed byte input above. -/
def toCheckedPacket
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {inputBytes : ByteArray}
    (checked : CheckedPayloadPacket primitive approximation inputBytes) :
    CheckedPacket primitive approximation (fun _ => some checked.packet) where
  packet := checked.packet
  generated := rfl
  accepted := checked.accepted

theorem flankEndpointDenotation
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {inputBytes : ByteArray}
    (checked : CheckedPayloadPacket primitive approximation inputBytes)
    (analytic : RationalApproximation.AnalyticBridge approximation) :
    (checked.packet.flank primitive).EndpointDenotation :=
  checked.toCheckedPacket.flankEndpointDenotation analytic

end CheckedPayloadPacket

/-! ## Preferred packet compiler boundary -/

/-- CompCert/source refinement for the byte parser and finite packet
checker.  `clightToFinite` is the exact source obligation: malformed input,
decoding, and every accepted rational comparison remain visible. -/
structure PacketPayloadCompilerChain
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (linkedImageBehavior compCertAsmBehavior clightBehavior :
      ZetaHeadExecutableEndpointCampaign.IOBehavior) :
    Prop where
  assemblerLinker :
    ZetaHeadExecutableEndpointCampaign.BehaviorRefines
      linkedImageBehavior compCertAsmBehavior
  compCert : ZetaHeadExecutableEndpointCampaign.BehaviorRefines
    compCertAsmBehavior clightBehavior
  clightToFinite : ZetaHeadExecutableEndpointCampaign.BehaviorRefines
    clightBehavior
    (PacketPayloadSuccessfulEvaluation primitive approximation)

namespace PacketPayloadCompilerChain

theorem toCompilerChain
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {linkedImageBehavior compCertAsmBehavior clightBehavior :
      ZetaHeadExecutableEndpointCampaign.IOBehavior}
    (chain : PacketPayloadCompilerChain primitive approximation
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompilerChain (packetPayloadProgram primitive approximation)
      linkedImageBehavior compCertAsmBehavior clightBehavior where
  assemblerLinker := chain.assemblerLinker
  compCert := chain.compCert
  clightToLean := by
    intro inputBytes outputBytes returned
    exact (packetPayloadProgram_successBehavior_iff primitive approximation
      inputBytes outputBytes).2 (chain.clightToFinite returned)

end PacketPayloadCompilerChain

/-! ## Input-bound compiler and machine executions -/

namespace InputBoundCompiledProgram

/-- The computation-only proposition supplied by a signature for an
arbitrary statically selected input. -/
def signedExecutionAt {program : Program} (compiled : CompiledProgram program)
    (inputBytes outputBytes : ByteArray) : Prop :=
  compiled.linkedImageBehavior inputBytes outputBytes

theorem sourceBehavior_of_signedExecutionAt
    {program : Program} (compiled : CompiledProgram program)
    {inputBytes outputBytes : ByteArray}
    (execution : signedExecutionAt compiled inputBytes outputBytes) :
    program.successBehavior inputBytes outputBytes :=
  compiled.chain.linkedImage_refines_source execution

end InputBoundCompiledProgram

namespace InputBoundMachineCompiledProgram

/-- Exact machine execution at explicit input and output bytes.  This is the
packet counterpart of `CanonicalExecution`; it binds the receipt payload
instead of silently replacing it by the one-byte canonical head request. -/
def executionAt {program : Program} (compiled : MachineCompiledProgram program)
    (inputBytes outputBytes : ByteArray) : Prop :=
  ∃ run : MeasuredRun,
    run.executable = compiled.executable ∧
      run.entryPoint = compiled.entryPoint ∧
      run.input.bytes = inputBytes ∧
      run.output.bytes = outputBytes ∧
      ArchitectureExecution compiled.scheme
        compiled.model.toArchitectureSemantics run

theorem sourceBehavior_of_executionAt
    {program : Program} (compiled : MachineCompiledProgram program)
    {inputBytes outputBytes : ByteArray}
    (execution : executionAt compiled inputBytes outputBytes) :
    program.successBehavior inputBytes outputBytes := by
  rcases execution with
    ⟨run, executableBound, entryPointBound, inputBound, outputBound,
      architectureExecution⟩
  have returned := compiled.machine.sourceBehavior_of_execution
    executableBound entryPointBound architectureExecution
  exact inputBound ▸ outputBound ▸ returned

end InputBoundMachineCompiledProgram

/-! ## Byte-causal campaign assembly -/

/-- Static analytic source with no packet provider.  All packet data arrive
through the signed payload of `packetPayloadProgram`. -/
structure StaticSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  primitive : RawEndpointPrimitive
  approximation : RationalApproximation
  analytic : RationalApproximation.AnalyticBridge approximation
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace StaticSource

/-- Insert only the packet that has been recovered from successful payload
execution into the legacy assembly theorem. -/
def withCheckedPacket
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) {inputBytes : ByteArray}
    (checked : CheckedPayloadPacket source.primitive source.approximation
      inputBytes) : ZetaHeadExecutableEndpointCampaign.StaticSource table where
  primitive := source.primitive
  approximation := source.approximation
  analytic := source.analytic
  generatePacket := fun _ => some checked.packet
  theta := source.theta
  S := source.S
  phase := source.phase
  counting := source.counting

end StaticSource

/-- Exact source returns: 176 fixed head shards and one explicit packet-byte
execution. -/
structure SuccessfulSourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) (packetInput : ByteArray) : Prop where
  head : ∀ shard : Fin headShardCount,
    (headShardProgram table source.primitive source.approximation shard).run
        ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes
  packet :
    (packetPayloadProgram source.primitive source.approximation).run
        packetInput =
      .returned ZetaHeadCompactChecker.canonicalResultBytes

namespace SuccessfulSourceRuns

def checkedPacket
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} {packetInput : ByteArray}
    (runs : SuccessfulSourceRuns source packetInput) :
    CheckedPayloadPacket source.primitive source.approximation packetInput :=
  checkedPayloadPacket_of_returned runs.packet

/-- Convert the payload execution to the existing assembly without adding a
generator premise.  The constant provider is definitionally the packet
parsed from `packetInput`. -/
theorem toCampaignSourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} {packetInput : ByteArray}
    (runs : SuccessfulSourceRuns source packetInput) :
    ZetaHeadExecutableEndpointCampaign.SuccessfulSourceRuns
      (source.withCheckedPacket runs.checkedPacket) where
  head := runs.head
  packet := by
    let checked := runs.checkedPacket
    change (packetProgram source.primitive source.approximation
      (fun _ => some checked.packet)).run
        ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes
    simp only [packetProgram]
    rw [if_pos trivial]
    rw [if_pos (packetBallCheck_eq_true.mpr checked.accepted)]

/-- Actual request-to-output capstone.  Once the compiler chains recover the
176 fixed source returns and the one payload-byte return, the literal Q128
table claim follows. -/
theorem sourceClaim
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} {packetInput : ByteArray}
    (runs : SuccessfulSourceRuns source packetInput) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  runs.toCampaignSourceRuns.sourceClaim

end SuccessfulSourceRuns

/-- Static linked-image campaign.  The packet image is compiled once and its
eventual signed payload is supplied only to `SignedRuns`. -/
structure StaticCompiledCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  head : ∀ shard : Fin headShardCount,
    CompiledProgram
      (headShardProgram table source.primitive source.approximation shard)
  packet : CompiledProgram
    (packetPayloadProgram source.primitive source.approximation)

namespace StaticCompiledCampaign

def SignedRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source)
    (packetInput : ByteArray) : Prop :=
  (∀ shard : Fin headShardCount, (campaign.head shard).SignedRun) ∧
    InputBoundCompiledProgram.signedExecutionAt campaign.packet packetInput
      ZetaHeadCompactChecker.canonicalResultBytes

theorem sourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source) {packetInput : ByteArray}
    (executions : campaign.SignedRuns packetInput) :
    SuccessfulSourceRuns source packetInput where
  head := fun shard =>
    (campaign.head shard).chain.linkedImage_refines_source
      (executions.1 shard)
  packet := InputBoundCompiledProgram.sourceBehavior_of_signedExecutionAt
    campaign.packet executions.2

theorem sourceClaim_of_signedRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source) {packetInput : ByteArray}
    (executions : campaign.SignedRuns packetInput) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  (campaign.sourceRuns executions).sourceClaim

end StaticCompiledCampaign

/-- Strong pre-run manifest: one exact measured image per head shard and one
reusable exact measured packet-parser image.  It contains compiler/ISA proofs
but no execution and no packet data. -/
structure StaticMachineCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  head : ∀ shard : Fin headShardCount,
    MachineCompiledProgram
      (headShardProgram table source.primitive source.approximation shard)
  packet : MachineCompiledProgram
    (packetPayloadProgram source.primitive source.approximation)

namespace StaticMachineCampaign

def Executions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source)
    (packetInput : ByteArray) : Prop :=
  (∀ shard : Fin headShardCount,
      (campaign.head shard).CanonicalExecution) ∧
    InputBoundMachineCompiledProgram.executionAt campaign.packet packetInput
      ZetaHeadCompactChecker.canonicalResultBytes

theorem sourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source) {packetInput : ByteArray}
    (executions : campaign.Executions packetInput) :
    SuccessfulSourceRuns source packetInput where
  head := fun shard =>
    (campaign.head shard).sourceReturned_of_canonicalExecution
      (executions.1 shard)
  packet := InputBoundMachineCompiledProgram.sourceBehavior_of_executionAt
    campaign.packet executions.2

theorem sourceClaim_of_executions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source) {packetInput : ByteArray}
    (executions : campaign.Executions packetInput) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  (campaign.sourceRuns executions).sourceClaim

end StaticMachineCampaign

/-! ## Exact 177-artifact deployment manifest -/

/-- Complete, disjoint program index for one deployment. -/
inductive CampaignShard where
  | head (shard : Fin headShardCount)
  | packet
  deriving DecidableEq

/-- Exact deterministic program assigned to each deployed artifact. -/
def programFor
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : CampaignShard → Program
  | .head shard =>
      headShardProgram table source.primitive source.approximation shard
  | .packet => packetPayloadProgram source.primitive source.approximation

/-- Per-artifact request bytes.  Head programs have a fixed one-byte request;
the packet program receives the enriched payload bound by the signed run. -/
def inputFor (packetInput : ByteArray) : CampaignShard → ByteArray
  | .head _ => ZetaHeadCompactChecker.canonicalInputBytes
  | .packet => packetInput

def outputFor (_shard : CampaignShard) : ByteArray :=
  ZetaHeadCompactChecker.canonicalResultBytes

/-- A concrete pre-run artifact manifest.  Its dependent field prevents an
executable or compiler theorem for one shard from being reused for another
shard.  Inhabiting this structure is precisely the missing evaluator/Clight/
Asm/ELF implementation work; it asserts no execution. -/
structure Deployment
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  compiled : ∀ shard : CampaignShard,
    MachineCompiledProgram (programFor source shard)

namespace Deployment

/-- The whole runtime obligation after a deployment is built: one exact
architecture execution for each of the 177 manifest indices. -/
def Executions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (deployment : Deployment source) (packetInput : ByteArray) : Prop :=
  ∀ shard : CampaignShard,
    InputBoundMachineCompiledProgram.executionAt (deployment.compiled shard)
      (inputFor packetInput shard) (outputFor shard)

theorem sourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (deployment : Deployment source) {packetInput : ByteArray}
    (executions : deployment.Executions packetInput) :
    SuccessfulSourceRuns source packetInput where
  head := fun shard =>
    InputBoundMachineCompiledProgram.sourceBehavior_of_executionAt
      (deployment.compiled (.head shard)) (executions (.head shard))
  packet :=
    InputBoundMachineCompiledProgram.sourceBehavior_of_executionAt
      (deployment.compiled .packet) (executions .packet)

/-- Manifest-to-table capstone.  There is no typed packet, endpoint theorem,
or count proposition in `Executions`; those are recovered after exact source
behavior and then combined with the deployment's static denotations. -/
theorem sourceClaim_of_executions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (deployment : Deployment source) {packetInput : ByteArray}
    (executions : deployment.Executions packetInput) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  (deployment.sourceRuns executions).sourceClaim

/-- Any accepting packet execution proves the parser's adversarial-input
bound; it is not an extra manifest assumption. -/
theorem packetInput_size_bound
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (deployment : Deployment source) {packetInput : ByteArray}
    (executions : deployment.Executions packetInput) :
    packetInput.size ≤ ZetaHeadUpperPacketWire.maxPacketBytes := by
  have returned :=
    InputBoundMachineCompiledProgram.sourceBehavior_of_executionAt
      (deployment.compiled .packet) (executions .packet)
  rcases (packetPayloadProgram_successBehavior_iff source.primitive
    source.approximation packetInput (outputFor .packet)).mp returned with
    ⟨_, packet, parsed, _⟩
  exact ZetaHeadUpperPacketWire.parse_size_bound parsed

end Deployment

end SparkInterval.TernaryGoldbach.ZetaHeadPacketPayloadDenotation

end
