/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.DeterministicProgramStaticCPUCertificate
import SparkInterval.Zeta.PT21ShardArtifactFinalizer

/-!
# CompCert/ELF refinement boundary for the PT21 semantic shard finalizer

The shard parser has a proved deterministic Lean semantics.  This module
packages the exact ordinary proof obligations for a concrete C/CompCert/ELF
implementation and composes them to that semantics.  It deliberately does
not manufacture a compiler theorem for the existing C++ native finalizer:
that program consumes the incompatible commitment-only `PT21SHD1` format and
is not CompCert C.

The semantic archive here is `PT21LSH1`: it retains each canonical v2 block
artifact, so its successful parse can reach the endpoint/scalar denotation
route rather than merely a digest commitment.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21CompCertFinalizerRefinement

open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.X86ELF
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open PT21ShardArtifactFinalizer

/-- The already-proved source semantics a generated Clight finalizer must
refine.  This is an exact byte relation, not a Boolean proposition selected by
a receipt. -/
abbrev SourceBehavior : IOBehavior := program.successBehavior

/-- The source finalizer's successful byte behavior reaches the fixed native
checker. -/
theorem sourceBehavior_refines_nativeChecker :
    BehaviorRefines SourceBehavior nativeChecker.accepts :=
  certificate.sourceToChecker

/-- Static, data-independent denotation owed by the semantic source checker.

The executable checker now replays the literal PT21 scalar formulas itself,
so scalar realizations are derived and are not fields here.  The only global
analytic input is the source Stirling/phase theorem; the only per-artifact
input is the endpoint evaluator's Hardy-Z meaning.  Both are universal over
input bytes and therefore cannot be selected by a receipt. -/
structure SourceDenotation (theta : ℝ → ℝ) : Type where
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  endpoints : ∀ {inputBytes : ByteArray} {shard : ShardArtifact},
    parse inputBytes = some shard →
    shard.IsValid →
    EndpointEvaluatorDenotation shard

namespace SourceDenotation

theorem parsed_isValid_of_returned
    {inputBytes : ByteArray} {shard : ShardArtifact}
    (returned : program.run inputBytes = .returned resultBytes)
    (parsed : parse inputBytes = some shard) : shard.IsValid := by
  have haccepted := (PT21ShardArtifactFinalizer.certificate.accepts returned).2
  obtain ⟨acceptedShard, acceptedParsed, hvalid⟩ := haccepted
  have hsame : acceptedShard = shard := by
    rw [parsed] at acceptedParsed
    exact (Option.some.inj acceptedParsed).symm
  simpa only [hsame] using hvalid

/-- Source acceptance itself supplies all finite scalar facts.  Combining
those facts with the two genuinely analytic fields above recovers the legacy
finite-run interface without evaluating a production artifact in Lean. -/
def finiteRun {theta : ℝ → ℝ} (denotation : SourceDenotation theta)
    {inputBytes : ByteArray} {shard : ShardArtifact}
    (parsed : parse inputBytes = some shard) (valid : shard.IsValid) :
    FiniteRunDenotation shard theta := by
  exact (denotation.endpoints parsed valid).toFiniteRunDenotation
    valid denotation.phase

/-- Convenience wrapper for a direct exact-source-program return. -/
def finiteRunOfReturned {theta : ℝ → ℝ}
    (denotation : SourceDenotation theta)
    {inputBytes : ByteArray} {shard : ShardArtifact}
    (returned : program.run inputBytes = .returned resultBytes)
    (parsed : parse inputBytes = some shard) :
    FiniteRunDenotation shard theta :=
  denotation.finiteRun parsed
    (parsed_isValid_of_returned returned parsed)

end SourceDenotation

/-! ## Native-checker acceptance route

This is the interface a future attestation adapter should use.  The attested
statement is only `nativeChecker.accepts` for concrete bytes; all mathematical
meaning comes from the universal source denotation above. -/

structure AcceptedSemanticShardRun
    (i : Fin PT21Ladder.sourceShardCount) (theta : ℝ → ℝ) : Type where
  sourceDenotation : SourceDenotation theta
  inputBytes : ByteArray
  accepted : nativeChecker.accepts inputBytes resultBytes
  shardIndex : ∀ shard, parse inputBytes = some shard → shard.shard = i.val

namespace AcceptedSemanticShardRun

/-- Native-checker acceptance selects bytes only.  The strengthened scalar
checker and universal rotated-endpoint denotation prove the exact shard. -/
theorem shardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta S : ℝ → ℝ}
    (run : AcceptedSemanticShardRun i theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i := by
  obtain ⟨shard, hparse, hvalid⟩ := run.accepted.2
  have hindex := run.shardIndex shard hparse
  have hdenotation := run.sourceDenotation.finiteRun hparse hvalid
  intro block howns
  apply blockCriticalLine_of_checkedShardFiniteRun
    shard hvalid hdenotation counting block
  simpa [PT21CanonicalSemanticCampaign.Owns,
    PT21CanonicalSemanticCampaign.firstBlock,
    PT21CanonicalSemanticCampaign.endBlock,
    firstBlockNat, endBlockNat, hindex] using howns

end AcceptedSemanticShardRun

/-- Data-independent CompCert/assembler-linker refinement chain for a
concrete implementation of the semantic shard finalizer.

The direction of every arrow is execution behavior toward specification:
linked ELF to CompCert Asm, Asm to Clight, and Clight to the exact Lean byte
program.  These are universal statements over all input/output byte strings;
no production artifact is evaluated while constructing this value. -/
structure Chain
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert :
    BehaviorRefines compCertAsmBehavior clightBehavior
  clightToLean :
    BehaviorRefines clightBehavior SourceBehavior

namespace Chain

/-- A concrete Clight/CompCert/linked-image chain implements the exact Lean
source program. -/
theorem linkedImage_refines_source
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : Chain linkedImageBehavior compCertAsmBehavior clightBehavior) :
    BehaviorRefines linkedImageBehavior SourceBehavior := by
  intro inputBytes outputBytes returned
  exact chain.clightToLean (chain.compCert (chain.assemblerLinker returned))

/-- The same chain implements the fixed shard native-checker relation. -/
theorem linkedImage_refines_nativeChecker
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : Chain linkedImageBehavior compCertAsmBehavior clightBehavior) :
    BehaviorRefines linkedImageBehavior nativeChecker.accepts := by
  intro inputBytes outputBytes returned
  exact sourceBehavior_refines_nativeChecker
    (chain.linkedImage_refines_source returned)

/-- A successful concrete linked-image execution yields the literal
deterministic Lean-program return equation expected by the shard composition
theorems. -/
theorem program_returned
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : Chain linkedImageBehavior compCertAsmBehavior clightBehavior)
    {inputBytes : ByteArray}
    (returned : linkedImageBehavior inputBytes resultBytes) :
    program.run inputBytes = .returned resultBytes :=
  chain.linkedImage_refines_source returned

end Chain

/-- One concrete compiled run with only the source-shaped endpoint/scalar
denotation attached.  The physical run field remains a plain linked-image
behavior fact; a future ELF/architecture/attestation layer may supply exactly
that fact without selecting any mathematical proposition. -/
structure CompiledFiniteShardRun
    (i : Fin PT21Ladder.sourceShardCount) (theta : ℝ → ℝ)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Type where
  chain : Chain linkedImageBehavior compCertAsmBehavior clightBehavior
  inputBytes : ByteArray
  returned : linkedImageBehavior inputBytes resultBytes
  shardIndex : ∀ shard, parse inputBytes = some shard → shard.shard = i.val
  denotation : ∀ shard, parse inputBytes = some shard →
    FiniteRunDenotation shard theta

namespace CompiledFiniteShardRun

/-- Forget only the separately proved compiler/ELF layers, retaining their
derived exact source-program return. -/
def toSignedFiniteShardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta : ℝ → ℝ}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledFiniteShardRun i theta linkedImageBehavior
      compCertAsmBehavior clightBehavior) :
    SignedFiniteShardRun i theta where
  inputBytes := run.inputBytes
  returned := run.chain.program_returned run.returned
  shardIndex := run.shardIndex
  denotation := run.denotation

/-- A compiled finalizer run, source denotation, and the shared analytic law
prove the exact canonical shard proposition. -/
theorem shardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta S : ℝ → ℝ}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledFiniteShardRun i theta linkedImageBehavior
      compCertAsmBehavior clightBehavior)
    (bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i :=
  run.toSignedFiniteShardRun.shardRun bridge

end CompiledFiniteShardRun

/-! ## Causal compiled-source route

`CompiledFiniteShardRun` above is a convenient carrier when a caller already
has the denotation theorem specialized to one retained input.  The following
variant records the stronger production architecture: one universal source
denotation is proved once, and a concrete linked-image execution selects only
the input bytes. -/

/-- One compiled execution whose analytic meaning comes from a universal
source theorem rather than a theorem-valued per-run field. -/
structure CompiledSemanticShardRun
    (i : Fin PT21Ladder.sourceShardCount) (theta : ℝ → ℝ)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Type where
  chain : Chain linkedImageBehavior compCertAsmBehavior clightBehavior
  sourceDenotation : SourceDenotation theta
  inputBytes : ByteArray
  returned : linkedImageBehavior inputBytes resultBytes
  shardIndex : ∀ shard, parse inputBytes = some shard → shard.shard = i.val

namespace CompiledSemanticShardRun

/-- Compiler/ELF refinement plus the universal source denotation yields the
existing finite signed-shard interface. -/
def toSignedFiniteShardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta : ℝ → ℝ}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledSemanticShardRun i theta linkedImageBehavior
      compCertAsmBehavior clightBehavior) :
    SignedFiniteShardRun i theta where
  inputBytes := run.inputBytes
  returned := run.chain.program_returned run.returned
  shardIndex := run.shardIndex
  denotation := fun _shard hparse =>
    run.sourceDenotation.finiteRunOfReturned
      (run.chain.program_returned run.returned) hparse

/-- The causal source-signature route: the physical execution supplies only
bytes, while all endpoint/scalar meaning comes from one universal source
denotation theorem. -/
theorem shardRun
    {i : Fin PT21Ladder.sourceShardCount} {theta S : ℝ → ℝ}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (run : CompiledSemanticShardRun i theta linkedImageBehavior
      compCertAsmBehavior clightBehavior)
    (bridge : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    PT21CanonicalSemanticCampaign.ShardRun i :=
  run.toSignedFiniteShardRun.shardRun bridge

end CompiledSemanticShardRun

/-! ## Exact static-ELF carrier

The generic execution library already separates exact ELF/ISA loading,
assembler/linker validation, and compiler preservation.  Specializing it
here prevents a future PT21 integration from silently skipping the ELF
boundary or substituting a different source program. -/

abbrev StaticCPUCertificate
    (invocation : RegisteredArchitectureInvocation)
    (reviewed : ReviewedArchitectureRun invocation) : Type 1 :=
  SparkInterval.Execution.Architecture.DeterministicProgramStaticCPUCertificate.Certificate
    invocation reviewed nativeChecker certificate

/-- Reusable static package for deployment: exact ELF/ISA/compiler refinement
and the data-independent mathematical denotation of the selected source
checker.  It contains no run, receipt, signature, or accepted bytes. -/
structure StaticSemanticCertificate
    (invocation : RegisteredArchitectureInvocation)
    (reviewed : ReviewedArchitectureRun invocation)
    (theta : ℝ → ℝ) : Type 1 where
  machine : StaticCPUCertificate invocation reviewed
  source : SourceDenotation theta

/-- A completed PT21 static-ELF certificate supplies exactly the generic
architecture-to-native-checker refinement used by the receipt layer. -/
theorem staticCPUArchitectureRefinement
    {invocation : RegisteredArchitectureInvocation}
    {reviewed : ReviewedArchitectureRun invocation}
    (compiled : StaticCPUCertificate invocation reviewed) :
    ArchitectureRefinesNativeChecker
      registeredSHA256MeasurementScheme reviewed.machine nativeChecker
      reviewed.executableArtifact reviewed.compactPins.entryPoint :=
  compiled.architectureRefinement

theorem StaticSemanticCertificate.architectureRefinement
    {invocation : RegisteredArchitectureInvocation}
    {reviewed : ReviewedArchitectureRun invocation}
    {theta : ℝ → ℝ}
    (compiled : StaticSemanticCertificate invocation reviewed theta) :
    ArchitectureRefinesNativeChecker
      registeredSHA256MeasurementScheme reviewed.machine nativeChecker
      reviewed.executableArtifact reviewed.compactPins.entryPoint :=
  compiled.machine.architectureRefinement

end SparkInterval.Zeta.PT21CompCertFinalizerRefinement

end
