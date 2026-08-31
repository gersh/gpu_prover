/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Execution.DeterministicFinalizerIR

/-!
# Reusable CompCert/ELF chain for deterministic byte programs

This module packages the compiler and machine interfaces shared by
certificate-producing deterministic programs.  It is intentionally generic:
the only source semantics is `Program.successBehavior`, an exact relation on
complete input and output byte strings.

No constructor is provided for a compiler or machine refinement.  A concrete
deployment must supply its actual Clight, CompCert Asm, linked-image, ELF, and
ISA proofs.  Likewise, `SignedExecutionAt` and `MachineExecutionAt` are merely
the computation-only propositions which a signature/attestation layer may
later authorize.
-/

set_option autoImplicit false

namespace SparkInterval.Execution.Architecture.DeterministicCompCertChain

open X86ELF
open DeterministicFinalizerIR

abbrev IOBehavior := X86ELF.IOBehavior
abbrev BehaviorRefines := X86ELF.BehaviorRefines

/-- Universal linked-image/CompCert/Clight refinement to one exact source
byte program. -/
structure CompilerChain (program : Program)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToLean : BehaviorRefines clightBehavior program.successBehavior

namespace CompilerChain

theorem linkedImage_refines_source
    {program : Program}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : CompilerChain program linkedImageBehavior compCertAsmBehavior
      clightBehavior) :
    BehaviorRefines linkedImageBehavior program.successBehavior := by
  intro inputBytes outputBytes returned
  exact chain.clightToLean
    (chain.compCert (chain.assemblerLinker returned))

end CompilerChain

/-- Static compiler/linker refinement for one deterministic program.  This
contains no successful execution. -/
structure CompiledProgram (program : Program) : Type 1 where
  linkedImageBehavior : IOBehavior
  compCertAsmBehavior : IOBehavior
  clightBehavior : IOBehavior
  chain : CompilerChain program linkedImageBehavior compCertAsmBehavior
    clightBehavior

namespace CompiledProgram

/-- Exact computation-only proposition for arbitrary explicitly bound input
and output byte strings. -/
def SignedExecutionAt {program : Program} (compiled : CompiledProgram program)
    (inputBytes outputBytes : ByteArray) : Prop :=
  compiled.linkedImageBehavior inputBytes outputBytes

theorem sourceBehavior_of_signedExecutionAt
    {program : Program} (compiled : CompiledProgram program)
    {inputBytes outputBytes : ByteArray}
    (execution : compiled.SignedExecutionAt inputBytes outputBytes) :
    program.successBehavior inputBytes outputBytes :=
  compiled.chain.linkedImage_refines_source execution

end CompiledProgram

/-! ## Exact measured ELF/ISA prefix -/

/-- Architecture-neutral native contract equal to one source program's
successful byte relation. -/
def exactProgramNativeChecker (program : Program) : NativeCheckerSemantics where
  checkerId := program.contractId
  accepts := program.successBehavior

theorem refinesExactProgramNativeChecker (program : Program) :
    RefinesNativeChecker program (exactProgramNativeChecker program) where
  contractId := rfl
  successful := fun returned => returned

/-- Full measured-ELF/ISA/assembler/CompCert/Clight refinement interface.

A production inhabitant is meaningful only when its scheme, model, image,
entry point, and component refinements are the closed reviewed ones.  The
generic type cannot enforce that policy by itself: caller-selected toy
semantics may also instantiate it for proof tests. -/
structure MachineCompilerChain
    (program : Program)
    (scheme : MeasurementScheme)
    (model : PureEntryModel)
    (executable : MeasuredBlob)
    (entryPoint : String) : Type 1 where
  chain : PureEntryRefinementChain scheme model
    (exactProgramNativeChecker program) executable entryPoint

namespace MachineCompilerChain

theorem toCompilerChain
    {program : Program}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompilerChain program scheme model executable
      entryPoint) :
    CompilerChain program machine.chain.linkedImageBehavior
      machine.chain.compCertAsmBehavior machine.chain.clightBehavior where
  assemblerLinker := machine.chain.assemblerLinker
  compCert := machine.chain.compCert
  clightToLean := machine.chain.vstAndNeutralContract

theorem sourceBehavior_of_execution
    {program : Program}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompilerChain program scheme model executable
      entryPoint)
    {run : MeasuredRun}
    (executableBound : run.executable = executable)
    (entryPointBound : run.entryPoint = entryPoint)
    (execution : ArchitectureExecution scheme model.toArchitectureSemantics
      run) :
    program.successBehavior run.input.bytes run.output.bytes :=
  machine.chain.architectureRefinement.accepts_of_execution executableBound
    entryPointBound execution

end MachineCompilerChain

/-- Static machine identity and complete refinement for one exact program.
It contains no run. -/
structure MachineCompiledProgram (program : Program) : Type 1 where
  scheme : MeasurementScheme
  model : PureEntryModel
  executable : MeasuredBlob
  entryPoint : String
  machine : MachineCompilerChain program scheme model executable entryPoint

namespace MachineCompiledProgram

def toCompiledProgram
    {program : Program} (compiled : MachineCompiledProgram program) :
    CompiledProgram program where
  linkedImageBehavior := compiled.machine.chain.linkedImageBehavior
  compCertAsmBehavior := compiled.machine.chain.compCertAsmBehavior
  clightBehavior := compiled.machine.chain.clightBehavior
  chain := compiled.machine.toCompilerChain

/-- Exact measured-machine execution with explicit input and output byte
bindings. -/
def MachineExecutionAt
    {program : Program} (compiled : MachineCompiledProgram program)
    (inputBytes outputBytes : ByteArray) : Prop :=
  ∃ run : MeasuredRun,
    run.executable = compiled.executable ∧
      run.entryPoint = compiled.entryPoint ∧
      run.input.bytes = inputBytes ∧
      run.output.bytes = outputBytes ∧
      ArchitectureExecution compiled.scheme
        compiled.model.toArchitectureSemantics run

theorem sourceBehavior_of_machineExecutionAt
    {program : Program} (compiled : MachineCompiledProgram program)
    {inputBytes outputBytes : ByteArray}
    (execution : compiled.MachineExecutionAt inputBytes outputBytes) :
    program.successBehavior inputBytes outputBytes := by
  rcases execution with
    ⟨run, executableBound, entryPointBound, inputBound, outputBound,
      architectureExecution⟩
  have returned := compiled.machine.sourceBehavior_of_execution
    executableBound entryPointBound architectureExecution
  exact inputBound ▸ outputBound ▸ returned

end MachineCompiledProgram

end SparkInterval.Execution.Architecture.DeterministicCompCertChain
