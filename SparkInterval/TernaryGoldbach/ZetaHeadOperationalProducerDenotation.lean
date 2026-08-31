/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskWire
import SparkInterval.Execution.DeterministicProgramStaticCPUCertificate
import SparkInterval.TernaryGoldbach.ZetaHeadCompactChecker
import SparkInterval.TernaryGoldbach.ZetaHeadTuringMultiplicityDenotation
import SparkInterval.Zeta.HardyZEnclosureBridge

/-!
# Operational producer denotation for the Platt zeta head

This module separates the byte execution accepted by an enclave from the
mathematical denotation of the Platt-head computation.

The expensive evaluator returns a fixed-width binary transcript.  The proved
wrapper parses exactly 22,491 pairs of finite binary64 intervals, installs the
fixed Q128 table ordinates, checks every strict sign bracket and adjacent
ordering, checks the table range and its canonical commitment, and only then
returns the literal result `true`.

The native-checker relation is definitionally just this deterministic
program's input/output behavior.  In particular it contains no Hardy-Z fact,
zero-count proposition, table witness, or application conclusion.

Two source denotations remain deliberately separate from byte acceptance:

* finite evaluator correctness says that the decoded intervals enclose one
  exact source function at the fixed Q128 ordinates;
* an analytic bridge identifies that source function with Mathlib's `hardyZ`,
  while the Turing denotation identifies the emitted multiplicity count with
  the cardinality of the multiplicity-preserving `ZeroSlot` type.

All parser, framing, table matching, rational checking, range transport, and
wrapper control-flow facts are proved below without evaluating a production
transcript in Lean.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadOperationalProducerDenotation

open SparkInterval.Certificate
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.X86ELF
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta

/-! ## Fixed-width transcript wire -/

def transcriptMagic : List UInt8 :=
  [0x50, 0x48, 0x32, 0x45, 0x56, 0x41, 0x4c, 0x31]

def transcriptVersion : Nat := 1
def transcriptHeaderBytes : Nat := 32
def endpointValuesBytes : Nat := 32

def transcriptBytes : Nat :=
  transcriptHeaderBytes +
    ZetaHeadSourceSemantics.sourceCount * endpointValuesBytes

/-- The header binds the row geometry, height, and Turing output. -/
structure Header where
  magic : List UInt8
  version : Nat
  declaredRows : Nat
  declaredHeight : Nat
  multiplicityCount : Nat
  deriving Repr, DecidableEq

/-- Four finite binary64 words: the lower and upper bounds for the evaluator
at the two endpoints of one fixed Q128 cell. -/
structure EndpointValues where
  lowerValue : RatInterval
  upperValue : RatInterval
  deriving Repr, DecidableEq

/-- A parsed transcript.  Shape is checked separately so this remains plain
untrusted data. -/
structure Transcript where
  header : Header
  values : List EndpointValues
  deriving Repr, DecidableEq

/-- Consume exactly `count` bytes or fail on truncation. -/
def readFixed (count : Nat) (input : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  let front := input.take count
  if front.length = count then some (front, input.drop count) else none

/-- Packed source little-endian `uint32_t`. -/
def readU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat +
        256 ^ 3 * b3.toNat, rest)
  | _ => none

abbrev readU64LE :=
  SparkInterval.Certified.ComplexDisk.Wire.readU64LE

abbrev readCanonicalBinary64LE :=
  SparkInterval.Certified.ComplexDisk.Wire.readCanonicalBinary64LE

def readHeader (input : List UInt8) : Option (Header × List UInt8) := do
  let (magic, rest) ← readFixed 8 input
  let (version, rest) ← readU32LE rest
  let (declaredRows, rest) ← readU32LE rest
  let (declaredHeight, rest) ← readU64LE rest
  let (multiplicityCount, rest) ← readU64LE rest
  pure (⟨magic, version, declaredRows, declaredHeight,
    multiplicityCount⟩, rest)

/-- Parse and finitely decode the four binary64 words for one cell. -/
def readEndpointValues (input : List UInt8) :
    Option (EndpointValues × List UInt8) := do
  let (lowerLo, rest) ← readCanonicalBinary64LE input
  let (lowerHi, rest) ← readCanonicalBinary64LE rest
  let (upperLo, rest) ← readCanonicalBinary64LE rest
  let (upperHi, rest) ← readCanonicalBinary64LE rest
  let lowerValue ← (RawInterval.mk lowerLo lowerHi).decodeFinite
  let upperValue ← (RawInterval.mk upperLo upperHi).decodeFinite
  pure (⟨lowerValue, upperValue⟩, rest)

/-- Tail-shaped source parser for the fixed number of rows. -/
def readEndpointRows : Nat → List UInt8 →
    Option (List EndpointValues × List UInt8)
  | 0, input => some ([], input)
  | count + 1, input => do
      let (value, rest) ← readEndpointValues input
      let (values, rest) ← readEndpointRows count rest
      pure (value :: values, rest)

/-- Exact transcript parser.  Truncation, suffixes, noncanonical negative
zero, infinities, NaNs, and reversed result intervals all fail closed. -/
def parse (raw : ByteArray) : Option Transcript := do
  if raw.size = transcriptBytes then pure () else none
  let (header, rest) ← readHeader raw.toList
  let (values, rest) ←
    readEndpointRows ZetaHeadSourceSemantics.sourceCount rest
  if rest.isEmpty then pure () else none
  pure ⟨header, values⟩

/-! ## Exact finite transcript semantics -/

def HeaderSchema (header : Header) : Prop :=
  header.magic = transcriptMagic ∧
    header.version = transcriptVersion ∧
    header.declaredRows = ZetaHeadSourceSemantics.sourceCount ∧
    header.declaredHeight = 20_000 ∧
    header.multiplicityCount = ZetaHeadSourceSemantics.sourceCount

instance (header : Header) : Decidable (HeaderSchema header) := by
  unfold HeaderSchema
  infer_instance

/-- An invalid fallback.  Exact shape checking prevents a successful
transcript from using it, and its equal zero endpoints fail the bracket check
in any case. -/
def invalidEndpointValues : EndpointValues :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Install the fixed Q128 ordinates around the parsed result intervals.  Thus
endpoint identity with `table` is definitional, not a digest-injectivity
argument and not a receipt assertion. -/
def endpointFamily
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (transcript : Transcript) :
    RationalBracketFamily ZetaHeadSourceSemantics.sourceCount where
  entries index :=
    let values := transcript.values.getD index.val invalidEndpointValues
    {
      lower := (table.entries index).toCell.lower
      upper := (table.entries index).toCell.upper
      lowerValue := values.lowerValue
      upperValue := values.upperValue
    }

/-- Exact rational range condition checked for the fixed table. -/
def TableInSourceRange
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Prop :=
  ∀ index,
    0 < (table.entries index).toCell.lower ∧
      (table.entries index).toCell.upper ≤ (20_000 : ℚ)

instance (table : ZetaHeadSourceSemantics.Q128CellTable) :
    Decidable (TableInSourceRange table) := by
  unfold TableInSourceRange
  infer_instance

/-- Complete proposition reflected by the finite transcript checker. -/
def FiniteAccepted
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (transcript : Transcript) : Prop :=
  HeaderSchema transcript.header ∧
    transcript.values.length = ZetaHeadSourceSemantics.sourceCount ∧
    table.commitment = expectedCommitment ∧
    TableInSourceRange table ∧
    (endpointFamily table transcript).check = true

/-- Executable exact checker.  Its potentially large SHA and row loops run in
the compiled computation; the theorems below never reduce them in Lean. -/
def finiteCheck
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (transcript : Transcript) : Bool :=
  decide (HeaderSchema transcript.header) &&
    decide
      (transcript.values.length = ZetaHeadSourceSemantics.sourceCount) &&
    decide (table.commitment = expectedCommitment) &&
    decide (TableInSourceRange table) &&
    (endpointFamily table transcript).check

@[simp] theorem finiteCheck_eq_true
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {transcript : Transcript} :
    finiteCheck table expectedCommitment transcript = true ↔
      FiniteAccepted table expectedCommitment transcript := by
  simp [finiteCheck, FiniteAccepted, and_assoc]

/-- Parse and check a complete evaluator artifact. -/
def outputCheck
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (raw : ByteArray) : Bool :=
  match parse raw with
  | none => false
  | some transcript => finiteCheck table expectedCommitment transcript

structure CheckedOutput
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (raw : ByteArray) : Type where
  transcript : Transcript
  parsed : parse raw = some transcript
  finite : FiniteAccepted table expectedCommitment transcript

def outputCheck_sound
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {raw : ByteArray}
    (hcheck : outputCheck table expectedCommitment raw = true) :
    CheckedOutput table expectedCommitment raw := by
  unfold outputCheck at hcheck
  cases hparse : parse raw with
  | none => simp [hparse] at hcheck
  | some transcript =>
      exact ⟨transcript, hparse,
        finiteCheck_eq_true.mp (by simpa [hparse] using hcheck)⟩

theorem FiniteAccepted.endpointsMatch
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {transcript : Transcript}
    (_accepted : FiniteAccepted table expectedCommitment transcript) :
    ∀ i,
      ((endpointFamily table transcript).entries i).lower =
          (table.toCellTable.entries i).lower ∧
        ((endpointFamily table transcript).entries i).upper =
          (table.toCellTable.entries i).upper := by
  intro i
  exact ⟨rfl, rfl⟩

theorem FiniteAccepted.positiveRange
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {transcript : Transcript}
    (accepted : FiniteAccepted table expectedCommitment transcript) :
    ∀ i,
      0 < (((endpointFamily table transcript).entries i).lower : ℝ) ∧
        (((endpointFamily table transcript).entries i).upper : ℝ) ≤
          ZetaHeadSourceSemantics.sourceHeight := by
  intro i
  have hrange := accepted.2.2.2.1 i
  constructor
  · exact_mod_cast hrange.1
  · change (((table.entries i).toCell.upper : ℚ) : ℝ) ≤
      ZetaHeadSourceSemantics.sourceHeight
    simpa [ZetaHeadSourceSemantics.sourceHeight] using
      (Rat.cast_le.mpr hrange.2)

/-- The checked strict sign brackets supply at least one distinct
multiplicity slot each.  Consequently a one-sided Turing upper bound is enough
to recover the exact `ZeroSlot` cardinality required by
`CheckedHeadEvidence`; no zero-simplicity premise is used. -/
theorem slotCard_eq_sourceCount_of_checkedFamily
    (family : RationalBracketFamily ZetaHeadSourceSemantics.sourceCount)
    (hcheck : family.check = true)
    (hencloses : ∀ i, (family.entries i).EnclosesEndpoints hardyZ)
    (hpositiveRange : ∀ i,
      0 < ((family.entries i).lower : ℝ) ∧
        ((family.entries i).upper : ℝ) ≤
          ZetaHeadSourceSemantics.sourceHeight)
    (hupper : Fintype.card ZetaHeadSourceSemantics.ZeroSlot ≤
      ZetaHeadSourceSemantics.sourceCount) :
    Fintype.card ZetaHeadSourceSemantics.ZeroSlot =
      ZetaHeadSourceSemantics.sourceCount := by
  obtain ⟨certificate, hcertificateEndpoints⟩ :=
    family.exists_zeroCertificate hcheck hencloses
  let selection := Classical.choice
    (certificate.exists_rootSelection fun _i =>
      continuous_hardyZ.continuousOn)
  let root : Fin ZetaHeadSourceSemantics.sourceCount →
      ZetaHeadSourceSemantics.sourceBand := fun i =>
    ⟨criticalPoint (selection.point i), by
      have hcarrier := selection.mem_carrier i
      change (certificate.brackets i).lower ≤ selection.point i ∧
        selection.point i ≤ (certificate.brackets i).upper at hcarrier
      have hrange := hpositiveRange i
      have htPos : 0 < selection.point i := by
        have hlower : ((family.entries i).lower : ℝ) ≤
            selection.point i := by
          rw [← hcertificateEndpoints i |>.1]
          exact hcarrier.1
        exact hrange.1.trans_le hlower
      have htUpper : selection.point i ≤
          ZetaHeadSourceSemantics.sourceHeight := by
        have hu : selection.point i ≤
            ((family.entries i).upper : ℝ) := by
          rw [← hcertificateEndpoints i |>.2]
          exact hcarrier.2
        exact hu.trans hrange.2
      have hzeta : riemannZeta
          (criticalPoint (selection.point i)) = 0 :=
        (hardyZ_eq_zero_iff (selection.point i)).mp
          (selection.is_zero i)
      exact ⟨hzeta, by norm_num [criticalPoint],
        by norm_num [criticalPoint], by simpa [criticalPoint] using htPos,
        by simpa [criticalPoint] using htUpper⟩⟩
  have root_injective : Function.Injective root := by
    intro i j hij
    apply selection.injective
    have him := congrArg (fun z : ℂ ↦ z.im)
      (congrArg Subtype.val hij)
    simpa [root, criticalPoint] using him
  let toSlot : Fin ZetaHeadSourceSemantics.sourceCount →
      ZetaHeadSourceSemantics.ZeroSlot := fun i =>
    ⟨root i, ⟨0, ZetaHeadSourceSemantics.sourceBand_multiplicity_pos
      (root i)⟩⟩
  have toSlot_injective : Function.Injective toSlot := by
    intro i j hij
    apply root_injective
    exact congrArg (fun slot : ZetaHeadSourceSemantics.ZeroSlot ↦ slot.1) hij
  have hlower : ZetaHeadSourceSemantics.sourceCount ≤
      Fintype.card ZetaHeadSourceSemantics.ZeroSlot := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective toSlot toSlot_injective)
  exact Nat.le_antisymm hupper hlower

/-! ## Finite evaluator and analytic denotations -/

/-- Pure expensive evaluator.  The unit input emphasizes that the wrapper has
already fixed the complete campaign request; its output is the transcript
artifact, not the final `true` status. -/
abbrev RawEvaluator := Unit → Option ByteArray

/-- Exact finite meaning owed by the evaluator implementation.  It contains
only interval arithmetic for the named source function. -/
structure FiniteEndpointDenotation
    (evaluateRaw : RawEvaluator)
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (sourceValue : ℝ → ℝ) : Prop where
  endpoints : ∀ {raw : ByteArray} {transcript : Transcript},
    evaluateRaw () = some raw →
    parse raw = some transcript →
    ∀ i, (endpointFamily table transcript).entries i
      |>.EnclosesEndpoints sourceValue

/-- Genuinely analytic identification of the exact source expression. -/
structure EndpointAnalyticBridge (sourceValue : ℝ → ℝ) : Prop where
  eq_hardyZ : sourceValue = hardyZ

/-- Canonical exact expression for a Riemann--Siegel/rotated-zeta evaluator. -/
def rotatedZetaRe (t : ℝ) : ℝ :=
  (hardyPhase t * riemannZeta (criticalPoint t)).re

/-- The analytic identity for the canonical rotated-zeta source expression is
already an ordinary Mathlib theorem. -/
theorem rotatedZetaRe_eq_hardyZ : rotatedZetaRe = hardyZ := by
  funext t
  exact (hardyZ_eq_re_rotatedZeta t).symm

theorem rotatedZetaAnalyticBridge : EndpointAnalyticBridge rotatedZetaRe :=
  ⟨rotatedZetaRe_eq_hardyZ⟩

namespace FiniteEndpointDenotation

theorem enclosesHardyZ
    {evaluateRaw : RawEvaluator}
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {sourceValue : ℝ → ℝ}
    (finite : FiniteEndpointDenotation evaluateRaw table sourceValue)
    (analytic : EndpointAnalyticBridge sourceValue)
    {raw : ByteArray} {transcript : Transcript}
    (hevaluate : evaluateRaw () = some raw)
    (hparse : parse raw = some transcript) :
    ∀ i, (endpointFamily table transcript).entries i
      |>.EnclosesEndpoints hardyZ := by
  rw [← analytic.eq_hardyZ]
  exact finite.endpoints hevaluate hparse

end FiniteEndpointDenotation

/-- Program-side count denotation.  It says only that the parsed header is the
numeric value returned by the named source count computation. -/
structure FiniteCountDenotation
    (evaluateRaw : RawEvaluator) (countValue : Nat) : Prop where
  emitted : ∀ {raw : ByteArray} {transcript : Transcript},
    evaluateRaw () = some raw →
    parse raw = some transcript →
    transcript.header.multiplicityCount = countValue

/-- Genuinely analytic Turing/argument-principle identification of the named
source count value with the repository's canonical positive-ordinate Mathlib
multiplicity count.  The separate Turing module proves that this is exactly
the cardinality convention used by `ZeroSlot`. -/
abbrev TuringCountAnalyticBridge (countValue : Nat) : Prop :=
  ZetaHeadTuringMultiplicityDenotation.PositiveCountUpperSourceBridge countValue

/-- Complete denotation package for one fixed evaluator implementation. -/
structure RawEvaluatorDenotation
    (evaluateRaw : RawEvaluator)
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  sourceValue : ℝ → ℝ
  finite : FiniteEndpointDenotation evaluateRaw table sourceValue
  analytic : EndpointAnalyticBridge sourceValue
  countValue : Nat
  finiteCount : FiniteCountDenotation evaluateRaw countValue
  turing : TuringCountAnalyticBridge countValue

/-! ## Fail-closed deterministic wrapper -/

def contractId : String :=
  "sparkinterval.ternary-goldbach.platt-head-2e4.operational.v2"

/-- The deterministic checked source program intended for compilation. -/
def evaluatorProgram
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (evaluateRaw : RawEvaluator) : Program where
  contractId := contractId
  run := fun inputBytes =>
    if inputBytes = ZetaHeadCompactChecker.canonicalInputBytes then
      match evaluateRaw () with
      | none => .rejected 2
      | some artifactBytes =>
          if outputCheck table expectedCommitment artifactBytes then
            .returned ZetaHeadCompactChecker.canonicalResultBytes
          else
            .rejected 3
    else
      .rejected 1

/-- Small control-flow relation presented to a Clight/CompCert refinement.
It mentions only the exact input, raw evaluator call, finite output checker,
and returned bytes. -/
def RawSuccessfulEvaluation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (evaluateRaw : RawEvaluator)
    (inputBytes outputBytes : ByteArray) : Prop :=
  inputBytes = ZetaHeadCompactChecker.canonicalInputBytes ∧
    outputBytes = ZetaHeadCompactChecker.canonicalResultBytes ∧
    ∃ artifactBytes,
      evaluateRaw () = some artifactBytes ∧
        outputCheck table expectedCommitment artifactBytes = true

theorem evaluatorProgram_successBehavior_iff
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) (evaluateRaw : RawEvaluator)
    (inputBytes outputBytes : ByteArray) :
    (evaluatorProgram table expectedCommitment evaluateRaw).successBehavior
        inputBytes outputBytes ↔
      RawSuccessfulEvaluation table expectedCommitment evaluateRaw
        inputBytes outputBytes := by
  constructor
  · intro hreturned
    simp only [Program.successBehavior, evaluatorProgram] at hreturned
    by_cases hinput :
        inputBytes = ZetaHeadCompactChecker.canonicalInputBytes
    · simp only [hinput, if_pos] at hreturned
      cases hevaluate : evaluateRaw () with
      | none => simp [hevaluate] at hreturned
      | some artifactBytes =>
          by_cases hcheck :
              outputCheck table expectedCommitment artifactBytes = true
          · have houtput :
                ZetaHeadCompactChecker.canonicalResultBytes = outputBytes := by
              simp [hevaluate, hcheck] at hreturned
              exact hreturned
            exact ⟨hinput, houtput.symm, artifactBytes, hevaluate, hcheck⟩
          · simp [hevaluate, hcheck] at hreturned
    · simp [hinput] at hreturned
  · rintro ⟨hinput, rfl, artifactBytes, hevaluate, hcheck⟩
    simp [Program.successBehavior, evaluatorProgram, hinput, hevaluate,
      hcheck]

/-- Exact source program plus its universal mathematical output denotation. -/
structure SourceProgram
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (expectedCommitment : String) : Type where
  program : Program
  produced :
    program.run ZetaHeadCompactChecker.canonicalInputBytes =
        .returned ZetaHeadCompactChecker.canonicalResultBytes →
      ZetaHeadSourceSemantics.CheckedQ128HeadEvidence
        table expectedCommitment

/-- The finite checker and the two static denotations construct the exact
`CheckedQ128HeadEvidence`; no run/receipt proposition occurs in this proof. -/
def checkedEvidenceOfRawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {evaluateRaw : RawEvaluator}
    (denotation : RawEvaluatorDenotation evaluateRaw table)
    (run :
      (evaluatorProgram table expectedCommitment evaluateRaw).run
          ZetaHeadCompactChecker.canonicalInputBytes =
        .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    ZetaHeadSourceSemantics.CheckedQ128HeadEvidence
      table expectedCommitment := by
  simp only [evaluatorProgram] at run
  cases hevaluate : evaluateRaw () with
  | none => simp [hevaluate] at run
  | some artifactBytes =>
      by_cases hcheck :
          outputCheck table expectedCommitment artifactBytes = true
      · let checked := outputCheck_sound hcheck
        have hfinite := checked.finite
        have hencloses : ∀ i,
            (endpointFamily table checked.transcript).entries i
              |>.EnclosesEndpoints hardyZ :=
          denotation.finite.enclosesHardyZ denotation.analytic
            hevaluate checked.parsed
        have hpositive := hfinite.positiveRange
        have hslotUpper :
            Fintype.card ZetaHeadSourceSemantics.ZeroSlot ≤
              ZetaHeadSourceSemantics.sourceCount := by
          calc
            Fintype.card ZetaHeadSourceSemantics.ZeroSlot ≤
                denotation.countValue :=
              denotation.turing.zeroSlotCard_le
            _ = checked.transcript.header.multiplicityCount :=
              (denotation.finiteCount.emitted hevaluate checked.parsed).symm
            _ = ZetaHeadSourceSemantics.sourceCount :=
              hfinite.1.2.2.2.2
        have hslot := slotCard_eq_sourceCount_of_checkedFamily
          (endpointFamily table checked.transcript) hfinite.2.2.2.2
          hencloses hpositive hslotUpper
        refine {
          commitment_eq := hfinite.2.2.1
          checkedHead := {
            f := hardyZ
            model := hardyZModel ZetaHeadSourceSemantics.sourceHeight
            family := endpointFamily table checked.transcript
            familyCheck := hfinite.2.2.2.2
            endpointEnclosures := hencloses
            endpointsMatch := hfinite.endpointsMatch
            positiveRange := hpositive
            slotCard := hslot
          }
        }
      · simp [hevaluate, hcheck] at run

/-- Package a raw evaluator and its static denotation as the exact source
program whose execution can later be certified by CompCert and Phala. -/
def sourceProgramOfRawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} (evaluateRaw : RawEvaluator)
    (denotation : RawEvaluatorDenotation evaluateRaw table) :
    SourceProgram table expectedCommitment where
  program := evaluatorProgram table expectedCommitment evaluateRaw
  produced := checkedEvidenceOfRawEvaluator denotation

namespace SourceProgram

/-- Computation-only native checker: exactly deterministic byte execution. -/
def nativeChecker
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceProgram table expectedCommitment) :
    NativeCheckerSemantics where
  checkerId := source.program.contractId
  accepts := source.program.successBehavior

theorem refinesNativeChecker
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceProgram table expectedCommitment) :
    RefinesNativeChecker source.program source.nativeChecker where
  contractId := rfl
  successful := fun returned => returned

def certificate
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceProgram table expectedCommitment) :
    Certificate source.nativeChecker :=
  ⟨source.program, source.refinesNativeChecker⟩

def checkedEvidence_of_run
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceProgram table expectedCommitment)
    (run : source.program.run ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    ZetaHeadSourceSemantics.CheckedQ128HeadEvidence
      table expectedCommitment :=
  source.produced run

theorem sourceClaim_of_run
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String}
    (source : SourceProgram table expectedCommitment)
    (run : source.program.run ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  ZetaHeadSourceSemantics.q128SourceClaim_of_checked_evidence
    (source.checkedEvidence_of_run run)

end SourceProgram

/-! ## Explicit source/compiler behavior handoff -/

abbrev IOBehavior := SparkInterval.Execution.Architecture.X86ELF.IOBehavior
abbrev BehaviorRefines :=
  SparkInterval.Execution.Architecture.X86ELF.BehaviorRefines

/-- CompCert chain targeting only the finite four-event relation above. -/
structure CompCertChain
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} (evaluateRaw : RawEvaluator)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToFiniteRelation :
    BehaviorRefines clightBehavior
      (RawSuccessfulEvaluation table expectedCommitment evaluateRaw)

namespace CompCertChain

theorem linkedImage_refines_program
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {evaluateRaw : RawEvaluator}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : @CompCertChain table expectedCommitment evaluateRaw linkedImageBehavior
      compCertAsmBehavior clightBehavior) :
    BehaviorRefines linkedImageBehavior
      (evaluatorProgram table expectedCommitment evaluateRaw).successBehavior := by
  intro inputBytes outputBytes returned
  apply (evaluatorProgram_successBehavior_iff table expectedCommitment
    evaluateRaw inputBytes outputBytes).2
  exact chain.clightToFiniteRelation
    (chain.compCert (chain.assemblerLinker returned))

end CompCertChain

end SparkInterval.TernaryGoldbach.ZetaHeadOperationalProducerDenotation

end
