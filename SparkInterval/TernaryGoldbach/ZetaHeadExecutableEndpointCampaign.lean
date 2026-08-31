/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadEndpointPrimitiveWireDenotation

/-!
# Executable, shardable endpoint campaign for the Platt head

This file removes the pointwise finite-endpoint proposition from the signed
run interface.  A concrete source supplies two exact-rational functions: the
value of its finite approximation and its rigorous analytic error budget at a
rational ordinate.  The compiled checker itself verifies that the two
binary64 words returned by the endpoint primitive contain the entire rational
ball.  Lean proves once that an accepted ball contains the genuine rotated
zeta value, using only the separately proved analytic remainder theorem.

The 22,491 rows are checked by 176 independent programs, each touching at
most 128 rows.  A final small program checks the upper-Turing packet and every
right-flank endpoint.  Their compiled executions assemble directly to the
literal `Q128SourceClaim`; no aggregate evaluator reruns the endpoint
computation and no receipt carries an endpoint, zero-count, or source-claim
proposition.

No endpoint, table fixture, receipt, or production computation is evaluated
in this module.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadExecutableEndpointCampaign

open SparkInterval.Certificate
open SparkInterval.Execution.Architecture
open SparkInterval.Execution.Architecture.X86ELF
open SparkInterval.Execution.Architecture.DeterministicFinalizerIR
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadEndpointApproximationDenotation
open ZetaHeadEndpointPrimitiveWireDenotation
open ZetaHeadEnrichedEvaluatorDenotation
open ZetaHeadFiniteEvaluatorAdapter
open ZetaHeadOperationalProducerDenotation
open ZetaHeadUpperTuringSourceDenotation

/-! ## Exact-rational approximation checker -/

/-- Exact finite expression evaluated by the source at rational requests.

Both fields are computational.  A concrete implementation may use a
Riemann--Siegel sum, an interval transform, or another rigorous finite
formula.  This type contains no zeta or Hardy-Z proposition. -/
structure RationalApproximation where
  value : ℚ → ℚ
  error : ℚ → ℚ

namespace RationalApproximation

def lower (approximation : RationalApproximation) (ordinate : ℚ) : ℚ :=
  approximation.value ordinate - approximation.error ordinate

def upper (approximation : RationalApproximation) (ordinate : ℚ) : ℚ :=
  approximation.value ordinate + approximation.error ordinate

/-- The sole endpoint-analysis theorem for a concrete finite formula.  It is
static and universal over rational inputs; a signed run cannot choose it. -/
structure AnalyticBridge (approximation : RationalApproximation) : Prop where
  rotatedZeta_remainder : ∀ ordinate : ℚ,
    |rotatedZetaRe (ordinate : ℝ) -
        (approximation.value ordinate : ℝ)| ≤
      (approximation.error ordinate : ℝ)

end RationalApproximation

/-- Complex finite formula naturally produced before taking the retained real
coordinate.  All three fields remain exact-rational source functions. -/
structure RationalComplexApproximation where
  re : ℚ → ℚ
  im : ℚ → ℚ
  error : ℚ → ℚ

namespace RationalComplexApproximation

def value (approximation : RationalComplexApproximation)
    (ordinate : ℚ) : ℂ :=
  (approximation.re ordinate : ℝ) +
    (approximation.im ordinate : ℝ) * Complex.I

def realProjection (approximation : RationalComplexApproximation) :
    RationalApproximation where
  value := approximation.re
  error := approximation.error

/-- Analytic norm remainder in the form delivered by a rigorous complex
Riemann--Siegel or rotated-zeta evaluator. -/
structure AnalyticBridge
    (approximation : RationalComplexApproximation) : Prop where
  rotatedZeta_remainder : ∀ ordinate : ℚ,
    ‖hardyPhase (ordinate : ℝ) *
          riemannZeta (criticalPoint (ordinate : ℝ)) -
        approximation.value ordinate‖ ≤
      (approximation.error ordinate : ℝ)

/-- Exact restriction of a shared real-domain PT21 formula to the rational
ordinates accepted by this campaign. -/
structure FormulaBinding
    (approximation : RationalComplexApproximation)
    (formula : PT21EndpointApproximationDenotation.ComplexApproximation) :
    Prop where
  value_eq : ∀ ordinate : ℚ,
    formula.value (ordinate : ℝ) = approximation.value ordinate
  error_eq : ∀ ordinate : ℚ,
    formula.error (ordinate : ℝ) =
      (approximation.error ordinate : ℝ)

/-- Reuse one analytic PT21 endpoint theorem for the low-head rational
campaign when both programs implement the same exact formula. -/
theorem AnalyticBridge.ofPT21
    {approximation : RationalComplexApproximation}
    {formula : PT21EndpointApproximationDenotation.ComplexApproximation}
    (binding : FormulaBinding approximation formula)
    (bridge : PT21EndpointApproximationDenotation.ComplexAnalyticBridge
      formula) : AnalyticBridge approximation where
  rotatedZeta_remainder := by
    intro ordinate
    simpa only [← binding.value_eq ordinate, ← binding.error_eq ordinate]
      using bridge.rotatedZeta_remainder (ordinate : ℝ)

/-- Real projection loses no rigor: coordinate error is bounded by complex
norm error. -/
theorem AnalyticBridge.toReal
    {approximation : RationalComplexApproximation}
    (bridge : AnalyticBridge approximation) :
    RationalApproximation.AnalyticBridge approximation.realProjection where
  rotatedZeta_remainder := by
    intro ordinate
    let difference : ℂ :=
      hardyPhase (ordinate : ℝ) *
          riemannZeta (criticalPoint (ordinate : ℝ)) -
        approximation.value ordinate
    have hre := Complex.abs_re_le_norm difference
    have hnorm := bridge.rotatedZeta_remainder ordinate
    have hcoordinate :
        |rotatedZetaRe (ordinate : ℝ) -
            (approximation.re ordinate : ℝ)| ≤ ‖difference‖ := by
      simpa [difference, rotatedZetaRe, value, Real.norm_eq_abs] using hre
    exact hcoordinate.trans hnorm

end RationalComplexApproximation

/-- Executable finite check that the decoded binary64 interval contains the
complete exact-rational approximation ball. -/
def rawIntervalCheckBallAt (raw : RawIntervalValues)
    (approximation : RationalApproximation) (ordinate : ℚ) : Bool :=
  raw.check && decide
    (0 ≤ approximation.error ordinate ∧
      raw.decoded.lo ≤ approximation.lower ordinate ∧
      approximation.upper ordinate ≤ raw.decoded.hi)

theorem rawIntervalCheckBallAt_components
    {raw : RawIntervalValues} {approximation : RationalApproximation}
    {ordinate : ℚ}
    (hcheck : rawIntervalCheckBallAt raw approximation ordinate = true) :
    raw.check = true ∧
      0 ≤ approximation.error ordinate ∧
      raw.decoded.lo ≤ approximation.lower ordinate ∧
      approximation.upper ordinate ≤ raw.decoded.hi := by
  simpa only [rawIntervalCheckBallAt, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]
    using hcheck

/-- Source acceptance plus the static approximation theorem gives the exact
rotated-zeta containment needed by the Hardy-Z bridge. -/
theorem rawIntervalContainsRotatedZeta
    {raw : RawIntervalValues} {approximation : RationalApproximation}
    {ordinate : ℚ}
    (hcheck : rawIntervalCheckBallAt raw approximation ordinate = true)
    (analytic : RationalApproximation.AnalyticBridge approximation) :
    raw.decoded.ContainsReal (rotatedZetaRe (ordinate : ℝ)) := by
  have hcomponents := rawIntervalCheckBallAt_components hcheck
  have herror := analytic.rotatedZeta_remainder ordinate
  rcases abs_le.mp herror with ⟨hlower, hupper⟩
  constructor
  · have hcast : (raw.decoded.lo : ℝ) ≤
        (approximation.lower ordinate : ℝ) :=
      Rat.cast_le.mpr hcomponents.2.2.1
    rw [RationalApproximation.lower] at hcast
    push_cast at hcast
    exact hcast.trans (by linarith)
  · have hcast : (approximation.upper ordinate : ℝ) ≤
        (raw.decoded.hi : ℝ) :=
      Rat.cast_le.mpr hcomponents.2.2.2
    rw [RationalApproximation.upper] at hcast
    push_cast at hcast
    have hzetaUpper : rotatedZetaRe (ordinate : ℝ) ≤
        (approximation.value ordinate : ℝ) +
          (approximation.error ordinate : ℝ) := by
      linarith
    exact hzetaUpper.trans hcast

/-! ## A bounded row-shard program -/

/-- The direct rational bracket denoted by the fixed table and raw endpoint
primitive. -/
def bracketAt (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : RationalBracket := {
  lower := (table.entries index).toCell.lower
  upper := (table.entries index).toCell.upper
  lowerValue := primitive.decoded (table.entries index).toCell.lower
  upperValue := primitive.decoded (table.entries index).toCell.upper
}

def endpointFamily (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive) :
    RationalBracketFamily ZetaHeadSourceSemantics.sourceCount where
  entries := bracketAt table primitive

/-- Optional global index for one of the 128 positions owned by a shard.  The
last shard returns `none` for its unused tail positions. -/
def headShardRequest (shard : Fin headShardCount)
    (offset : Fin headShardRows) :
    Option (Fin ZetaHeadSourceSemantics.sourceCount) :=
  let value := shard.val * headShardRows + offset.val
  if h : value < ZetaHeadSourceSemantics.sourceCount then
    some ⟨value, h⟩
  else none

/-- Canonical local position of a global row. -/
def headOffsetOfIndex
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : Fin headShardRows :=
  ⟨index.val % headShardRows, Nat.mod_lt _ (by norm_num [headShardRows])⟩

/-- The quotient/remainder partition covers every global row exactly in its
canonical shard. -/
theorem headShardRequest_own
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    headShardRequest (headShardOfIndex index) (headOffsetOfIndex index) =
      some index := by
  have hvalue :
      (headShardOfIndex index).val * headShardRows +
          (headOffsetOfIndex index).val = index.val := by
    change index.val / headShardRows * headShardRows +
      index.val % headShardRows = index.val
    simpa only [Nat.mul_comm] using
      (Nat.div_add_mod index.val headShardRows)
  simp only [headShardRequest]
  split
  · rename_i h
    apply congrArg some
    apply Fin.ext
    simp only [hvalue]
  · rename_i h
    exact (h (hvalue.trans_lt index.isLt)).elim

/-- Conversely, every live request belongs to the shard which issued it.
Together with `headShardRequest_own`, this proves exact coverage without
overlap. -/
theorem headShardRequest_owner
    {shard : Fin headShardCount} {offset : Fin headShardRows}
    {index : Fin ZetaHeadSourceSemantics.sourceCount}
    (hrequest : headShardRequest shard offset = some index) :
    headShardOfIndex index = shard := by
  simp only [headShardRequest] at hrequest
  split at hrequest
  · rename_i hlt
    have hvalue :
        index.val = shard.val * headShardRows + offset.val := by
      exact congrArg Fin.val (Option.some.inj hrequest) |>.symm
    apply Fin.ext
    change index.val / headShardRows = shard.val
    rw [hvalue]
    have hdivision :
        (shard.val * headShardRows + offset.val) / headShardRows =
          shard.val + offset.val / headShardRows := by
      simpa only [Nat.mul_comm] using
        (Nat.mul_add_div (by norm_num [headShardRows]) shard.val offset.val)
    rw [hdivision, Nat.div_eq_of_lt offset.isLt, Nat.add_zero]
  · simp at hrequest

/-- A shard cannot issue the same live global request from two local
positions.  Together with `headShardRequest_own` and
`headShardRequest_owner`, this gives exact coverage and disjointness of the
176 bounded request sets. -/
theorem headShardRequest_offset_injective
    {shard : Fin headShardCount}
    {left right : Fin headShardRows}
    {index : Fin ZetaHeadSourceSemantics.sourceCount}
    (hleft : headShardRequest shard left = some index)
    (hright : headShardRequest shard right = some index) :
    left = right := by
  have hleftValue :
      index.val = shard.val * headShardRows + left.val := by
    simp only [headShardRequest] at hleft
    split at hleft
    · exact congrArg Fin.val (Option.some.inj hleft) |>.symm
    · simp at hleft
  have hrightValue :
      index.val = shard.val * headShardRows + right.val := by
    simp only [headShardRequest] at hright
    split at hright
    · exact congrArg Fin.val (Option.some.inj hright) |>.symm
    · simp at hright
  apply Fin.ext
  omega

/-- Successor used by the linear family-order check. -/
def nextIndex (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    Option (Fin ZetaHeadSourceSemantics.sourceCount) :=
  if h : index.val + 1 < ZetaHeadSourceSemantics.sourceCount then
    some ⟨index.val + 1, h⟩
  else none

def SuccessorSeparated
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : Prop :=
  match nextIndex index with
  | none => True
  | some next => (bracketAt table primitive index).upper <
      (bracketAt table primitive next).lower

instance (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    Decidable (SuccessorSeparated table primitive index) := by
  unfold SuccessorSeparated
  split <;> infer_instance

/-- All finite checks owned by one row.  Endpoint approximation, strict sign,
range, and the comparison with the next row are executed together. -/
def HeadPointAccepted
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) : Prop :=
  rawIntervalCheckBallAt
      (primitive (table.entries index).toCell.lower) approximation
        (table.entries index).toCell.lower = true ∧
    rawIntervalCheckBallAt
      (primitive (table.entries index).toCell.upper) approximation
        (table.entries index).toCell.upper = true ∧
    (bracketAt table primitive index).IsValid ∧
    SuccessorSeparated table primitive index ∧
    0 < (table.entries index).toCell.lower ∧
    (table.entries index).toCell.upper ≤ (20_000 : ℚ)

instance (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    Decidable (HeadPointAccepted table primitive approximation index) := by
  unfold HeadPointAccepted
  infer_instance

/-- Exact proposition checked by one bounded shard program. -/
def HeadShardAccepted
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount) : Prop :=
  ∀ offset : Fin headShardRows,
    match headShardRequest shard offset with
    | none => True
    | some index => HeadPointAccepted table primitive approximation index

instance (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount) :
    Decidable (HeadShardAccepted table primitive approximation shard) := by
  unfold HeadShardAccepted
  letI : DecidablePred (fun offset : Fin headShardRows =>
      match headShardRequest shard offset with
      | none => True
      | some index =>
          HeadPointAccepted table primitive approximation index) :=
    fun offset => by
      cases hrequest : headShardRequest shard offset with
      | none => simpa only [hrequest] using instDecidableTrue
      | some index =>
          simpa only [hrequest] using
            (inferInstance : Decidable
              (HeadPointAccepted table primitive approximation index))
  exact Fintype.decidableForallFintype

def headShardCheck
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount) : Bool :=
  decide (HeadShardAccepted table primitive approximation shard)

@[simp] theorem headShardCheck_eq_true
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {shard : Fin headShardCount} :
    headShardCheck table primitive approximation shard = true ↔
      HeadShardAccepted table primitive approximation shard := by
  simp [headShardCheck]

theorem HeadShardAccepted.point
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    (accepted : ∀ shard : Fin headShardCount,
      HeadShardAccepted table primitive approximation shard)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    HeadPointAccepted table primitive approximation index := by
  have h := accepted (headShardOfIndex index) (headOffsetOfIndex index)
  rw [headShardRequest_own index] at h
  exact h

def headShardContractId (shard : Fin headShardCount) : String :=
  "sparkinterval.ternary-goldbach.platt-head.endpoint-shard.v1." ++
    toString shard.val

/-- One compile-time-indexed, at-most-128-row deterministic source program. -/
def headShardProgram
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount) : Program where
  contractId := headShardContractId shard
  run := fun inputBytes =>
    if inputBytes = ZetaHeadCompactChecker.canonicalInputBytes then
      if headShardCheck table primitive approximation shard then
        .returned ZetaHeadCompactChecker.canonicalResultBytes
      else .rejected 2
    else .rejected 1

/-- Explicit three-event relation presented to a Clight refinement for one
head shard.  It contains only canonical byte I/O and the bounded rational
checker. -/
def HeadShardSuccessfulEvaluation
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount)
    (inputBytes outputBytes : ByteArray) : Prop :=
  inputBytes = ZetaHeadCompactChecker.canonicalInputBytes ∧
    outputBytes = ZetaHeadCompactChecker.canonicalResultBytes ∧
    HeadShardAccepted table primitive approximation shard

theorem headShardProgram_successBehavior_iff
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount) (inputBytes outputBytes : ByteArray) :
    (headShardProgram table primitive approximation shard).successBehavior
        inputBytes outputBytes ↔
      HeadShardSuccessfulEvaluation table primitive approximation shard
        inputBytes outputBytes := by
  constructor
  · intro returned
    simp only [Program.successBehavior, headShardProgram] at returned
    by_cases hinput :
        inputBytes = ZetaHeadCompactChecker.canonicalInputBytes
    · simp only [hinput] at returned
      cases hcheck : headShardCheck table primitive approximation shard with
      | false => simp [hcheck] at returned
      | true =>
          have houtput :
              ZetaHeadCompactChecker.canonicalResultBytes = outputBytes := by
            simpa [hcheck] using returned
          exact ⟨hinput, houtput.symm, headShardCheck_eq_true.mp hcheck⟩
    · simp [hinput] at returned
  · rintro ⟨rfl, rfl, accepted⟩
    simp [Program.successBehavior, headShardProgram,
      headShardCheck_eq_true.mpr accepted]

theorem headShardAccepted_of_returned
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {shard : Fin headShardCount}
    (returned :
      (headShardProgram table primitive approximation shard).run
          ZetaHeadCompactChecker.canonicalInputBytes =
        .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    HeadShardAccepted table primitive approximation shard := by
  simp only [headShardProgram] at returned
  cases hcheck : headShardCheck table primitive approximation shard with
  | false => simp [hcheck] at returned
  | true => exact headShardCheck_eq_true.mp hcheck

/-! ## The independent right-flank/Turing program -/

/-- Finite acceptance of the Turing packet plus approximation-ball checks for
every dependent right-flank endpoint. -/
def PacketBallAccepted
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (packet : UpperPacket) : Prop :=
  PacketAccepted primitive packet ∧
    ∀ index,
      rawIntervalCheckBallAt
          (primitive (packet.coordinates.lower index)) approximation
            (packet.coordinates.lower index) = true ∧
        rawIntervalCheckBallAt
          (primitive (packet.coordinates.upper index)) approximation
            (packet.coordinates.upper index) = true

instance (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation) (packet : UpperPacket) :
    Decidable (PacketBallAccepted primitive approximation packet) := by
  unfold PacketBallAccepted
  infer_instance

def packetBallCheck (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation) (packet : UpperPacket) : Bool :=
  decide (PacketBallAccepted primitive approximation packet)

@[simp] theorem packetBallCheck_eq_true
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation} {packet : UpperPacket} :
    packetBallCheck primitive approximation packet = true ↔
      PacketBallAccepted primitive approximation packet := by
  simp [packetBallCheck]

def packetContractId : String :=
  "sparkinterval.ternary-goldbach.platt-head.upper-packet.v1"

def packetProgram (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (generatePacket : UpperPacketGenerator) : Program where
  contractId := packetContractId
  run := fun inputBytes =>
    if inputBytes = ZetaHeadCompactChecker.canonicalInputBytes then
      match generatePacket () with
      | none => .rejected 2
      | some packet =>
          if packetBallCheck primitive approximation packet then
            .returned ZetaHeadCompactChecker.canonicalResultBytes
          else .rejected 3
    else .rejected 1

/-- Explicit finite source relation for the right-flank/Turing provider. -/
def PacketSuccessfulEvaluation
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (generatePacket : UpperPacketGenerator)
    (inputBytes outputBytes : ByteArray) : Prop :=
  inputBytes = ZetaHeadCompactChecker.canonicalInputBytes ∧
    outputBytes = ZetaHeadCompactChecker.canonicalResultBytes ∧
    ∃ packet, generatePacket () = some packet ∧
      PacketBallAccepted primitive approximation packet

theorem packetProgram_successBehavior_iff
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (generatePacket : UpperPacketGenerator)
    (inputBytes outputBytes : ByteArray) :
    (packetProgram primitive approximation generatePacket).successBehavior
        inputBytes outputBytes ↔
      PacketSuccessfulEvaluation primitive approximation generatePacket
        inputBytes outputBytes := by
  constructor
  · intro returned
    simp only [Program.successBehavior, packetProgram] at returned
    by_cases hinput :
        inputBytes = ZetaHeadCompactChecker.canonicalInputBytes
    · simp only [hinput] at returned
      cases hgenerate : generatePacket () with
      | none => simp [hgenerate] at returned
      | some packet =>
          cases hcheck : packetBallCheck primitive approximation packet with
          | false => simp [hgenerate, hcheck] at returned
          | true =>
              have houtput :
                  ZetaHeadCompactChecker.canonicalResultBytes = outputBytes := by
                simpa [hgenerate, hcheck] using returned
              exact ⟨hinput, houtput.symm, packet, hgenerate,
                packetBallCheck_eq_true.mp hcheck⟩
    · simp [hinput] at returned
  · rintro ⟨rfl, rfl, packet, hgenerate, accepted⟩
    simp [Program.successBehavior, packetProgram, hgenerate,
      packetBallCheck_eq_true.mpr accepted]

structure CheckedPacket (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (generatePacket : UpperPacketGenerator) : Type where
  packet : UpperPacket
  generated : generatePacket () = some packet
  accepted : PacketBallAccepted primitive approximation packet

def checkedPacket_of_returned
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {generatePacket : UpperPacketGenerator}
    (returned : (packetProgram primitive approximation generatePacket).run
          ZetaHeadCompactChecker.canonicalInputBytes =
        .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    CheckedPacket primitive approximation generatePacket := by
  simp only [packetProgram] at returned
  cases hgenerate : generatePacket () with
  | none => simp [hgenerate] at returned
  | some packet =>
      cases hcheck : packetBallCheck primitive approximation packet with
      | false => simp [hgenerate, hcheck] at returned
      | true =>
          exact ⟨packet, hgenerate, packetBallCheck_eq_true.mp hcheck⟩

namespace CheckedPacket

theorem flankEndpointDenotation
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {generatePacket : UpperPacketGenerator}
    (checked : CheckedPacket primitive approximation generatePacket)
    (analytic : RationalApproximation.AnalyticBridge approximation) :
    (checked.packet.flank primitive).EndpointDenotation := by
  constructor
  intro index
  rw [RationalBracket.EnclosesEndpoints,
    ← ZetaHeadOperationalProducerDenotation.rotatedZetaRe_eq_hardyZ]
  exact ⟨rawIntervalContainsRotatedZeta
      (checked.accepted.2 index).1 analytic,
    rawIntervalContainsRotatedZeta
      (checked.accepted.2 index).2 analytic⟩

end CheckedPacket

/-! ## Ordinary CompCert/source refinement and signed-run carriers -/

abbrev IOBehavior := SparkInterval.Execution.Architecture.X86ELF.IOBehavior
abbrev BehaviorRefines :=
  SparkInterval.Execution.Architecture.X86ELF.BehaviorRefines

/-- Universal linked-image/CompCert/Clight refinement to one exact finite
source program. -/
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

/-! ## Exact machine/compiler-chain adapter -/

/-- Architecture-neutral contract whose accepted byte relation is exactly
this deterministic program's successful return relation.  This definition
contains no endpoint, zeta, or counting proposition. -/
def exactProgramNativeChecker (program : Program) : NativeCheckerSemantics where
  checkerId := program.contractId
  accepts := program.successBehavior

/-- The deterministic program refines its exact byte contract by identity. -/
theorem refinesExactProgramNativeChecker (program : Program) :
    RefinesNativeChecker program (exactProgramNativeChecker program) where
  contractId := rfl
  successful := fun returned => returned

/-- Full measured-ELF/ISA/assembler/CompCert/Clight refinement for one exact
deterministic endpoint program.  The final contract is only that program's
successful byte behavior; analytic facts are not fields of this package. -/
structure MachineCompilerChain
    (program : Program)
    (scheme : MeasurementScheme)
    (model : PureEntryModel)
    (executable : MeasuredBlob)
    (entryPoint : String) : Type 1 where
  chain : PureEntryRefinementChain scheme model
    (exactProgramNativeChecker program)
    executable entryPoint

namespace MachineCompilerChain

/-- Forget only the exact ELF/ISA prefix while retaining the same linked
image, CompCert Asm, and Clight behaviors. -/
def toCompilerChain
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

/-- Exact ELF loading and every formal ISA trace reach this program's byte
return relation. -/
theorem architectureRefinement
    {program : Program}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompilerChain program scheme model executable
      entryPoint) :
    ArchitectureRefinesNativeChecker scheme model.toArchitectureSemantics
      (exactProgramNativeChecker program) executable entryPoint :=
  machine.chain.architectureRefinement

/-- A formal architecture execution with exact image/entry-point bindings
produces the corresponding deterministic source byte behavior. -/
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
  machine.architectureRefinement.accepts_of_execution executableBound
    entryPointBound execution

end MachineCompilerChain

/-- Preferred CompCert chain for a head shard: Clight proves the explicit
bounded finite relation rather than an opaque mathematical postcondition. -/
structure HeadShardCompilerChain
    (table : ZetaHeadSourceSemantics.Q128CellTable)
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (shard : Fin headShardCount)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToFinite : BehaviorRefines clightBehavior
    (HeadShardSuccessfulEvaluation table primitive approximation shard)

namespace HeadShardCompilerChain

theorem toCompilerChain
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {shard : Fin headShardCount}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : HeadShardCompilerChain table primitive approximation shard
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompilerChain (headShardProgram table primitive approximation shard)
      linkedImageBehavior compCertAsmBehavior clightBehavior where
  assemblerLinker := chain.assemblerLinker
  compCert := chain.compCert
  clightToLean := by
    intro inputBytes outputBytes returned
    exact (headShardProgram_successBehavior_iff table primitive approximation
      shard inputBytes outputBytes).2 (chain.clightToFinite returned)

end HeadShardCompilerChain

/-- Preferred CompCert chain for the right-flank/Turing packet program. -/
structure PacketCompilerChain
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (generatePacket : UpperPacketGenerator)
    (linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior) :
    Prop where
  assemblerLinker :
    BehaviorRefines linkedImageBehavior compCertAsmBehavior
  compCert : BehaviorRefines compCertAsmBehavior clightBehavior
  clightToFinite : BehaviorRefines clightBehavior
    (PacketSuccessfulEvaluation primitive approximation generatePacket)

namespace PacketCompilerChain

theorem toCompilerChain
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {generatePacket : UpperPacketGenerator}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : PacketCompilerChain primitive approximation generatePacket
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompilerChain (packetProgram primitive approximation generatePacket)
      linkedImageBehavior compCertAsmBehavior clightBehavior where
  assemblerLinker := chain.assemblerLinker
  compCert := chain.compCert
  clightToLean := by
    intro inputBytes outputBytes returned
    exact (packetProgram_successBehavior_iff primitive approximation
      generatePacket inputBytes outputBytes).2 (chain.clightToFinite returned)

end PacketCompilerChain

namespace MachineCompilerChain

/-- For a head image, the exact-program machine chain exposes the explicit
bounded finite relation expected at the Clight boundary. -/
def toHeadShardCompilerChain
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {shard : Fin headShardCount}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompilerChain
      (headShardProgram table primitive approximation shard)
      scheme model executable entryPoint) :
    HeadShardCompilerChain table primitive approximation shard
      machine.chain.linkedImageBehavior machine.chain.compCertAsmBehavior
      machine.chain.clightBehavior where
  assemblerLinker := machine.chain.assemblerLinker
  compCert := machine.chain.compCert
  clightToFinite := by
    intro inputBytes outputBytes returned
    exact (headShardProgram_successBehavior_iff table primitive approximation
      shard inputBytes outputBytes).1
        (machine.chain.vstAndNeutralContract returned)

/-- For the packet image, the exact-program machine chain exposes the
explicit generator/checker relation expected at the Clight boundary. -/
def toPacketCompilerChain
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {generatePacket : UpperPacketGenerator}
    {scheme : MeasurementScheme} {model : PureEntryModel}
    {executable : MeasuredBlob} {entryPoint : String}
    (machine : MachineCompilerChain
      (packetProgram primitive approximation generatePacket)
      scheme model executable entryPoint) :
    PacketCompilerChain primitive approximation generatePacket
      machine.chain.linkedImageBehavior machine.chain.compCertAsmBehavior
      machine.chain.clightBehavior where
  assemblerLinker := machine.chain.assemblerLinker
  compCert := machine.chain.compCert
  clightToFinite := by
    intro inputBytes outputBytes returned
    exact (packetProgram_successBehavior_iff primitive approximation
      generatePacket inputBytes outputBytes).1
        (machine.chain.vstAndNeutralContract returned)

end MachineCompilerChain

/-- One signed linked-image execution of an exact deterministic source
program.  The run field is computation-only. -/
structure CompiledRun (program : Program) : Type 1 where
  linkedImageBehavior : IOBehavior
  compCertAsmBehavior : IOBehavior
  clightBehavior : IOBehavior
  chain : CompilerChain program linkedImageBehavior compCertAsmBehavior
    clightBehavior
  returned : linkedImageBehavior
    ZetaHeadCompactChecker.canonicalInputBytes
    ZetaHeadCompactChecker.canonicalResultBytes

namespace CompiledRun

theorem sourceReturned
    {program : Program} (run : CompiledRun program) :
    program.run ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes :=
  run.chain.linkedImage_refines_source run.returned

/-- Repackage an already proved exact source return for use by the common
campaign-assembly lemmas.  All three intermediate behaviors are the source
behavior itself, so this constructor introduces no compiler or execution
claim.  Its purpose is only to avoid duplicating the endpoint/Turing assembly
proof for the independently sharded receipt interface below. -/
def ofSourceReturned
    {program : Program}
    (returned : program.run ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes) :
    CompiledRun program where
  linkedImageBehavior := program.successBehavior
  compCertAsmBehavior := program.successBehavior
  clightBehavior := program.successBehavior
  chain := {
    assemblerLinker := fun h => h
    compCert := fun h => h
    clightToLean := fun h => h
  }
  returned := returned

end CompiledRun

/-- Static compiler/linker refinement for one source program.  This carrier
contains no successful execution. -/
structure CompiledProgram (program : Program) : Type 1 where
  linkedImageBehavior : IOBehavior
  compCertAsmBehavior : IOBehavior
  clightBehavior : IOBehavior
  chain : CompilerChain program linkedImageBehavior compCertAsmBehavior
    clightBehavior

namespace CompiledProgram

def ofHeadShardChain
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {shard : Fin headShardCount}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : HeadShardCompilerChain table primitive approximation shard
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompiledProgram
      (headShardProgram table primitive approximation shard) where
  linkedImageBehavior := linkedImageBehavior
  compCertAsmBehavior := compCertAsmBehavior
  clightBehavior := clightBehavior
  chain := chain.toCompilerChain

def ofPacketChain
    {primitive : RawEndpointPrimitive}
    {approximation : RationalApproximation}
    {generatePacket : UpperPacketGenerator}
    {linkedImageBehavior compCertAsmBehavior clightBehavior : IOBehavior}
    (chain : PacketCompilerChain primitive approximation generatePacket
      linkedImageBehavior compCertAsmBehavior clightBehavior) :
    CompiledProgram
      (packetProgram primitive approximation generatePacket) where
  linkedImageBehavior := linkedImageBehavior
  compCertAsmBehavior := compCertAsmBehavior
  clightBehavior := clightBehavior
  chain := chain.toCompilerChain

/-- The exact computation-only proposition a signature or attestation may
supply for a statically fixed compiled program. -/
def SignedRun {program : Program} (compiled : CompiledProgram program) : Prop :=
  compiled.linkedImageBehavior
    ZetaHeadCompactChecker.canonicalInputBytes
    ZetaHeadCompactChecker.canonicalResultBytes

def toCompiledRun
    {program : Program} (compiled : CompiledProgram program)
    (run : compiled.SignedRun) : CompiledRun program where
  linkedImageBehavior := compiled.linkedImageBehavior
  compCertAsmBehavior := compiled.compCertAsmBehavior
  clightBehavior := compiled.clightBehavior
  chain := compiled.chain
  returned := run

end CompiledProgram

/-! ## Measured-program carrier -/

/-- Static identity and complete machine/compiler refinement for one exact
deterministic program.  It contains no successful run. -/
structure MachineCompiledProgram (program : Program) : Type 1 where
  scheme : MeasurementScheme
  model : PureEntryModel
  executable : MeasuredBlob
  entryPoint : String
  machine : MachineCompilerChain program scheme model executable entryPoint

namespace MachineCompiledProgram

/-- The linked-image compiler package obtained from the stronger exact
machine package. -/
def toCompiledProgram
    {program : Program} (compiled : MachineCompiledProgram program) :
    CompiledProgram program where
  linkedImageBehavior := compiled.machine.chain.linkedImageBehavior
  compCertAsmBehavior := compiled.machine.chain.compCertAsmBehavior
  clightBehavior := compiled.machine.chain.clightBehavior
  chain := compiled.machine.toCompilerChain

/-- Computation-only proposition for a canonical execution of the exact
measured program.  It binds the complete executable, entry point, input, and
output bytes before exposing the formal architecture execution. -/
def CanonicalExecution
    {program : Program} (compiled : MachineCompiledProgram program) : Prop :=
  ∃ run : MeasuredRun,
    run.executable = compiled.executable ∧
      run.entryPoint = compiled.entryPoint ∧
      run.input.bytes = ZetaHeadCompactChecker.canonicalInputBytes ∧
      run.output.bytes = ZetaHeadCompactChecker.canonicalResultBytes ∧
      ArchitectureExecution compiled.scheme
        compiled.model.toArchitectureSemantics run

/-- Exact machine execution reaches the canonical deterministic-source
return.  No endpoint or analytic proposition occurs in the premise. -/
theorem sourceReturned_of_canonicalExecution
    {program : Program} (compiled : MachineCompiledProgram program)
    (execution : compiled.CanonicalExecution) :
    program.run ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes := by
  rcases execution with
    ⟨run, executableBound, entryPointBound, inputBound, outputBound,
      architectureExecution⟩
  have returned := compiled.machine.sourceBehavior_of_execution
    executableBound entryPointBound architectureExecution
  exact inputBound ▸ outputBound ▸ returned

end MachineCompiledProgram

/-! ## Direct assembly to the literal source theorem -/

/-- Static source identity.  No successful run or pointwise finite endpoint
theorem occurs in this structure. -/
structure StaticSource
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  primitive : RawEndpointPrimitive
  approximation : RationalApproximation
  analytic : RationalApproximation.AnalyticBridge approximation
  generatePacket : UpperPacketGenerator
  theta : ℝ → ℝ
  S : ℝ → ℝ
  phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta
  counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S

namespace StaticSource

/-- Preferred constructor for the one-sided counting law.  The error function
is fixed definitionally to `N - theta/pi - 1`; its RVM identity and interval
integrability are proved in Lean.  Thus callers provide only continuity of
the selected phase and Trudgian's averaged bound for that exact function,
rather than a freely chosen `S` and three redundant analytic fields. -/
def ofCanonicalCounting
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (primitive : RawEndpointPrimitive)
    (approximation : RationalApproximation)
    (analytic : RationalApproximation.AnalyticBridge approximation)
    (generatePacket : UpperPacketGenerator)
    (theta : ℝ → ℝ)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (continuousTheta : Continuous theta)
    (trudgian : TrudgianAveragedSBound
      (PT21OneSidedTuringDenotation.positiveCountingError theta)) :
    StaticSource table where
  primitive := primitive
  approximation := approximation
  analytic := analytic
  generatePacket := generatePacket
  theta := theta
  S := PT21OneSidedTuringDenotation.positiveCountingError theta
  phase := phase
  counting :=
    PT21OneSidedTuringDenotation.PositiveCountingBridge.ofContinuousTheta
      continuousTheta trudgian

/-- Constructor for the common case in which the source first proves a
complex norm enclosure and retains its real coordinate. -/
def ofComplex
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (primitive : RawEndpointPrimitive)
    (approximation : RationalComplexApproximation)
    (analytic : RationalComplexApproximation.AnalyticBridge approximation)
    (generatePacket : UpperPacketGenerator)
    (theta S : ℝ → ℝ)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (counting : PT21OneSidedTuringDenotation.PositiveCountingBridge theta S) :
    StaticSource table where
  primitive := primitive
  approximation := approximation.realProjection
  analytic := analytic.toReal
  generatePacket := generatePacket
  theta := theta
  S := S
  phase := phase
  counting := counting

/-- Complex-form specialization of `ofCanonicalCounting`.  This is the
smallest preferred static source package for an evaluator whose finite
formula is naturally complex before Hardy-Z projection. -/
def ofComplexCanonicalCounting
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (primitive : RawEndpointPrimitive)
    (approximation : RationalComplexApproximation)
    (analytic : RationalComplexApproximation.AnalyticBridge approximation)
    (generatePacket : UpperPacketGenerator)
    (theta : ℝ → ℝ)
    (phase : PT21SourceScalarDenotation.PhaseApproximationBridge theta)
    (continuousTheta : Continuous theta)
    (trudgian : TrudgianAveragedSBound
      (PT21OneSidedTuringDenotation.positiveCountingError theta)) :
    StaticSource table :=
  ofCanonicalCounting primitive approximation.realProjection analytic.toReal
    generatePacket theta phase continuousTheta trudgian

end StaticSource

/-- Exactly 176 bounded endpoint signatures plus one small packet signature. -/
structure CompiledCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  head : ∀ shard : Fin headShardCount,
    CompiledRun
      (headShardProgram table source.primitive source.approximation shard)
  packet : CompiledRun
    (packetProgram source.primitive source.approximation source.generatePacket)

/-- Exact source-level returns for all independently runnable programs in the
campaign.  This is the mathematical conclusion of the compiler refinements,
not an attestation proposition: every field is an equation for the fixed
deterministic Lean program. -/
structure SuccessfulSourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Prop where
  head : ∀ shard : Fin headShardCount,
    (headShardProgram table source.primitive source.approximation shard).run
        ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes
  packet :
    (packetProgram source.primitive source.approximation
        source.generatePacket).run
        ZetaHeadCompactChecker.canonicalInputBytes =
      .returned ZetaHeadCompactChecker.canonicalResultBytes

namespace SuccessfulSourceRuns

/-- Source returns may use the already-proved common assembly path without
pretending that a native image ran: `CompiledRun.ofSourceReturned` uses the
source behavior as every identity refinement layer. -/
def toCompiledCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (runs : SuccessfulSourceRuns source) : CompiledCampaign source where
  head := fun shard => CompiledRun.ofSourceReturned (runs.head shard)
  packet := CompiledRun.ofSourceReturned runs.packet

end SuccessfulSourceRuns

/-- Static compiler/linker campaign.  The endpoint formula, analytic bridge,
and every behavior-refinement arrow are fixed before any signature is
considered. -/
structure StaticCompiledCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  head : ∀ shard : Fin headShardCount,
    CompiledProgram
      (headShardProgram table source.primitive source.approximation shard)
  packet : CompiledProgram
    (packetProgram source.primitive source.approximation source.generatePacket)

/-- Strongest pre-run campaign: all 177 programs are pinned to exact measured
executables and universal ELF/ISA/assembler/CompCert/Clight refinements.  No
successful execution is a field. -/
structure StaticMachineCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    (source : StaticSource table) : Type 1 where
  head : ∀ shard : Fin headShardCount,
    MachineCompiledProgram
      (headShardProgram table source.primitive source.approximation shard)
  packet : MachineCompiledProgram
    (packetProgram source.primitive source.approximation source.generatePacket)

namespace StaticMachineCampaign

/-- Forget the exact architecture prefix and retain the identical compiler
behaviors used by the linked-image campaign. -/
def toStaticCompiledCampaign
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source) :
    StaticCompiledCampaign source where
  head := fun shard => (campaign.head shard).toCompiledProgram
  packet := campaign.packet.toCompiledProgram

/-- Exactly 176 canonical architecture executions and one canonical packet
execution.  These propositions mention only machine/image/byte execution. -/
def CanonicalExecutions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source) : Prop :=
  (∀ shard : Fin headShardCount,
      (campaign.head shard).CanonicalExecution) ∧
    campaign.packet.CanonicalExecution

/-- Transport each exact machine execution to its corresponding deterministic
source return. -/
theorem sourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source)
    (executions : campaign.CanonicalExecutions) :
    SuccessfulSourceRuns source where
  head := fun shard =>
    (campaign.head shard).sourceReturned_of_canonicalExecution
      (executions.1 shard)
  packet := campaign.packet.sourceReturned_of_canonicalExecution executions.2

end StaticMachineCampaign

namespace StaticCompiledCampaign

/-- Exactly the 176 head behaviors and one packet behavior that future
attestations must establish.  No mathematical proposition is embedded. -/
def SignedRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source) : Prop :=
  (∀ shard : Fin headShardCount, (campaign.head shard).SignedRun) ∧
    campaign.packet.SignedRun

def accepted
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source)
    (runs : campaign.SignedRuns) : CompiledCampaign source where
  head := fun shard => (campaign.head shard).toCompiledRun (runs.1 shard)
  packet := campaign.packet.toCompiledRun runs.2

/-- Every linked-image behavior is first transported through its fixed
compiler chain to the corresponding deterministic source equation.  This is
the per-shard denotation used by structured receipt campaigns. -/
theorem sourceRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source)
    (runs : campaign.SignedRuns) : SuccessfulSourceRuns source where
  head := fun shard =>
    (campaign.head shard).chain.linkedImage_refines_source (runs.1 shard)
  packet := campaign.packet.chain.linkedImage_refines_source runs.2

end StaticCompiledCampaign

namespace CompiledCampaign

theorem headAccepted
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ∀ shard : Fin headShardCount,
      HeadShardAccepted table source.primitive source.approximation shard :=
  fun shard => headShardAccepted_of_returned
    (campaign.head shard).sourceReturned

def checkedPacket
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    CheckedPacket source.primitive source.approximation
      source.generatePacket :=
  checkedPacket_of_returned campaign.packet.sourceReturned

theorem pointAccepted
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source)
    (index : Fin ZetaHeadSourceSemantics.sourceCount) :
    HeadPointAccepted table source.primitive source.approximation index :=
  HeadShardAccepted.point campaign.headAccepted index

theorem endpointEnclosures
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ∀ index,
      ((endpointFamily table source.primitive).entries index)
        |>.EnclosesEndpoints hardyZ := by
  intro index
  rw [RationalBracket.EnclosesEndpoints,
    ← ZetaHeadOperationalProducerDenotation.rotatedZetaRe_eq_hardyZ]
  have accepted := campaign.pointAccepted index
  exact ⟨rawIntervalContainsRotatedZeta accepted.1 source.analytic,
    rawIntervalContainsRotatedZeta accepted.2.1 source.analytic⟩

private theorem nextIndex_castSucc
    (index : Fin 22490) :
    nextIndex index.castSucc = some index.succ := by
  unfold nextIndex
  split
  · apply congrArg some
    apply Fin.ext
    rfl
  · rename_i h
    exact (h (by
      change index.val + 1 < ZetaHeadSourceSemantics.sourceCount
      simp only [ZetaHeadSourceSemantics.sourceCount]
      omega)).elim

theorem familyCheck
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    (endpointFamily table source.primitive).check = true := by
  change decide
    (endpointFamily table source.primitive).CheckCondition = true
  rw [decide_eq_true_eq]
  refine ⟨fun index => (campaign.pointAccepted index).2.2.1, ?_⟩
  intro index
  change Fin 22490 at index
  change (bracketAt table source.primitive index.castSucc).upper <
    (bracketAt table source.primitive index.succ).lower
  have hnext := (campaign.pointAccepted index.castSucc).2.2.2.1
  unfold SuccessorSeparated at hnext
  rw [nextIndex_castSucc index] at hnext
  exact hnext

theorem positiveRange
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ∀ index,
      0 < (((endpointFamily table source.primitive).entries index).lower : ℝ) ∧
        (((endpointFamily table source.primitive).entries index).upper : ℝ) ≤
          ZetaHeadSourceSemantics.sourceHeight := by
  intro index
  have hrange := (campaign.pointAccepted index).2.2.2.2
  constructor
  · exact_mod_cast hrange.1
  · change (((table.entries index).toCell.upper : ℚ) : ℝ) ≤
      ZetaHeadSourceSemantics.sourceHeight
    simpa [ZetaHeadSourceSemantics.sourceHeight] using
      (Rat.cast_le.mpr hrange.2)

theorem countUpperBridge
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ZetaHeadTuringMultiplicityDenotation.PositiveCountUpperSourceBridge
      ZetaHeadSourceSemantics.sourceCount := by
  let checked := campaign.checkedPacket
  let packetAccepted : PacketAccepted source.primitive checked.packet :=
    checked.accepted.1
  let inputs : ZetaHeadUpperTuringSourceDenotation.SourceInputs
      ZetaHeadSourceSemantics.sourceCount := {
    certificate := checked.packet.upper
    certificateChecked := packetAccepted.1
    scalarChecked := packetAccepted.2.1
    flank := checked.packet.flank source.primitive
    flankChecked := packetAccepted.2.2.1
    flankEndpoints := checked.flankEndpointDenotation source.analytic
    theta := source.theta
    S := source.S
    phase := source.phase
    counting := source.counting
    upperHeight := by
      rw [packetAccepted.2.2.2.1]
      rfl
    emittedCount := packetAccepted.2.2.2.2
  }
  exact inputs.toPositiveCountUpperSourceBridge

theorem slotCard
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    Fintype.card ZetaHeadSourceSemantics.ZeroSlot =
      ZetaHeadSourceSemantics.sourceCount :=
  slotCard_eq_sourceCount_of_checkedFamily
    (endpointFamily table source.primitive) campaign.familyCheck
    campaign.endpointEnclosures campaign.positiveRange
    campaign.countUpperBridge.zeroSlotCard_le

def checkedEvidence
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ZetaHeadSourceSemantics.CheckedQ128HeadEvidence table table.commitment := {
  commitment_eq := rfl
  checkedHead := {
    f := hardyZ
    model := hardyZModel ZetaHeadSourceSemantics.sourceHeight
    family := endpointFamily table source.primitive
    familyCheck := campaign.familyCheck
    endpointEnclosures := campaign.endpointEnclosures
    endpointsMatch := fun _ => ⟨rfl, rfl⟩
    positiveRange := campaign.positiveRange
    slotCard := campaign.slotCard
  }
}

/-- Signature-to-theorem capstone.  Its only run-dependent object is the
compiled campaign: 176 finite endpoint executions and one finite packet
execution. -/
theorem sourceClaim
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table} (campaign : CompiledCampaign source) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  ZetaHeadSourceSemantics.q128SourceClaim_of_checked_evidence
    campaign.checkedEvidence

end CompiledCampaign

namespace SuccessfulSourceRuns

/-- The exact 176 source returns and packet return suffice for the literal
table theorem.  No native execution is introduced here; callers establish
each equation separately through its statically fixed compiler chain. -/
theorem sourceClaim
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (runs : SuccessfulSourceRuns source) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  runs.toCompiledCampaign.sourceClaim

end SuccessfulSourceRuns

namespace StaticCompiledCampaign

/-- Clean static/signature split: after the source and all compiler
refinements are fixed, the conjunction of 177 computation-only linked-image
behaviors proves the exact table theorem. -/
theorem sourceClaim_of_signedRuns
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticCompiledCampaign source)
    (runs : campaign.SignedRuns) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  (campaign.sourceRuns runs).sourceClaim

end StaticCompiledCampaign

namespace StaticMachineCampaign

/-- Exact measured executions of the 177 fixed images prove the literal
Q128 table claim through the ordinary source-denotation chain. -/
theorem sourceClaim_of_canonicalExecutions
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {source : StaticSource table}
    (campaign : StaticMachineCampaign source)
    (executions : campaign.CanonicalExecutions) :
    ZetaHeadSourceSemantics.Q128SourceClaim table :=
  (campaign.sourceRuns executions).sourceClaim

end StaticMachineCampaign

end SparkInterval.TernaryGoldbach.ZetaHeadExecutableEndpointCampaign

end
