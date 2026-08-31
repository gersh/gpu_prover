/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadOperationalProducerDenotation

/-!
# Run-causal denotation for the Platt-head evaluator

`RawEvaluatorDenotation` is convenient when a source has one statically named
count computation.  An enriched atom02 producer instead computes and checks
its upper-Turing packet in the same run as its endpoint rows.  Its count
theorem should therefore depend on those returned bytes, rather than being an
unconditional field which a receipt could select independently.

This module supplies that smaller causal interface.  Endpoint correctness is
still universal over successful evaluator outputs.  The Turing bridge is
obtained only for the particular successfully parsed output.  The existing
fail-closed checker then proves `CheckedQ128HeadEvidence` exactly as before.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadCausalEvaluatorDenotation

open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open ZetaHeadOperationalProducerDenotation

/-- Universal source theorem for an enriched evaluator.  The count bridge is
causal in a concrete successful output and its parsed header value. -/
structure CausalRawEvaluatorDenotation
    (evaluateRaw : RawEvaluator)
    (table : ZetaHeadSourceSemantics.Q128CellTable) : Type where
  sourceValue : ℝ → ℝ
  finite : FiniteEndpointDenotation evaluateRaw table sourceValue
  analytic : EndpointAnalyticBridge sourceValue
  count : ∀ {raw : ByteArray} {transcript : Transcript},
    evaluateRaw () = some raw →
    parse raw = some transcript →
    TuringCountAnalyticBridge transcript.header.multiplicityCount

/-- The same finite-cardinality proof as the original operational producer,
but the upper Turing theorem is now obtained from this exact run. -/
def checkedEvidenceOfCausalRawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} {evaluateRaw : RawEvaluator}
    (denotation : CausalRawEvaluatorDenotation evaluateRaw table)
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
                checked.transcript.header.multiplicityCount :=
              (denotation.count hevaluate checked.parsed).zeroSlotCard_le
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

/-- Package the causal denotation as the existing exact source-program type,
so every compiler/ELF/Phala adapter remains reusable. -/
def sourceProgramOfCausalRawEvaluator
    {table : ZetaHeadSourceSemantics.Q128CellTable}
    {expectedCommitment : String} (evaluateRaw : RawEvaluator)
    (denotation : CausalRawEvaluatorDenotation evaluateRaw table) :
    SourceProgram table expectedCommitment where
  program := evaluatorProgram table expectedCommitment evaluateRaw
  produced := checkedEvidenceOfCausalRawEvaluator denotation

end SparkInterval.TernaryGoldbach.ZetaHeadCausalEvaluatorDenotation

end
