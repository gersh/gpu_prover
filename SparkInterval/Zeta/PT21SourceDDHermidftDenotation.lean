/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
import SparkInterval.Zeta.PT21SourceDDUnaryDenotation
import SparkInterval.Zeta.PT21SourceHermidftDenotation

/-!
# Raw DD refinement of PT21 Hermitian preprocessing

The theorem below follows the actual five-word call graph of
`dd_hermidft_preprocess`, including the exceptional endpoint, exact raw unary
operations, the explicit root-centre-norm argument, optional omega product,
and final addition.  It is pointwise and retains no runtime operation trace.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDHermidftDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD
open SparkInterval.Zeta.PT21SourceDDUnaryDenotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation
open SparkInterval.Zeta.PT21SourceHermidftDenotation

/-! ## Exact endpoint constants -/

private theorem decodeFinite_one :
    Binary64.decodeFinite 0x3ff0000000000000 = some (1 : ℚ) := by
  apply (Binary64.decodeFinite_eq_some_iff _ _).mpr
  norm_num [Binary64.wordLimit, Binary64.exponentBits,
    Binary64.fractionModulus, Binary64.exponentModulus,
    Binary64.exponentAllOnes, Binary64.finiteValue,
    Binary64.fractionBits, Binary64.signBit, Binary64.signThreshold]

private theorem decodeFinite_negOne :
    Binary64.decodeFinite 0xbff0000000000000 = some (-1 : ℚ) := by
  apply (Binary64.decodeFinite_eq_some_iff _ _).mpr
  norm_num [Binary64.wordLimit, Binary64.exponentBits,
    Binary64.fractionModulus, Binary64.exponentModulus,
    Binary64.exponentAllOnes, Binary64.finiteValue,
    Binary64.fractionBits, Binary64.signBit, Binary64.signThreshold]

def oneRawDD : RawDD := ⟨0x3ff0000000000000, 0⟩
def negOneRawDD : RawDD := ⟨0xbff0000000000000, 0⟩

@[simp] theorem oneRawDD_decode : oneRawDD.decode = some 1 := by
  simp [oneRawDD, RawDD.decode, decodeFinite_one, decodeFinite_zero]

@[simp] theorem negOneRawDD_decode : negOneRawDD.decode = some (-1) := by
  simp [negOneRawDD, RawDD.decode, decodeFinite_negOne, decodeFinite_zero]

def onePlusIRawDisk : RawDisk := ⟨oneRawDD, oneRawDD, 0⟩
def oneMinusIRawDisk : RawDisk := ⟨oneRawDD, negOneRawDD, 0⟩

@[simp] theorem onePlusIRawDisk_decode :
    onePlusIRawDisk.decode = some onePlusI := by
  simp [onePlusIRawDisk, RawDisk.decode, oneRawDD_decode,
    decodeFinite_zero, onePlusI]

@[simp] theorem oneMinusIRawDisk_decode :
    oneMinusIRawDisk.decode = some oneMinusI := by
  simp [oneMinusIRawDisk, RawDisk.decode, oneRawDD_decode,
    negOneRawDD_decode, decodeFinite_zero, oneMinusI]

/-! ## Static raw implementation and call graph -/

structure RawHermidftImplementation where
  primitives : PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation
  rootMulOutput : RawDisk → RawDisk → ℕ → RawDisk
  rootMulSafe : RawDisk → RawDisk → ℕ → Prop
  rootMulBinding : ∀ left right rightCenterNormBits,
    rootMulSafe left right rightCenterNormBits →
      PT21SourceDDPrimitiveDenotation.KnownRightNormMulCallBinding left right
        (rootMulOutput left right rightCenterNormBits)
        rightCenterNormBits

namespace RawHermidftImplementation

def ofPrimitives
    (primitives :
      PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation)
    (rootMultiply :
      PT21SourceDDPrimitiveDenotation.RawKnownRightNormMulImplementation) :
    RawHermidftImplementation where
  primitives := primitives
  rootMulOutput := rootMultiply.output
  rootMulSafe := rootMultiply.Safe
  rootMulBinding := rootMultiply.binding

end RawHermidftImplementation

/-- Literal raw call graph of one source worker. -/
def rawHermidftPreprocess {reducedLength : ℕ}
    (implementation : RawHermidftImplementation)
    (halfSpectrum : Fin (reducedLength + 1) → RawDisk)
    (roots : ℕ → RawDisk) (rootCenterNormBits : ℕ → ℕ)
    (omega : RawDisk) (index : Fin reducedLength) : RawDisk :=
  if index.val = 0 then
    let left := implementation.primitives.mulOutput
      (realProjectionRawDisk (halfSpectrum (halfSpectrumIndex index)))
      onePlusIRawDisk
    let right := implementation.primitives.mulOutput
      (realProjectionRawDisk
        (halfSpectrum (terminalSpectrumIndex reducedLength)))
      oneMinusIRawDisk
    implementation.primitives.addOutput left right
  else
    let value := halfSpectrum (halfSpectrumIndex index)
    let mirror := conjugateRawDisk
      (halfSpectrum (mirrorSpectrumIndex index))
    let pairSum := implementation.primitives.addOutput mirror value
    let unweightedDifference := timesIRawDisk
      (implementation.primitives.subOutput value mirror)
    let rootedDifference := implementation.rootMulOutput
      unweightedDifference (roots (index.val / 2))
      (rootCenterNormBits (index.val / 2))
    let pairDifference :=
      if index.val % 2 ≠ 0 then
        implementation.primitives.mulOutput rootedDifference omega
      else rootedDifference
    implementation.primitives.addOutput pairDifference pairSum

/-- Exact finite-domain guards for every rounded call made by one worker. -/
def HermidftSafe {reducedLength : ℕ}
    (implementation : RawHermidftImplementation)
    (halfSpectrum : Fin (reducedLength + 1) → RawDisk)
    (roots : ℕ → RawDisk) (rootCenterNormBits : ℕ → ℕ)
    (omega : RawDisk) : Prop :=
  ∀ index : Fin reducedLength,
    if index.val = 0 then
      let leftInput :=
        realProjectionRawDisk (halfSpectrum (halfSpectrumIndex index))
      let rightInput := realProjectionRawDisk
        (halfSpectrum (terminalSpectrumIndex reducedLength))
      let left := implementation.primitives.mulOutput leftInput onePlusIRawDisk
      let right :=
        implementation.primitives.mulOutput rightInput oneMinusIRawDisk
      implementation.primitives.mulSafe leftInput onePlusIRawDisk ∧
      implementation.primitives.mulSafe rightInput oneMinusIRawDisk ∧
      implementation.primitives.addSafe left right
    else
      let value := halfSpectrum (halfSpectrumIndex index)
      let mirror := conjugateRawDisk
        (halfSpectrum (mirrorSpectrumIndex index))
      let pairSum := implementation.primitives.addOutput mirror value
      let difference := implementation.primitives.subOutput value mirror
      let unweightedDifference := timesIRawDisk difference
      let root := roots (index.val / 2)
      let normBits := rootCenterNormBits (index.val / 2)
      let rootedDifference := implementation.rootMulOutput
        unweightedDifference root normBits
      let pairDifference := if index.val % 2 ≠ 0 then
        implementation.primitives.mulOutput rootedDifference omega
        else rootedDifference
      implementation.primitives.addSafe mirror value ∧
      implementation.primitives.subSafe value mirror ∧
      implementation.rootMulSafe unweightedDifference root normBits ∧
      (index.val % 2 ≠ 0 →
        implementation.primitives.mulSafe rootedDifference omega) ∧
      implementation.primitives.addSafe pairDifference pairSum

/-- Complete raw worker denotation, from five-word input containment to the
exact Hermitian-preprocessing expression. -/
theorem rawHermidftPreprocess_contains {reducedLength : ℕ}
    {implementation : RawHermidftImplementation}
    {halfSpectrumRaw : Fin (reducedLength + 1) → RawDisk}
    {halfSpectrumDisks : Fin (reducedLength + 1) → ComplexDisk}
    {exactHalfSpectrum : Fin (reducedLength + 1) → ℂ}
    {rootRaw : ℕ → RawDisk} {rootDisks : ℕ → ComplexDisk}
    {roots : ℕ → ℂ} {rootCenterNormBits : ℕ → ℕ}
    {omegaRaw : RawDisk} {omegaDisk : ComplexDisk} {omegaValue : ℂ}
    (hsafe : HermidftSafe implementation halfSpectrumRaw rootRaw
      rootCenterNormBits omegaRaw)
    (hhalfDecode : ∀ index,
      (halfSpectrumRaw index).decode = some (halfSpectrumDisks index))
    (hhalf : ∀ index,
      (halfSpectrumDisks index).ContainsComplex (exactHalfSpectrum index))
    (hrootDecode : ∀ index, (rootRaw index).decode = some (rootDisks index))
    (hroots : ∀ index, (rootDisks index).ContainsComplex (roots index))
    (homegaDecode : omegaRaw.decode = some omegaDisk)
    (homega : omegaDisk.ContainsComplex omegaValue) :
    ∀ index : Fin reducedLength,
      ∃ output : ComplexDisk,
        (rawHermidftPreprocess implementation halfSpectrumRaw rootRaw
          rootCenterNormBits omegaRaw index).decode = some output ∧
        output.ContainsComplex
          (exactHermidftPreprocess exactHalfSpectrum roots omegaValue index) := by
  intro index
  by_cases hzero : index.val = 0
  · have hsafeZero := hsafe index
    simp only [hzero, if_pos] at hsafeZero
    rcases hsafeZero with ⟨hleftSafe, hrightSafe, haddSafe⟩
    have hleftInput := realProjectionRawDisk_contains
      (hhalfDecode (halfSpectrumIndex index))
      (hhalf (halfSpectrumIndex index))
    have hrightInput := realProjectionRawDisk_contains
      (hhalfDecode (terminalSpectrumIndex reducedLength))
      (hhalf (terminalSpectrumIndex reducedLength))
    rcases hleftInput with ⟨hleftInputDecode, hleftInputContains⟩
    rcases hrightInput with ⟨hrightInputDecode, hrightInputContains⟩
    let leftInputRaw :=
      realProjectionRawDisk (halfSpectrumRaw (halfSpectrumIndex index))
    let rightInputRaw := realProjectionRawDisk
      (halfSpectrumRaw (terminalSpectrumIndex reducedLength))
    let leftRaw := implementation.primitives.mulOutput
      leftInputRaw onePlusIRawDisk
    let rightRaw := implementation.primitives.mulOutput
      rightInputRaw oneMinusIRawDisk
    have hleftBinding : PT21SourceDDPrimitiveDenotation.MulCallBinding
        leftInputRaw onePlusIRawDisk leftRaw :=
      implementation.primitives.mulBinding _ _ hleftSafe
    have hrightBinding : PT21SourceDDPrimitiveDenotation.MulCallBinding
        rightInputRaw oneMinusIRawDisk rightRaw :=
      implementation.primitives.mulBinding _ _ hrightSafe
    rcases hleftBinding.output_contains hleftInputDecode
        onePlusIRawDisk_decode hleftInputContains onePlusI_contains with
      ⟨leftDisk, hleftDecode, hleftContains⟩
    rcases hrightBinding.output_contains hrightInputDecode
        oneMinusIRawDisk_decode hrightInputContains oneMinusI_contains with
      ⟨rightDisk, hrightDecode, hrightContains⟩
    have haddBinding : PT21SourceDDPrimitiveDenotation.AddCallBinding leftRaw rightRaw
        (implementation.primitives.addOutput leftRaw rightRaw) :=
      implementation.primitives.addBinding _ _ haddSafe
    rcases haddBinding.output_contains hleftDecode hrightDecode
        hleftContains hrightContains with ⟨output, houtputDecode, houtputContains⟩
    refine ⟨output, ?_, ?_⟩
    · simpa [rawHermidftPreprocess, hzero, leftInputRaw, rightInputRaw,
        leftRaw, rightRaw] using houtputDecode
    · simpa [exactHermidftPreprocess, hzero, hermidftEndpoint_eq] using
        houtputContains
  · have hsafeNonzero := hsafe index
    simp only [hzero] at hsafeNonzero
    rcases hsafeNonzero with
      ⟨hsumSafe, hdifferenceSafe, hrootSafe, homegaSafe, hfinalSafe⟩
    let valueRaw := halfSpectrumRaw (halfSpectrumIndex index)
    let mirrorInputRaw := halfSpectrumRaw (mirrorSpectrumIndex index)
    let mirrorRaw := conjugateRawDisk mirrorInputRaw
    let pairSumRaw := implementation.primitives.addOutput mirrorRaw valueRaw
    let differenceRaw := implementation.primitives.subOutput valueRaw mirrorRaw
    let unweightedRaw := timesIRawDisk differenceRaw
    let rootIndex := index.val / 2
    let rootedRaw := implementation.rootMulOutput unweightedRaw
      (rootRaw rootIndex) (rootCenterNormBits rootIndex)
    have hvalueDecode := hhalfDecode (halfSpectrumIndex index)
    have hvalue := hhalf (halfSpectrumIndex index)
    have hmirrorPair := conjugateRawDisk_contains
      (hhalfDecode (mirrorSpectrumIndex index))
      (hhalf (mirrorSpectrumIndex index))
    rcases hmirrorPair with ⟨hmirrorDecode, hmirror⟩
    have hsumBinding : PT21SourceDDPrimitiveDenotation.AddCallBinding
        mirrorRaw valueRaw pairSumRaw :=
      implementation.primitives.addBinding _ _ hsumSafe
    rcases hsumBinding.output_contains hmirrorDecode hvalueDecode
        hmirror hvalue with ⟨pairSumDisk, hpairSumDecode, hpairSum⟩
    have hdifferenceBinding :
        PT21SourceDDPrimitiveDenotation.SubCallBinding
          valueRaw mirrorRaw differenceRaw :=
      implementation.primitives.subBinding _ _ hdifferenceSafe
    rcases hdifferenceBinding.output_contains hvalueDecode hmirrorDecode
        hvalue hmirror with
      ⟨differenceDisk, hdifferenceDecode, hdifference⟩
    have hiPair := timesIRawDisk_contains hdifferenceDecode hdifference
    rcases hiPair with ⟨hunweightedDecode, hunweighted⟩
    have hrootBinding :
        PT21SourceDDPrimitiveDenotation.KnownRightNormMulCallBinding unweightedRaw
        (rootRaw rootIndex) rootedRaw (rootCenterNormBits rootIndex) :=
      implementation.rootMulBinding _ _ _ hrootSafe
    rcases hrootBinding.output_contains hunweightedDecode
        (hrootDecode rootIndex) hunweighted (hroots rootIndex) with
      ⟨rootedDisk, hrootedDecode, hrooted⟩
    by_cases hodd : index.val % 2 ≠ 0
    · let pairDifferenceRaw :=
        implementation.primitives.mulOutput rootedRaw omegaRaw
      have homegaBinding :
          PT21SourceDDPrimitiveDenotation.MulCallBinding
            rootedRaw omegaRaw pairDifferenceRaw :=
        implementation.primitives.mulBinding _ _ (homegaSafe hodd)
      rcases homegaBinding.output_contains hrootedDecode homegaDecode
          hrooted homega with
        ⟨pairDifferenceDisk, hpairDifferenceDecode, hpairDifference⟩
      have hfinalSafeOdd : implementation.primitives.addSafe
          pairDifferenceRaw pairSumRaw := by
        simpa [hodd, pairDifferenceRaw, pairSumRaw, rootedRaw,
          unweightedRaw, differenceRaw, mirrorRaw, valueRaw, rootIndex] using
            hfinalSafe
      have hfinalBinding : PT21SourceDDPrimitiveDenotation.AddCallBinding
          pairDifferenceRaw pairSumRaw
          (implementation.primitives.addOutput pairDifferenceRaw pairSumRaw) :=
        implementation.primitives.addBinding _ _ hfinalSafeOdd
      rcases hfinalBinding.output_contains hpairDifferenceDecode
          hpairSumDecode hpairDifference hpairSum with
        ⟨output, houtputDecode, houtputContains⟩
      refine ⟨output, ?_, ?_⟩
      · simpa [rawHermidftPreprocess, hzero, hodd, valueRaw,
          mirrorInputRaw, mirrorRaw, pairSumRaw, differenceRaw,
          unweightedRaw, rootIndex, rootedRaw, pairDifferenceRaw] using
            houtputDecode
      · simpa [exactHermidftPreprocess, hzero, hodd, rootIndex] using
          houtputContains
    · have hfinalSafeEven : implementation.primitives.addSafe
          rootedRaw pairSumRaw := by
        simpa [hodd, pairSumRaw, rootedRaw, unweightedRaw, differenceRaw,
          mirrorRaw, valueRaw, rootIndex] using hfinalSafe
      have hfinalBinding : PT21SourceDDPrimitiveDenotation.AddCallBinding
          rootedRaw pairSumRaw
          (implementation.primitives.addOutput rootedRaw pairSumRaw) :=
        implementation.primitives.addBinding _ _ hfinalSafeEven
      rcases hfinalBinding.output_contains hrootedDecode hpairSumDecode
          hrooted hpairSum with ⟨output, houtputDecode, houtputContains⟩
      refine ⟨output, ?_, ?_⟩
      · simpa [rawHermidftPreprocess, hzero, hodd, valueRaw,
          mirrorInputRaw, mirrorRaw, pairSumRaw, differenceRaw,
          unweightedRaw, rootIndex, rootedRaw] using houtputDecode
      · simpa [exactHermidftPreprocess, hzero, hodd, rootIndex] using
          houtputContains

end SparkInterval.Zeta.PT21SourceDDHermidftDenotation

end
