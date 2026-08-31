/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPostprocessDenotation
import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation
import SparkInterval.Zeta.PT21SourceDDUnaryDenotation
import SparkInterval.Zeta.PT21SourceTaylorSumDenotation

/-!
# Raw DD Gamma and Taylor loop refinement

This module lifts the raw five-word multiply/add contracts through the two
non-FFT recurrences used by PT21.  Both proofs are symbolic inductions; the
production row and 23-stage accumulator are never evaluated by Lean.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation

open SparkInterval.Certified
open SparkInterval.Certified.ComplexDisk.DD
open SparkInterval.Zeta.PT21SourceDDUnaryDenotation
open SparkInterval.Zeta.PT21SourceTaylorSumDenotation

abbrev RawPrimitives :=
  SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation.RawDiskPrimitiveImplementation

/-! ## Raw Gamma recurrence -/

def rawGammaStep (primitives : RawPrimitives)
    (value twoPiT reciprocal : RawDisk) : RawDisk :=
  primitives.mulOutput
    (primitives.mulOutput (timesIRawDisk value) twoPiT)
    reciprocal

def GammaStepSafe (primitives : RawPrimitives)
    (value twoPiT reciprocal : RawDisk) : Prop :=
  primitives.mulSafe (timesIRawDisk value) twoPiT ∧
  primitives.mulSafe
    (primitives.mulOutput (timesIRawDisk value) twoPiT)
    reciprocal

theorem rawGammaStep_contains
    {primitives : RawPrimitives}
    {valueRaw twoPiTRaw reciprocalRaw : RawDisk}
    {valueDisk twoPiTDisk reciprocalDisk : ComplexDisk}
    {value twoPiT reciprocal : ℂ}
    (hsafe : GammaStepSafe primitives valueRaw twoPiTRaw reciprocalRaw)
    (hvalueDecode : valueRaw.decode = some valueDisk)
    (htwoPiTDecode : twoPiTRaw.decode = some twoPiTDisk)
    (hreciprocalDecode : reciprocalRaw.decode = some reciprocalDisk)
    (hvalue : valueDisk.ContainsComplex value)
    (htwoPiT : twoPiTDisk.ContainsComplex twoPiT)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    ∃ output : ComplexDisk,
      (rawGammaStep primitives valueRaw twoPiTRaw reciprocalRaw).decode =
        some output ∧
      output.ContainsComplex (exactGammaStep value twoPiT reciprocal) := by
  rcases hsafe with ⟨hfirstSafe, hsecondSafe⟩
  have hi := timesIRawDisk_contains hvalueDecode hvalue
  rcases hi with ⟨hiDecode, hiContains⟩
  let firstRaw := primitives.mulOutput (timesIRawDisk valueRaw) twoPiTRaw
  have hfirstBinding :
      SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation.MulCallBinding
        (timesIRawDisk valueRaw) twoPiTRaw firstRaw :=
    primitives.mulBinding _ _ hfirstSafe
  rcases hfirstBinding.output_contains hiDecode htwoPiTDecode
      hiContains htwoPiT with ⟨firstDisk, hfirstDecode, hfirstContains⟩
  have hsecondBinding :
      SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation.MulCallBinding
        firstRaw reciprocalRaw (primitives.mulOutput firstRaw reciprocalRaw) :=
    primitives.mulBinding _ _ hsecondSafe
  rcases hsecondBinding.output_contains hfirstDecode hreciprocalDecode
      hfirstContains hreciprocal with ⟨output, houtputDecode, houtputContains⟩
  exact ⟨output,
    by simpa [rawGammaStep, firstRaw] using houtputDecode,
    by simpa [exactGammaStep] using houtputContains⟩

def rawGammaRow (primitives : RawPrimitives)
    (gamma0 twoPiT : RawDisk) (stageReciprocal : ℕ → RawDisk) :
    ℕ → RawDisk
  | 0 => gamma0
  | stage + 1 => rawGammaStep primitives
      (rawGammaRow primitives gamma0 twoPiT stageReciprocal stage)
      twoPiT (stageReciprocal stage)

def GammaRunSafe (primitives : RawPrimitives)
    (gamma0 twoPiT : RawDisk) (stageReciprocal : ℕ → RawDisk) :
    ℕ → Prop
  | 0 => True
  | stage + 1 =>
      GammaRunSafe primitives gamma0 twoPiT stageReciprocal stage ∧
      GammaStepSafe primitives
        (rawGammaRow primitives gamma0 twoPiT stageReciprocal stage)
        twoPiT (stageReciprocal stage)

theorem rawGammaRow_contains
    {primitives : RawPrimitives}
    {gamma0Raw twoPiTRaw : RawDisk} {stageReciprocalRaw : ℕ → RawDisk}
    {gamma0Disk twoPiTDisk : ComplexDisk}
    {stageReciprocalDisk : ℕ → ComplexDisk}
    {gamma0 twoPiT : ℂ} {stageReciprocal : ℕ → ℂ}
    (hgamma0Decode : gamma0Raw.decode = some gamma0Disk)
    (htwoPiTDecode : twoPiTRaw.decode = some twoPiTDisk)
    (hreciprocalDecode : ∀ stage,
      (stageReciprocalRaw stage).decode = some (stageReciprocalDisk stage))
    (hgamma0 : gamma0Disk.ContainsComplex gamma0)
    (htwoPiT : twoPiTDisk.ContainsComplex twoPiT)
    (hreciprocal : ∀ stage,
      (stageReciprocalDisk stage).ContainsComplex (stageReciprocal stage)) :
    ∀ stage,
      GammaRunSafe primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage →
      ∃ output : ComplexDisk,
        (rawGammaRow primitives gamma0Raw twoPiTRaw stageReciprocalRaw stage).decode =
          some output ∧
        output.ContainsComplex
          (exactGammaRow gamma0 twoPiT stageReciprocal stage) := by
  intro stage
  induction stage with
  | zero =>
      intro _
      exact ⟨gamma0Disk, hgamma0Decode, hgamma0⟩
  | succ stage induction =>
      rintro ⟨hpriorSafe, hstepSafe⟩
      rcases induction hpriorSafe with ⟨priorDisk, hpriorDecode, hprior⟩
      simpa [rawGammaRow, exactGammaRow] using
        rawGammaStep_contains hstepSafe hpriorDecode htwoPiTDecode
          (hreciprocalDecode stage) hprior htwoPiT (hreciprocal stage)

/-! ## Raw normalized Taylor accumulator -/

def zeroRawDisk : RawDisk := ⟨zeroRawDD, zeroRawDD, 0⟩

@[simp] theorem zeroRawDisk_decode :
    zeroRawDisk.decode = some
      SparkInterval.Zeta.PT21SourceTaylorSumDenotation.zeroDisk := by
  simp [zeroRawDisk, RawDisk.decode, zeroRawDD_decode, decodeFinite_zero,
    SparkInterval.Zeta.PT21SourceTaylorSumDenotation.zeroDisk]

def rawTaylorSum (primitives : RawPrimitives) (rows : ℕ → RawDisk)
    (reciprocalLength : RawDisk) : ℕ → RawDisk
  | 0 => zeroRawDisk
  | count + 1 =>
      let product := primitives.mulOutput (rows count) reciprocalLength
      primitives.addOutput
        (rawTaylorSum primitives rows reciprocalLength count) product

def TaylorRunSafe (primitives : RawPrimitives) (rows : ℕ → RawDisk)
    (reciprocalLength : RawDisk) : ℕ → Prop
  | 0 => True
  | count + 1 =>
      TaylorRunSafe primitives rows reciprocalLength count ∧
      primitives.mulSafe (rows count) reciprocalLength ∧
      primitives.addSafe
        (rawTaylorSum primitives rows reciprocalLength count)
        (primitives.mulOutput (rows count) reciprocalLength)

theorem rawTaylorSum_contains
    {primitives : RawPrimitives} {rowRaw : ℕ → RawDisk}
    {rowDisks : ℕ → ComplexDisk} {exactRows : ℕ → ℂ}
    {reciprocalRaw : RawDisk} {reciprocalDisk : ComplexDisk}
    {reciprocal : ℂ}
    (hrowDecode : ∀ stage, (rowRaw stage).decode = some (rowDisks stage))
    (hrows : ∀ stage, (rowDisks stage).ContainsComplex (exactRows stage))
    (hreciprocalDecode : reciprocalRaw.decode = some reciprocalDisk)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    ∀ count,
      TaylorRunSafe primitives rowRaw reciprocalRaw count →
      ∃ output : ComplexDisk,
        (rawTaylorSum primitives rowRaw reciprocalRaw count).decode =
          some output ∧
        output.ContainsComplex (exactTaylorSum exactRows reciprocal count) := by
  intro count
  induction count with
  | zero =>
      intro _
      exact ⟨SparkInterval.Zeta.PT21SourceTaylorSumDenotation.zeroDisk,
        zeroRawDisk_decode,
        SparkInterval.Zeta.PT21SourceTaylorSumDenotation.zeroDisk_contains_zero⟩
  | succ count induction =>
      rintro ⟨hpriorSafe, hmulSafe, haddSafe⟩
      rcases induction hpriorSafe with ⟨priorDisk, hpriorDecode, hprior⟩
      let productRaw := primitives.mulOutput (rowRaw count) reciprocalRaw
      have hmulBinding :
          SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation.MulCallBinding
            (rowRaw count) reciprocalRaw productRaw :=
        primitives.mulBinding _ _ hmulSafe
      rcases hmulBinding.output_contains (hrowDecode count)
          hreciprocalDecode (hrows count) hreciprocal with
        ⟨productDisk, hproductDecode, hproduct⟩
      have haddBinding :
          SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation.AddCallBinding
            (rawTaylorSum primitives rowRaw reciprocalRaw count) productRaw
            (primitives.addOutput
              (rawTaylorSum primitives rowRaw reciprocalRaw count) productRaw) :=
        primitives.addBinding _ _ haddSafe
      rcases haddBinding.output_contains hpriorDecode hproductDecode
          hprior hproduct with ⟨output, houtputDecode, houtputContains⟩
      exact ⟨output,
        by simpa [rawTaylorSum, productRaw] using houtputDecode,
        by simpa [exactTaylorSum] using houtputContains⟩

theorem rawSourceTaylor23_contains
    {primitives : RawPrimitives} {rowRaw : ℕ → RawDisk}
    {rowDisks : ℕ → ComplexDisk} {exactRows : ℕ → ℂ}
    {reciprocalRaw : RawDisk} {reciprocalDisk : ComplexDisk}
    {reciprocal : ℂ}
    (hsafe : TaylorRunSafe primitives rowRaw reciprocalRaw 23)
    (hrowDecode : ∀ stage, (rowRaw stage).decode = some (rowDisks stage))
    (hrows : ∀ stage, (rowDisks stage).ContainsComplex (exactRows stage))
    (hreciprocalDecode : reciprocalRaw.decode = some reciprocalDisk)
    (hreciprocal : reciprocalDisk.ContainsComplex reciprocal) :
    ∃ output : ComplexDisk,
      (rawTaylorSum primitives rowRaw reciprocalRaw 23).decode = some output ∧
      output.ContainsComplex (exactTaylorSum exactRows reciprocal 23) :=
  rawTaylorSum_contains hrowDecode hrows hreciprocalDecode hreciprocal 23 hsafe

end SparkInterval.Zeta.PT21SourceDDTaylorSumDenotation

end
