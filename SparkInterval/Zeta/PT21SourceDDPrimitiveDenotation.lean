/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certified.ComplexDiskDD
import SparkInterval.Zeta.PT21SourceDiskPrimitives

/-!
# Decoded DD add/subtract/multiply source primitives

The CUDA PT21 state uses five binary64 words per complex disk.  This module
keeps those raw words in the statement and proves the exact arithmetic
postcondition of a successful add, subtract, or multiply check after decoding
both DD centre limbs.

These records are suitable for a static implementation proof: the proof of a
primitive may construct its certificate symbolically from the source output
formula.  They are not a proposal to serialize a certificate for every
runtime operation.  The remaining CUDA/PTX refinement must prove that the
actual instruction sequence produces words satisfying these exact checks.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

open SparkInterval.Certificate
open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceRadix2Denotation

abbrev RawDisk := SparkInterval.Certified.ComplexDisk.DD.RawDisk
abbrev RawMulCertificate :=
  SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate

/-! ## DD disk addition -/

/-- Raw input/output words and the one directed centre-error bound needed by
the generic exact-rational disk-addition theorem. -/
structure RawAddCertificate where
  left : RawDisk
  right : RawDisk
  output : RawDisk
  centerErrorBoundBits : ℕ
  deriving Repr, DecidableEq, BEq

namespace RawAddCertificate

def decode (raw : RawAddCertificate) :
    Option ComplexDisk.AddCertificate := do
  let left ← raw.left.decode
  let right ← raw.right.decode
  let output ← raw.output.decode
  let centerErrorBound ← Binary64.decodeFinite raw.centerErrorBoundBits
  pure ⟨left, right, output, centerErrorBound⟩

/-- Fail-closed finite decoding and exact rational addition check. -/
def check (raw : RawAddCertificate) : Bool :=
  match raw.decode with
  | none => false
  | some certificate => certificate.check

def Validated (raw : RawAddCertificate) : Prop :=
  ∃ certificate : ComplexDisk.AddCertificate,
    raw.decode = some certificate ∧ certificate.WellFormed

theorem check_sound {raw : RawAddCertificate}
    (hcheck : raw.check = true) : raw.Validated := by
  unfold check at hcheck
  cases hdecode : raw.decode with
  | none => simp [hdecode] at hcheck
  | some certificate =>
      exact ⟨certificate, hdecode,
        ComplexDisk.AddCertificate.check_sound (by
          simpa [hdecode] using hcheck)⟩

/-- Checked decoded DD addition contains the exact sum of any contained
inputs. -/
theorem output_contains_add
    {raw : RawAddCertificate}
    {certificate : ComplexDisk.AddCertificate}
    (hcheck : raw.check = true)
    (hdecode : raw.decode = some certificate)
    {x y : ℂ}
    (hx : certificate.left.ContainsComplex x)
    (hy : certificate.right.ContainsComplex y) :
    certificate.output.ContainsComplex (x + y) := by
  have htyped : certificate.check = true := by
    unfold check at hcheck
    simpa [hdecode] using hcheck
  exact ComplexDisk.AddCertificate.output_contains_add htyped hx hy

end RawAddCertificate

/-! ## DD disk subtraction -/

/-- Raw subtraction certificate.  Decoding constructs the literal
`dd_disk_add(left, dd_disk_negate(right))` generic addition certificate and
also retains the unnegated decoded right operand. -/
structure RawSubCertificate where
  left : RawDisk
  right : RawDisk
  output : RawDisk
  centerErrorBoundBits : ℕ
  deriving Repr, DecidableEq, BEq

namespace RawSubCertificate

def decode (raw : RawSubCertificate) :
    Option (ComplexDisk × ComplexDisk.AddCertificate) := do
  let left ← raw.left.decode
  let right ← raw.right.decode
  let output ← raw.output.decode
  let centerErrorBound ← Binary64.decodeFinite raw.centerErrorBoundBits
  pure (right, ⟨left, primitiveNegateDisk right, output,
    centerErrorBound⟩)

def check (raw : RawSubCertificate) : Bool :=
  match raw.decode with
  | none => false
  | some (_, certificate) => certificate.check

def Validated (raw : RawSubCertificate) : Prop :=
  ∃ right : ComplexDisk, ∃ certificate : ComplexDisk.AddCertificate,
    raw.decode = some (right, certificate) ∧ certificate.WellFormed

theorem check_sound {raw : RawSubCertificate}
    (hcheck : raw.check = true) : raw.Validated := by
  unfold check at hcheck
  cases hdecode : raw.decode with
  | none => simp [hdecode] at hcheck
  | some decoded =>
      obtain ⟨right, certificate⟩ := decoded
      exact ⟨right, certificate, hdecode,
        ComplexDisk.AddCertificate.check_sound (by
          simpa [hdecode] using hcheck)⟩

/-- Checked decoded DD subtraction contains the exact difference. -/
theorem output_contains_sub
    {raw : RawSubCertificate}
    {right : ComplexDisk} {certificate : ComplexDisk.AddCertificate}
    (hcheck : raw.check = true)
    (hdecode : raw.decode = some (right, certificate))
    {x y : ℂ}
    (hx : certificate.left.ContainsComplex x)
    (hy : right.ContainsComplex y) :
    certificate.output.ContainsComplex (x - y) := by
  have htyped : certificate.check = true := by
    unfold check at hcheck
    simpa [hdecode] using hcheck
  have hright : certificate.right = primitiveNegateDisk right := by
    unfold decode at hdecode
    cases hleft : raw.left.decode <;> simp [hleft] at hdecode
    cases hrightDecode : raw.right.decode <;> simp [hrightDecode] at hdecode
    cases houtput : raw.output.decode <;> simp [houtput] at hdecode
    cases herror : Binary64.decodeFinite raw.centerErrorBoundBits <;>
      simp [herror] at hdecode
    rcases hdecode with ⟨rfl, rfl⟩
    rfl
  have hsum := ComplexDisk.AddCertificate.output_contains_add htyped hx (by
    rw [hright]
    exact primitiveNegateDisk_contains hy)
  simpa only [sub_eq_add_neg] using hsum

end RawSubCertificate

/-! ## Existing five-obligation DD multiplication checker -/

/-- The repository's DD multiplication checker already decodes all five
words of each disk and verifies its five exact rational obligation groups. -/
theorem rawMul_output_contains
    {raw : RawMulCertificate}
    {certificate : ComplexDisk.MulCertificate}
    (hcheck : raw.check = true)
    (hdecode : raw.decode = some certificate)
    {x y : ℂ}
    (hx : certificate.left.ContainsComplex x)
    (hy : certificate.right.ContainsComplex y) :
    certificate.output.ContainsComplex (x * y) :=
  SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.output_contains_mul
    hcheck hdecode hx hy

/-! ## Static call bindings -/

/-- A named decoded source addition call.  This type can be produced by a
universal source/ISA theorem without appearing in runtime artifacts. -/
structure AddCallBinding (leftRaw rightRaw outputRaw : RawDisk) : Type where
  centerErrorBoundBits : ℕ
  checked : (RawAddCertificate.mk leftRaw rightRaw outputRaw
    centerErrorBoundBits).check = true

namespace AddCallBinding

/-- Decode a statically checked source add call and obtain its exact output
postcondition without any runtime operation trace. -/
theorem output_contains
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : AddCallBinding leftRaw rightRaw outputRaw)
    {left right : ComplexDisk}
    (hleft : leftRaw.decode = some left)
    (hright : rightRaw.decode = some right)
    {x y : ℂ}
    (hx : left.ContainsComplex x) (hy : right.ContainsComplex y) :
    ∃ output : ComplexDisk,
      outputRaw.decode = some output ∧ output.ContainsComplex (x + y) := by
  have checked := binding.checked
  cases houtput : outputRaw.decode with
  | none =>
      simp [RawAddCertificate.check, RawAddCertificate.decode,
        hleft, hright, houtput] at checked
  | some output =>
      cases herror : Binary64.decodeFinite binding.centerErrorBoundBits with
      | none =>
          simp [RawAddCertificate.check, RawAddCertificate.decode,
            hleft, hright, houtput, herror] at checked
      | some centerErrorBound =>
          refine ⟨output, rfl, ?_⟩
          let rawCertificate : RawAddCertificate :=
            ⟨leftRaw, rightRaw, outputRaw, binding.centerErrorBoundBits⟩
          let certificate : ComplexDisk.AddCertificate :=
            ⟨left, right, output, centerErrorBound⟩
          have hdecode : rawCertificate.decode = some certificate := by
            simp [rawCertificate, certificate, RawAddCertificate.decode,
              hleft, hright, houtput, herror]
          exact RawAddCertificate.output_contains_add
            (raw := rawCertificate) (certificate := certificate)
            checked hdecode hx hy

end AddCallBinding

/-- A named decoded source subtraction call. -/
structure SubCallBinding (leftRaw rightRaw outputRaw : RawDisk) : Type where
  centerErrorBoundBits : ℕ
  checked : (RawSubCertificate.mk leftRaw rightRaw outputRaw
    centerErrorBoundBits).check = true

namespace SubCallBinding

/-- Decode a statically checked source subtract call. -/
theorem output_contains
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : SubCallBinding leftRaw rightRaw outputRaw)
    {left right : ComplexDisk}
    (hleft : leftRaw.decode = some left)
    (hright : rightRaw.decode = some right)
    {x y : ℂ}
    (hx : left.ContainsComplex x) (hy : right.ContainsComplex y) :
    ∃ output : ComplexDisk,
      outputRaw.decode = some output ∧ output.ContainsComplex (x - y) := by
  have checked := binding.checked
  cases houtput : outputRaw.decode with
  | none =>
      simp [RawSubCertificate.check, RawSubCertificate.decode,
        hleft, hright, houtput] at checked
  | some output =>
      cases herror : Binary64.decodeFinite binding.centerErrorBoundBits with
      | none =>
          simp [RawSubCertificate.check, RawSubCertificate.decode,
            hleft, hright, houtput, herror] at checked
      | some centerErrorBound =>
          refine ⟨output, rfl, ?_⟩
          let rawCertificate : RawSubCertificate :=
            ⟨leftRaw, rightRaw, outputRaw, binding.centerErrorBoundBits⟩
          let certificate : ComplexDisk.AddCertificate :=
            ⟨left, primitiveNegateDisk right, output, centerErrorBound⟩
          have hdecode : rawCertificate.decode = some (right, certificate) := by
            simp [rawCertificate, certificate, RawSubCertificate.decode,
              hleft, hright, houtput, herror]
          exact RawSubCertificate.output_contains_sub
            (raw := rawCertificate) (certificate := certificate)
            checked hdecode hx hy

end SubCallBinding

/-- A named decoded source multiplication call, including the two directed
centre-norm bounds used by the CUDA radius formula. -/
structure MulCallBinding (leftRaw rightRaw outputRaw : RawDisk) : Type where
  centerErrorBoundBits : ℕ
  leftCenterNormBoundBits : ℕ
  rightCenterNormBoundBits : ℕ
  checked : ({
    left := leftRaw
    right := rightRaw
    output := outputRaw
    centerErrorBoundBits := centerErrorBoundBits
    leftCenterNormBoundBits := leftCenterNormBoundBits
    rightCenterNormBoundBits := rightCenterNormBoundBits
  } : RawMulCertificate).check = true

namespace MulCallBinding

/-- Decode a statically checked source multiply call.  The proof reuses the
five exact DD obligations, including both directed centre-norm bounds. -/
theorem output_contains
    {leftRaw rightRaw outputRaw : RawDisk}
    (binding : MulCallBinding leftRaw rightRaw outputRaw)
    {left right : ComplexDisk}
    (hleft : leftRaw.decode = some left)
    (hright : rightRaw.decode = some right)
    {x y : ℂ}
    (hx : left.ContainsComplex x) (hy : right.ContainsComplex y) :
    ∃ output : ComplexDisk,
      outputRaw.decode = some output ∧ output.ContainsComplex (x * y) := by
  have checked := binding.checked
  cases houtput : outputRaw.decode with
  | none =>
      simp [SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.check,
        SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.decode,
        hleft, hright, houtput] at checked
  | some output =>
      cases hcenterError :
          Binary64.decodeFinite binding.centerErrorBoundBits with
      | none =>
          simp [SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.check,
            SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.decode,
            hleft, hright, houtput, hcenterError] at checked
      | some centerError =>
          cases hleftNorm :
              Binary64.decodeFinite binding.leftCenterNormBoundBits with
          | none =>
              simp [SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.check,
                SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.decode,
                hleft, hright, houtput, hcenterError, hleftNorm]
                at checked
          | some leftNorm =>
              cases hrightNorm :
                  Binary64.decodeFinite binding.rightCenterNormBoundBits with
              | none =>
                  simp [SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.check,
                    SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.decode,
                    hleft, hright, houtput, hcenterError, hleftNorm,
                    hrightNorm] at checked
              | some rightNorm =>
                  refine ⟨output, rfl, ?_⟩
                  let rawCertificate : RawMulCertificate := {
                    left := leftRaw
                    right := rightRaw
                    output := outputRaw
                    centerErrorBoundBits := binding.centerErrorBoundBits
                    leftCenterNormBoundBits :=
                      binding.leftCenterNormBoundBits
                    rightCenterNormBoundBits :=
                      binding.rightCenterNormBoundBits
                  }
                  let certificate : ComplexDisk.MulCertificate := {
                    left
                    right
                    output
                    centerErrorBound := centerError
                    leftCenterNormBound := leftNorm
                    rightCenterNormBound := rightNorm
                  }
                  have hdecode : rawCertificate.decode = some certificate := by
                    simp [rawCertificate, certificate,
                      SparkInterval.Certified.ComplexDisk.DD.RawMulCertificate.decode,
                      hleft, hright, houtput, hcenterError, hleftNorm,
                      hrightNorm]
                  exact rawMul_output_contains
                    (raw := rawCertificate) (certificate := certificate)
                    checked hdecode hx hy

end MulCallBinding

/-- Static binding for `dd_disk_mul_known_y_norm`.  In addition to the
ordinary multiplication postcondition, it pins the checker's right-centre
norm bound to the raw word passed at the actual source call site. -/
structure KnownRightNormMulCallBinding
    (leftRaw rightRaw outputRaw : RawDisk)
    (rightCenterNormBits : ℕ) : Type where
  call : MulCallBinding leftRaw rightRaw outputRaw
  usesRightCenterNorm : call.rightCenterNormBoundBits = rightCenterNormBits

namespace KnownRightNormMulCallBinding

theorem output_contains
    {leftRaw rightRaw outputRaw : RawDisk}
    {rightCenterNormBits : ℕ}
    (binding : KnownRightNormMulCallBinding leftRaw rightRaw outputRaw
      rightCenterNormBits)
    {left right : ComplexDisk}
    (hleft : leftRaw.decode = some left)
    (hright : rightRaw.decode = some right)
    {x y : ℂ}
    (hx : left.ContainsComplex x) (hy : right.ContainsComplex y) :
    ∃ output : ComplexDisk,
      outputRaw.decode = some output ∧ output.ContainsComplex (x * y) :=
  binding.call.output_contains hleft hright hx hy

end KnownRightNormMulCallBinding

/-- Universal deterministic implementation of
`dd_disk_mul_known_y_norm`. -/
structure RawKnownRightNormMulImplementation where
  output : RawDisk → RawDisk → ℕ → RawDisk
  Safe : RawDisk → RawDisk → ℕ → Prop
  binding : ∀ left right rightCenterNormBits,
    Safe left right rightCenterNormBits →
      KnownRightNormMulCallBinding left right
        (output left right rightCenterNormBits) rightCenterNormBits

/-- Data-only source implementation; the actual norm argument is installed
as the checker's right-centre bound word. -/
structure RawKnownRightNormMulProgram where
  output : RawDisk → RawDisk → ℕ → RawDisk
  centerErrorBoundBits : RawDisk → RawDisk → ℕ → ℕ
  leftCenterNormBoundBits : RawDisk → RawDisk → ℕ → ℕ

namespace RawKnownRightNormMulProgram

def Safe (program : RawKnownRightNormMulProgram)
    (left right : RawDisk) (rightCenterNormBits : ℕ) : Prop :=
  ({
    left
    right
    output := program.output left right rightCenterNormBits
    centerErrorBoundBits :=
      program.centerErrorBoundBits left right rightCenterNormBits
    leftCenterNormBoundBits :=
      program.leftCenterNormBoundBits left right rightCenterNormBits
    rightCenterNormBoundBits := rightCenterNormBits
  } : RawMulCertificate).check = true

def toImplementation (program : RawKnownRightNormMulProgram) :
    RawKnownRightNormMulImplementation where
  output := program.output
  Safe := program.Safe
  binding := by
    intro left right rightCenterNormBits hsafe
    let call : MulCallBinding left right
        (program.output left right rightCenterNormBits) := {
      centerErrorBoundBits :=
        program.centerErrorBoundBits left right rightCenterNormBits
      leftCenterNormBoundBits :=
        program.leftCenterNormBoundBits left right rightCenterNormBits
      rightCenterNormBoundBits := rightCenterNormBits
      checked := by simpa [Safe] using hsafe
    }
    exact ⟨call, rfl⟩

end RawKnownRightNormMulProgram

/-! ## Reusable static source implementation -/

/-- Deterministic raw outputs and exact checked bindings for the ordinary DD
disk primitives used outside the specialized FFT butterfly.  Safety is kept
explicit because malformed words and overflowing output regimes are rejected
by the source qualification path.  A CUDA/PTX refinement constructs this
record once; source loops then reuse it without carrying per-operation
receipts. -/
structure RawDiskPrimitiveImplementation where
  addOutput : RawDisk → RawDisk → RawDisk
  subOutput : RawDisk → RawDisk → RawDisk
  mulOutput : RawDisk → RawDisk → RawDisk
  addSafe : RawDisk → RawDisk → Prop
  subSafe : RawDisk → RawDisk → Prop
  mulSafe : RawDisk → RawDisk → Prop
  addBinding : ∀ left right,
    addSafe left right →
      AddCallBinding left right (addOutput left right)
  subBinding : ∀ left right,
    subSafe left right →
      SubCallBinding left right (subOutput left right)
  mulBinding : ∀ left right,
    mulSafe left right →
      MulCallBinding left right (mulOutput left right)

/-- Deterministic source outputs and their directed-bound words.  This is the
data-only shape a source/ISA refinement supplies; all semantic safety below
is defined by executable exact-rational checks. -/
structure RawDiskPrimitivePrograms where
  addOutput : RawDisk → RawDisk → RawDisk
  addCenterErrorBoundBits : RawDisk → RawDisk → ℕ
  subOutput : RawDisk → RawDisk → RawDisk
  subCenterErrorBoundBits : RawDisk → RawDisk → ℕ
  mulOutput : RawDisk → RawDisk → RawDisk
  mulCenterErrorBoundBits : RawDisk → RawDisk → ℕ
  mulLeftCenterNormBoundBits : RawDisk → RawDisk → ℕ
  mulRightCenterNormBoundBits : RawDisk → RawDisk → ℕ

namespace RawDiskPrimitivePrograms

def addSafe (programs : RawDiskPrimitivePrograms)
    (left right : RawDisk) : Prop :=
  (RawAddCertificate.mk left right (programs.addOutput left right)
    (programs.addCenterErrorBoundBits left right)).check = true

def subSafe (programs : RawDiskPrimitivePrograms)
    (left right : RawDisk) : Prop :=
  (RawSubCertificate.mk left right (programs.subOutput left right)
    (programs.subCenterErrorBoundBits left right)).check = true

def mulSafe (programs : RawDiskPrimitivePrograms)
    (left right : RawDisk) : Prop :=
  ({
    left
    right
    output := programs.mulOutput left right
    centerErrorBoundBits := programs.mulCenterErrorBoundBits left right
    leftCenterNormBoundBits :=
      programs.mulLeftCenterNormBoundBits left right
    rightCenterNormBoundBits :=
      programs.mulRightCenterNormBoundBits left right
  } : RawMulCertificate).check = true

/-- Exact check success is itself the complete static primitive binding.
No per-call proof object needs to be serialized. -/
def toImplementation (programs : RawDiskPrimitivePrograms) :
    RawDiskPrimitiveImplementation where
  addOutput := programs.addOutput
  subOutput := programs.subOutput
  mulOutput := programs.mulOutput
  addSafe := programs.addSafe
  subSafe := programs.subSafe
  mulSafe := programs.mulSafe
  addBinding := by
    intro left right hsafe
    exact ⟨programs.addCenterErrorBoundBits left right, hsafe⟩
  subBinding := by
    intro left right hsafe
    exact ⟨programs.subCenterErrorBoundBits left right, hsafe⟩
  mulBinding := by
    intro left right hsafe
    exact {
      centerErrorBoundBits := programs.mulCenterErrorBoundBits left right
      leftCenterNormBoundBits :=
        programs.mulLeftCenterNormBoundBits left right
      rightCenterNormBoundBits :=
        programs.mulRightCenterNormBoundBits left right
      checked := hsafe
    }

end RawDiskPrimitivePrograms

end SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

end
