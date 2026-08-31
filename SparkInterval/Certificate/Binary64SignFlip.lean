/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certificate.Binary64

/-!
# Exact binary64 sign-bit negation

CUDA/C++ unary minus on a finite `double` changes only its sign bit.  This
module models that word operation directly and proves that the existing exact
rational decoder maps it to rational negation.  No floating-point operation is
performed by Lean.
-/

set_option autoImplicit false

namespace SparkInterval.Certificate.Binary64

/-- Toggle bit 63 of a raw 64-bit word.  On a valid word the two branches are
respectively setting and clearing the sign bit. -/
def flipSign (raw : Nat) : Nat :=
  if raw < signThreshold then raw + signThreshold
  else raw - signThreshold

private theorem signThreshold_eq_fraction_mul_exponent :
    signThreshold = fractionModulus * exponentModulus := by
  norm_num [signThreshold, fractionModulus, exponentModulus]

private theorem wordLimit_eq_two_mul_signThreshold :
    wordLimit = 2 * signThreshold := by
  norm_num [wordLimit, signThreshold]

private theorem fractionBits_add_signThreshold (raw : Nat) :
    fractionBits (raw + signThreshold) = fractionBits raw := by
  simp only [fractionBits]
  rw [signThreshold_eq_fraction_mul_exponent]
  exact Nat.add_mul_mod_self_left raw fractionModulus exponentModulus

private theorem exponentBits_add_signThreshold (raw : Nat) :
    exponentBits (raw + signThreshold) = exponentBits raw := by
  simp only [exponentBits]
  rw [signThreshold_eq_fraction_mul_exponent,
    Nat.add_mul_div_left raw exponentModulus (by
      norm_num [fractionModulus])]
  exact Nat.add_mod_right (raw / fractionModulus) exponentModulus

theorem fractionBits_flipSign {raw : Nat} :
    fractionBits (flipSign raw) = fractionBits raw := by
  by_cases hpositive : raw < signThreshold
  · simp only [flipSign, if_pos hpositive]
    exact fractionBits_add_signThreshold raw
  · have hnegative : signThreshold ≤ raw := Nat.le_of_not_gt hpositive
    have hreconstruct : raw - signThreshold + signThreshold = raw :=
      Nat.sub_add_cancel hnegative
    rw [flipSign, if_neg hpositive]
    calc
      fractionBits (raw - signThreshold) =
          fractionBits (raw - signThreshold + signThreshold) :=
        (fractionBits_add_signThreshold (raw - signThreshold)).symm
      _ = fractionBits raw := by rw [hreconstruct]

theorem exponentBits_flipSign {raw : Nat} :
    exponentBits (flipSign raw) = exponentBits raw := by
  by_cases hpositive : raw < signThreshold
  · simp only [flipSign, if_pos hpositive]
    exact exponentBits_add_signThreshold raw
  · have hnegative : signThreshold ≤ raw := Nat.le_of_not_gt hpositive
    have hreconstruct : raw - signThreshold + signThreshold = raw :=
      Nat.sub_add_cancel hnegative
    rw [flipSign, if_neg hpositive]
    calc
      exponentBits (raw - signThreshold) =
          exponentBits (raw - signThreshold + signThreshold) :=
        (exponentBits_add_signThreshold (raw - signThreshold)).symm
      _ = exponentBits raw := by rw [hreconstruct]

theorem flipSign_lt_wordLimit {raw : Nat} (hword : raw < wordLimit) :
    flipSign raw < wordLimit := by
  have hlimit := wordLimit_eq_two_mul_signThreshold
  by_cases hpositive : raw < signThreshold
  · simp only [flipSign, if_pos hpositive]
    omega
  · simp only [flipSign, if_neg hpositive]
    omega

theorem signBit_flipSign {raw : Nat} (hword : raw < wordLimit) :
    signBit (flipSign raw) = !signBit raw := by
  have hlimit := wordLimit_eq_two_mul_signThreshold
  by_cases hpositive : raw < signThreshold
  · have hrawSign : signBit raw = false := by
      simp [signBit, Nat.not_le.mpr hpositive]
    have hflippedSign : signBit (flipSign raw) = true := by
      simp [signBit, flipSign, hpositive]
    simp [hrawSign, hflippedSign]
  · have hnegative : signThreshold ≤ raw := Nat.le_of_not_gt hpositive
    have hcleared : raw - signThreshold < signThreshold := by omega
    have hrawSign : signBit raw = true := by simp [signBit, hnegative]
    have hflippedSign : signBit (flipSign raw) = false := by
      simp [signBit, flipSign, hpositive, Nat.not_le.mpr hcleared]
    simp [hrawSign, hflippedSign]

theorem finiteValue_flipSign {raw : Nat} (hword : raw < wordLimit) :
    finiteValue (flipSign raw) = -finiteValue raw := by
  have hexponent := exponentBits_flipSign (raw := raw)
  have hfraction := fractionBits_flipSign (raw := raw)
  have hsign := signBit_flipSign hword
  unfold finiteValue
  simp only [hexponent, hfraction, hsign]
  cases h : signBit raw <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, neg_neg]

/-- Exact denotation of source-level unary minus on every finitely decoded
binary64 input. -/
theorem decodeFinite_flipSign {raw : Nat} {value : ℚ}
    (hdecode : decodeFinite raw = some value) :
    decodeFinite (flipSign raw) = some (-value) := by
  rcases (decodeFinite_eq_some_iff raw value).mp hdecode with
    ⟨hword, hexponent, hvalue⟩
  apply (decodeFinite_eq_some_iff (flipSign raw) (-value)).mpr
  refine ⟨flipSign_lt_wordLimit hword, ?_, ?_⟩
  · simpa [exponentBits_flipSign] using hexponent
  · rw [finiteValue_flipSign hword, hvalue]

end SparkInterval.Certificate.Binary64
