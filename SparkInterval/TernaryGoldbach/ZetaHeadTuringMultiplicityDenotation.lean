/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.ZetaHeadSourceSemantics
import SparkInterval.Zeta.PT21BlockSemanticDenotation
import SparkInterval.Zeta.RiemannXi

/-!
# Platt-head Turing count to Mathlib multiplicity slots

The Platt-head source theorem uses the sigma type `ZeroSlot`, while the
repository's one-sided Turing development uses
`PT21BlockSemanticDenotation.positiveMultiplicityCount`.  This module proves
that those two conventions are exactly the same at height 20,000.

The only nontrivial set conversion is the distinction between the source's
open strip `0 < re < 1` and the counting finset's closed strip.  A zeta zero
in the closed strip is a zero of Riemann's xi function, and the already proved
xi theorem places it in the open strip.  Multiplicities are then identical by
definition, and `Fintype.card_sigma` preserves zero multiplicities without any
simplicity assumption.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.TernaryGoldbach.ZetaHeadTuringMultiplicityDenotation

open Complex Set
open SparkInterval.TernaryGoldbach
open SparkInterval.Zeta
open SparkInterval.Zeta.PT21BlockSemanticDenotation
open scoped BigOperators

/-- Mathlib's positive-band multiplicity count in the explicit sigma-sum
shape of `ZeroSlot`. -/
noncomputable def sourceMultiplicityCount : Nat :=
  ∑ rho : ZetaHeadSourceSemantics.sourceBand,
    (analyticOrderAt riemannZeta (rho : ℂ)).toNat

theorem zeroSlotCard_eq_sourceMultiplicityCount :
    Fintype.card ZetaHeadSourceSemantics.ZeroSlot =
      sourceMultiplicityCount := by
  rw [Fintype.card_sigma]
  simp [sourceMultiplicityCount]

/-- Finite subtype used by the canonical one-sided count. -/
abbrev PositiveBand :=
  ↑(positiveZetaZerosFinset ZetaHeadSourceSemantics.sourceHeight)

theorem sourceBand_mem_positiveBand
    (rho : ZetaHeadSourceSemantics.sourceBand) :
    (rho : ℂ) ∈
      positiveZetaZerosFinset ZetaHeadSourceSemantics.sourceHeight := by
  rw [mem_positiveZetaZerosFinset]
  rcases rho.property with ⟨hzero, hre0, hre1, him0, himUpper⟩
  refine ⟨⟨?_, hzero⟩, him0⟩
  rw [mem_criticalRectangle]
  have hheight : (0 : ℝ) ≤ ZetaHeadSourceSemantics.sourceHeight := by
    norm_num [ZetaHeadSourceSemantics.sourceHeight]
  exact ⟨hre0.le, hre1.le, by linarith, himUpper⟩

theorem positiveBand_mem_sourceBand (rho : PositiveBand) :
    rho.1 ∈ ZetaHeadSourceSemantics.sourceBand := by
  have hproperty := rho.property
  rw [mem_positiveZetaZerosFinset] at hproperty
  rcases hproperty with ⟨⟨hrect, hzero⟩, him0⟩
  rw [mem_criticalRectangle] at hrect
  have hxi : riemannXi rho.1 = 0 :=
    (riemannXi_eq_zero_iff_riemannZeta hrect.1 hrect.2.1).mpr hzero
  have hre := re_mem_Ioo_of_riemannXi_eq_zero hxi
  exact ⟨hzero, hre.1, hre.2, him0, hrect.2.2.2⟩

/-- The source open-band subtype and the canonical positive-count subtype
contain exactly the same complex zeros. -/
def sourceBandEquivPositiveBand :
    ZetaHeadSourceSemantics.sourceBand ≃ PositiveBand where
  toFun rho := ⟨rho, sourceBand_mem_positiveBand rho⟩
  invFun rho := ⟨rho.1, positiveBand_mem_sourceBand rho⟩
  left_inv _rho := Subtype.ext rfl
  right_inv _rho := Subtype.ext rfl

/-- Multiplicity fibers transport definitionally because the set equivalence
does not change the underlying complex number. -/
def zeroSlotEquivPositiveSlot :
    ZetaHeadSourceSemantics.ZeroSlot ≃
      Σ rho : PositiveBand,
        Fin (analyticOrderAt riemannZeta rho.1).toNat :=
  Equiv.sigmaCongr sourceBandEquivPositiveBand (fun _ => Equiv.refl _)

/-- Exact transport from the source sigma sum to the canonical positive
multiplicity count used by the proved one-sided Turing development. -/
theorem sourceMultiplicityCount_eq_positiveMultiplicityCount :
    sourceMultiplicityCount =
      positiveMultiplicityCount ZetaHeadSourceSemantics.sourceHeight := by
  rw [← zeroSlotCard_eq_sourceMultiplicityCount]
  rw [Fintype.card_congr zeroSlotEquivPositiveSlot]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa [positiveMultiplicityCount, multiplicityNat,
    zetaZeroMultiplicity] using
    (Finset.sum_coe_sort
      (positiveZetaZerosFinset ZetaHeadSourceSemantics.sourceHeight)
      (fun z => (analyticOrderAt riemannZeta z).toNat))

/-- Static analytic output expected from a one-sided Turing/count source. -/
structure PositiveCountSourceBridge (countValue : Nat) : Prop where
  count_eq :
    positiveMultiplicityCount ZetaHeadSourceSemantics.sourceHeight = countValue

namespace PositiveCountSourceBridge

theorem sourceMultiplicityCount_eq
    {countValue : Nat} (bridge : PositiveCountSourceBridge countValue) :
    sourceMultiplicityCount = countValue :=
  sourceMultiplicityCount_eq_positiveMultiplicityCount.trans bridge.count_eq

theorem zeroSlotCard_eq
    {countValue : Nat} (bridge : PositiveCountSourceBridge countValue) :
    Fintype.card ZetaHeadSourceSemantics.ZeroSlot = countValue :=
  zeroSlotCard_eq_sourceMultiplicityCount.trans
    bridge.sourceMultiplicityCount_eq

end PositiveCountSourceBridge

/-- The one-sided form naturally produced by Turing's method.  Strict
sign-change brackets supply the reverse inequality, so an upper bound is all
the operational Platt-head producer needs. -/
structure PositiveCountUpperSourceBridge (countValue : Nat) : Prop where
  count_le :
    positiveMultiplicityCount ZetaHeadSourceSemantics.sourceHeight ≤ countValue

namespace PositiveCountUpperSourceBridge

theorem zeroSlotCard_le
    {countValue : Nat} (bridge : PositiveCountUpperSourceBridge countValue) :
    Fintype.card ZetaHeadSourceSemantics.ZeroSlot ≤ countValue := by
  rw [zeroSlotCard_eq_sourceMultiplicityCount,
    sourceMultiplicityCount_eq_positiveMultiplicityCount]
  exact bridge.count_le

/-- Exact count evidence is, in particular, a one-sided upper bridge. -/
theorem ofExact
    {countValue : Nat} (bridge : PositiveCountSourceBridge countValue) :
    PositiveCountUpperSourceBridge countValue :=
  ⟨bridge.count_eq.le⟩

end PositiveCountUpperSourceBridge

end SparkInterval.TernaryGoldbach.ZetaHeadTuringMultiplicityDenotation

end
