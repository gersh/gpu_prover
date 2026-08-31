/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDiskPrimitives
import SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-!
# Trace-free source denotation for PT21 Hermitian preprocessing

The final PT21 transform executes `dd_hermidft_preprocess` before its last
radix-2 transform.  This module transcribes that pointwise kernel and proves
it from the reusable `DiskPrimitives` contract.  The exceptional zero slot,
conjugate mirror, root multiplication, odd-slot `omega` multiplication, and
final addition are all explicit.

The proof is symbolic in the output index.  It neither evaluates nor
materializes the 65,536-entry production state and carries no per-index
certificate trace.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceHermidftDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceRadix2Denotation
open SparkInterval.Zeta.PT21SourceDiskUnaryDenotation

/-- Embed an output index into the `reducedLength + 1` half-spectrum table. -/
def halfSpectrumIndex {reducedLength : ℕ} (index : Fin reducedLength) :
    Fin (reducedLength + 1) :=
  ⟨index.val, by omega⟩

/-- Source mirror address `reducedLength - index`. -/
def mirrorSpectrumIndex {reducedLength : ℕ} (index : Fin reducedLength) :
    Fin (reducedLength + 1) :=
  ⟨reducedLength - index.val, by omega⟩

/-- Exceptional source address `half_spectrum[reducedLength]`. -/
def terminalSpectrumIndex (reducedLength : ℕ) : Fin (reducedLength + 1) :=
  ⟨reducedLength, by omega⟩

/-- Exact complex expression denoted by one source Hermitian-preprocessing
worker. -/
noncomputable def exactHermidftPreprocess {reducedLength : ℕ}
    (halfSpectrum : Fin (reducedLength + 1) → ℂ)
    (roots : ℕ → ℂ) (omegaValue : ℂ)
    (index : Fin reducedLength) : ℂ :=
  if index.val = 0 then
    hermidftEndpoint
      (halfSpectrum (halfSpectrumIndex index))
      (halfSpectrum (terminalSpectrumIndex reducedLength))
  else
    let value := halfSpectrum (halfSpectrumIndex index)
    let mirror := starRingEnd ℂ
      (halfSpectrum (mirrorSpectrumIndex index))
    let pairSum := mirror + value
    let unweightedDifference := Complex.I * (value - mirror)
    let rootedDifference := unweightedDifference * roots (index.val / 2)
    let pairDifference :=
      if index.val % 2 ≠ 0 then rootedDifference * omegaValue
      else rootedDifference
    pairDifference + pairSum

/-- Literal disk program for `dd_hermidft_preprocess`. -/
def diskHermidftPreprocess {reducedLength : ℕ} (ops : DiskPrimitives)
    (halfSpectrum : Fin (reducedLength + 1) → ComplexDisk)
    (rootDisks : ℕ → ComplexDisk) (omegaDisk : ComplexDisk)
    (index : Fin reducedLength) : ComplexDisk :=
  if index.val = 0 then
    let left := ops.mul
      (realProjectionDisk
        (halfSpectrum (halfSpectrumIndex index)))
      onePlusI
    let right := ops.mul
      (realProjectionDisk
        (halfSpectrum (terminalSpectrumIndex reducedLength)))
      oneMinusI
    ops.add left right
  else
    let value := halfSpectrum (halfSpectrumIndex index)
    let mirror := conjugateDisk
      (halfSpectrum (mirrorSpectrumIndex index))
    let pairSum := ops.add mirror value
    let unweightedDifference :=
      timesIDisk
        (ops.sub value mirror)
    let rootedDifference := ops.mul unweightedDifference
      (rootDisks (index.val / 2))
    let pairDifference :=
      if index.val % 2 ≠ 0 then ops.mul rootedDifference omegaDisk
      else rootedDifference
    ops.add pairDifference pairSum

/-- The complete source Hermitian-preprocessing formula preserves exact
containment at every index, including the exceptional zero endpoint and the
odd-`omega` branch. -/
theorem diskHermidftPreprocess_contains {reducedLength : ℕ}
    {ops : DiskPrimitives}
    {halfSpectrum : Fin (reducedLength + 1) → ComplexDisk}
    {exactHalfSpectrum : Fin (reducedLength + 1) → ℂ}
    {rootDisks : ℕ → ComplexDisk} {roots : ℕ → ℂ}
    {omegaDisk : ComplexDisk} {omegaValue : ℂ}
    (hhalf : ∀ index,
      (halfSpectrum index).ContainsComplex (exactHalfSpectrum index))
    (hroots : ∀ index,
      (rootDisks index).ContainsComplex (roots index))
    (homega : omegaDisk.ContainsComplex omegaValue) :
    ∀ index : Fin reducedLength,
      (diskHermidftPreprocess ops halfSpectrum rootDisks omegaDisk index)
        |>.ContainsComplex
          (exactHermidftPreprocess exactHalfSpectrum roots omegaValue index) := by
  intro index
  by_cases hzero : index.val = 0
  · have hleftProjection :=
      realProjectionDisk_contains
        (hhalf (halfSpectrumIndex index))
    have hrightProjection :=
      realProjectionDisk_contains
        (hhalf (terminalSpectrumIndex reducedLength))
    have hleft := ops.mul_contains hleftProjection
      onePlusI_contains
    have hright := ops.mul_contains hrightProjection
      oneMinusI_contains
    have hsum := ops.add_contains hleft hright
    simpa [diskHermidftPreprocess, exactHermidftPreprocess, hzero,
      hermidftEndpoint_eq] using hsum
  · let value := exactHalfSpectrum (halfSpectrumIndex index)
    let mirror := starRingEnd ℂ
      (exactHalfSpectrum (mirrorSpectrumIndex index))
    have hvalue :
        (halfSpectrum (halfSpectrumIndex index)).ContainsComplex value :=
      hhalf (halfSpectrumIndex index)
    have hmirror :
        (conjugateDisk
          (halfSpectrum (mirrorSpectrumIndex index))).ContainsComplex mirror :=
      conjugateDisk_contains
        (hhalf (mirrorSpectrumIndex index))
    have hsum := ops.add_contains hmirror hvalue
    have hdifference := ops.sub_contains hvalue hmirror
    have hiDifference :=
      timesIDisk_contains hdifference
    have hrooted := ops.mul_contains hiDifference (hroots (index.val / 2))
    by_cases hodd : index.val % 2 ≠ 0
    · have homegaProduct := ops.mul_contains hrooted homega
      have hfinal := ops.add_contains homegaProduct hsum
      simpa [diskHermidftPreprocess, exactHermidftPreprocess, hzero,
        hodd, value, mirror] using hfinal
    · have hfinal := ops.add_contains hrooted hsum
      simpa [diskHermidftPreprocess, exactHermidftPreprocess, hzero,
        hodd, value, mirror] using hfinal

end SparkInterval.Zeta.PT21SourceHermidftDenotation

end
