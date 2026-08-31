/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

/-!
# Decoded PT21 DD radix-2 butterfly

The settled CUDA butterfly performs exactly three decoded calls:

```
weighted = dd_disk_mul_known_y_norm(second, root, root_norm)
left     = dd_disk_add_l1(first, weighted)
right    = dd_disk_sub_l1(first, weighted)
```

`RawButterflyBinding` records the static call linkage between those outputs.
Its theorem transports decoded input containment to both exact butterfly
outputs.  The binding is intended to be produced once by the source/ISA
refinement, not serialized for every runtime butterfly.
-/

set_option autoImplicit false

noncomputable section

namespace SparkInterval.Zeta.PT21SourceDDButterflyDenotation

open SparkInterval.Certified
open SparkInterval.Zeta.PT21SourceDDPrimitiveDenotation

/-- Exact raw call graph of one settled DD radix-2 butterfly. -/
structure RawButterflyBinding
    (firstRaw secondRaw rootRaw : RawDisk) (rootCenterNormBits : ℕ)
    (leftRaw rightRaw : RawDisk) : Type where
  weightedRaw : RawDisk
  multiply : KnownRightNormMulCallBinding secondRaw rootRaw weightedRaw
    rootCenterNormBits
  addLeft : AddCallBinding firstRaw weightedRaw leftRaw
  subtractRight : SubCallBinding firstRaw weightedRaw rightRaw

namespace RawButterflyBinding

/-- Both raw output disks decode and contain the literal exact butterfly
expressions. -/
theorem outputs_contain
    {firstRaw secondRaw rootRaw leftRaw rightRaw : RawDisk}
    {rootCenterNormBits : ℕ}
    (binding : RawButterflyBinding firstRaw secondRaw rootRaw
      rootCenterNormBits leftRaw rightRaw)
    {firstDisk secondDisk rootDisk : ComplexDisk}
    (hfirstDecode : firstRaw.decode = some firstDisk)
    (hsecondDecode : secondRaw.decode = some secondDisk)
    (hrootDecode : rootRaw.decode = some rootDisk)
    {first second root : ℂ}
    (hfirst : firstDisk.ContainsComplex first)
    (hsecond : secondDisk.ContainsComplex second)
    (hroot : rootDisk.ContainsComplex root) :
    ∃ leftDisk rightDisk : ComplexDisk,
      leftRaw.decode = some leftDisk ∧
      rightRaw.decode = some rightDisk ∧
      leftDisk.ContainsComplex (first + second * root) ∧
      rightDisk.ContainsComplex (first - second * root) := by
  rcases binding.multiply.output_contains hsecondDecode hrootDecode
      hsecond hroot with ⟨weightedDisk, hweightedDecode, hweighted⟩
  rcases binding.addLeft.output_contains hfirstDecode hweightedDecode
      hfirst hweighted with ⟨leftDisk, hleftDecode, hleft⟩
  rcases binding.subtractRight.output_contains hfirstDecode hweightedDecode
      hfirst hweighted with ⟨rightDisk, hrightDecode, hright⟩
  exact ⟨leftDisk, rightDisk, hleftDecode, hrightDecode, hleft, hright⟩

end RawButterflyBinding

/-- Universal static source implementation of the butterfly formula over the
admitted raw DD domain.  The five raw words remain explicit; this interface
does not pretend every rational disk is binary64 encodable. -/
structure RawButterflyImplementation where
  leftOutput : RawDisk → RawDisk → RawDisk → ℕ → RawDisk
  rightOutput : RawDisk → RawDisk → RawDisk → ℕ → RawDisk
  Safe : RawDisk → RawDisk → RawDisk → ℕ → Prop
  binding : ∀ first second root rootCenterNormBits,
    Safe first second root rootCenterNormBits →
    RawButterflyBinding first second root rootCenterNormBits
      (leftOutput first second root rootCenterNormBits)
      (rightOutput first second root rootCenterNormBits)

namespace RawButterflyImplementation

/-- Construct the literal three-call butterfly from reusable checked source
primitives.  Its safety predicate is exactly the conjunction of the three
executable call checks. -/
def ofPrimitives
    (ordinary : RawDiskPrimitiveImplementation)
    (knownNormMul : RawKnownRightNormMulImplementation) :
    RawButterflyImplementation where
  leftOutput := fun first second root rootCenterNormBits =>
    ordinary.addOutput first
      (knownNormMul.output second root rootCenterNormBits)
  rightOutput := fun first second root rootCenterNormBits =>
    ordinary.subOutput first
      (knownNormMul.output second root rootCenterNormBits)
  Safe := fun first second root rootCenterNormBits =>
    knownNormMul.Safe second root rootCenterNormBits ∧
    ordinary.addSafe first
      (knownNormMul.output second root rootCenterNormBits) ∧
    ordinary.subSafe first
      (knownNormMul.output second root rootCenterNormBits)
  binding := by
    intro first second root rootCenterNormBits hsafe
    let weighted := knownNormMul.output second root rootCenterNormBits
    exact {
      weightedRaw := weighted
      multiply := knownNormMul.binding second root rootCenterNormBits hsafe.1
      addLeft := ordinary.addBinding first weighted hsafe.2.1
      subtractRight := ordinary.subBinding first weighted hsafe.2.2
    }

end RawButterflyImplementation

end SparkInterval.Zeta.PT21SourceDDButterflyDenotation

end
