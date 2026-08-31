/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Zeta.PT21LadderGeometry

/-!
# Canonical request wire for the operational PT21 producer

This foundation-only module fixes the 16-byte request accepted by every
operational PT21 shard producer.  It proves that the canonical little-endian
encoder parses to exactly the requested `Fin 2830` index.  The proof is
symbolic in the index: it never evaluates a shard or a production artifact.

Keeping this wire proof below the analytic producer import stack prevents a
four-byte decoder proof from elaborating the Hardy-Z and Turing interfaces.
-/

set_option autoImplicit false

namespace SparkInterval.Zeta.PT21OperationalProducerDenotation

def requestMagic : List UInt8 :=
  [0x50, 0x54, 0x32, 0x31, 0x50, 0x52, 0x51, 0x31]

def requestVersion : Nat := 1
def requestBytes : Nat := 16

structure Request where
  shard : Nat
  shard_lt : shard < PT21Ladder.sourceShardCount

private def requestReadLE
    (width : Nat) (raw : ByteArray) (offset : Nat) : Option Nat :=
  if offset + width ≤ raw.size then
    some ((List.range width).foldl
      (fun value index =>
        value + (raw.get! (offset + index)).toNat * 256 ^ index) 0)
  else
    none

private def requestReadU32LE (raw : ByteArray) (offset : Nat) : Option Nat :=
  requestReadLE 4 raw offset

/-- Canonical bounded request parser: magic, `u32` version, `u32` shard. -/
def parseRequest (raw : ByteArray) : Option Request := do
  if raw.size = requestBytes then pure () else none
  if raw.extract 0 8 = requestMagic.toByteArray then pure () else none
  let version ← requestReadU32LE raw 8
  if version = requestVersion then pure () else none
  let shard ← requestReadU32LE raw 12
  if h : shard < PT21Ladder.sourceShardCount then
    pure { shard, shard_lt := h }
  else none

/-- Canonical four-byte little-endian field encoder for a request word. -/
def encodeRequestU32LE (value : Nat) : ByteArray :=
  [UInt8.ofNat (value % 256),
   UInt8.ofNat ((value / 256) % 256),
   UInt8.ofNat ((value / (256 ^ 2)) % 256),
   UInt8.ofNat ((value / (256 ^ 3)) % 256)].toByteArray

/-- Exact 16-byte request for one canonical operational shard. -/
def canonicalRequestBytes
    (shard : Fin PT21Ladder.sourceShardCount) : ByteArray :=
  requestMagic.toByteArray ++ encodeRequestU32LE requestVersion ++
    encodeRequestU32LE shard.val

/-- Typed request denoted by `canonicalRequestBytes`. -/
def requestForShard (shard : Fin PT21Ladder.sourceShardCount) : Request :=
  { shard := shard.val, shard_lt := shard.isLt }

private theorem byteArray_get!_eq_data
    (raw : ByteArray) (index : Nat) :
    raw.get! index = raw.data[index]! := by
  cases raw
  rfl

private theorem byteArray_get!_eq_getElem
    (raw : ByteArray) (index : Nat) (hindex : index < raw.size) :
    raw.get! index = raw[index] := by
  cases raw with
  | mk data =>
      simp only [ByteArray.get!]
      exact getElem!_pos data index hindex

private theorem getElem!_append_left
    (left right : ByteArray) (index : Nat) (hindex : index < left.size) :
    (left ++ right).get! index = left.get! index := by
  rw [byteArray_get!_eq_data, byteArray_get!_eq_data, ByteArray.data_append]
  have htotal : index < (left ++ right).size := by simp; omega
  rw [getElem!_pos (left.data ++ right.data) index (by simpa using htotal),
    getElem!_pos left.data index (by simpa using hindex)]
  exact Array.getElem_append_left (by simpa using hindex)

private theorem getElem!_append_right
    (left right : ByteArray) (index : Nat) (hindex : index < right.size) :
    (left ++ right).get! (left.size + index) = right.get! index := by
  rw [byteArray_get!_eq_data, byteArray_get!_eq_data, ByteArray.data_append]
  have htotal : left.size + index < (left ++ right).size := by simp; omega
  rw [getElem!_pos (left.data ++ right.data) (left.size + index)
      (by simpa using htotal),
    getElem!_pos right.data index (by simpa using hindex)]
  simpa using Array.getElem_append_right (xs := left.data) (ys := right.data)
    (i := left.size + index) (by omega)

private theorem getElem!_append_middle
    (head field tail : ByteArray) (index : Nat)
    (hindex : index < field.size) :
    ((head ++ field) ++ tail).get! (head.size + index) =
      field.get! index := by
  rw [getElem!_append_left (head ++ field) tail
    (head.size + index) (by simp; omega)]
  exact getElem!_append_right head field index hindex

private theorem get!_toByteArray
    (values : List UInt8) (index : Nat) (hindex : index < values.length) :
    values.toByteArray.get! index = values[index] := by
  rw [byteArray_get!_eq_getElem values.toByteArray index (by simpa)]
  exact List.getElem_toByteArray

private theorem foldl_four
    (f : Nat → Nat → Nat) (initial a b c d : Nat) :
    List.foldl f initial [a, b, c, d] =
      f (f (f (f initial a) b) c) d := by
  rfl

private def readStep (raw : ByteArray) (offset value index : Nat) : Nat :=
  value + (raw.get! (offset + index)).toNat * 256 ^ index

private theorem requestReadU32LE_eq_foldFour
    (raw : ByteArray) (offset : Nat) (hbound : offset + 4 ≤ raw.size) :
    requestReadU32LE raw offset =
      some (readStep raw offset
        (readStep raw offset
          (readStep raw offset (readStep raw offset 0 0) 1) 2) 3) := by
  unfold requestReadU32LE requestReadLE
  change (if offset + 4 ≤ raw.size then
      some (List.foldl (readStep raw offset) 0 (List.range 4)) else none) = _
  rw [if_pos hbound]
  rw [show List.range 4 = [0, 1, 2, 3] by rfl]
  rw [foldl_four]

private theorem get!_four_zero (b0 b1 b2 b3 : UInt8) :
    [b0, b1, b2, b3].toByteArray.get! 0 = b0 := by
  rw [get!_toByteArray [b0, b1, b2, b3] 0 (by simp)]
  rfl

private theorem get!_four_one (b0 b1 b2 b3 : UInt8) :
    [b0, b1, b2, b3].toByteArray.get! 1 = b1 := by
  rw [get!_toByteArray [b0, b1, b2, b3] 1 (by simp)]
  rfl

private theorem get!_four_two (b0 b1 b2 b3 : UInt8) :
    [b0, b1, b2, b3].toByteArray.get! 2 = b2 := by
  rw [get!_toByteArray [b0, b1, b2, b3] 2 (by simp)]
  rfl

private theorem get!_four_three (b0 b1 b2 b3 : UInt8) :
    [b0, b1, b2, b3].toByteArray.get! 3 = b3 := by
  rw [get!_toByteArray [b0, b1, b2, b3] 3 (by simp)]
  rfl

private def decodeFour (b0 b1 b2 b3 : UInt8) : Nat :=
  (((0 + b0.toNat * 256 ^ 0) + b1.toNat * 256 ^ 1) +
    b2.toNat * 256 ^ 2) + b3.toNat * 256 ^ 3

private theorem requestReadU32LE_append_four
    (head tail : ByteArray) (b0 b1 b2 b3 : UInt8) :
    requestReadU32LE
        ((head ++ [b0, b1, b2, b3].toByteArray) ++ tail) head.size =
      some (decodeFour b0 b1 b2 b3) := by
  rw [requestReadU32LE_eq_foldFour _ _ (by simp)]
  congr 1
  unfold readStep decodeFour
  rw [getElem!_append_middle head
      [b0, b1, b2, b3].toByteArray tail 0 (by simp),
    getElem!_append_middle head
      [b0, b1, b2, b3].toByteArray tail 1 (by simp),
    getElem!_append_middle head
      [b0, b1, b2, b3].toByteArray tail 2 (by simp),
    getElem!_append_middle head
      [b0, b1, b2, b3].toByteArray tail 3 (by simp)]
  rw [get!_four_zero, get!_four_one, get!_four_two, get!_four_three]

private theorem decodeFour_encodeRequestU32LE
    (value : Nat) (hvalue : value < 256 ^ 4) :
    decodeFour
      (UInt8.ofNat (value % 256))
      (UInt8.ofNat (value / 256 % 256))
      (UInt8.ofNat (value / 256 ^ 2 % 256))
      (UInt8.ofNat (value / 256 ^ 3 % 256)) = value := by
  unfold decodeFour
  simp only [UInt8.toNat_ofNat']
  simp only [Nat.reducePow, Nat.mod_mod, Nat.zero_add, Nat.mul_one] at hvalue ⊢
  omega

@[simp] theorem encodeRequestU32LE_size (value : Nat) :
    (encodeRequestU32LE value).size = 4 := by
  simp [encodeRequestU32LE]

private theorem requestReadU32LE_append_encodeRequestU32LE
    (head tail : ByteArray) (value : Nat) (hvalue : value < 256 ^ 4) :
    requestReadU32LE
        ((head ++ encodeRequestU32LE value) ++ tail) head.size = some value := by
  unfold encodeRequestU32LE
  rw [requestReadU32LE_append_four]
  rw [decodeFour_encodeRequestU32LE value hvalue]

private theorem requestReadU32LE_append_encodeRequestU32LE_last
    (head : ByteArray) (value : Nat) (hvalue : value < 256 ^ 4) :
    requestReadU32LE
        (head ++ encodeRequestU32LE value) head.size = some value := by
  simpa using requestReadU32LE_append_encodeRequestU32LE
    head ByteArray.empty value hvalue

@[simp] theorem canonicalRequestBytes_size
    (shard : Fin PT21Ladder.sourceShardCount) :
    (canonicalRequestBytes shard).size = requestBytes := by
  unfold canonicalRequestBytes
  simp [requestBytes, requestMagic]

theorem canonicalRequestBytes_magic
    (shard : Fin PT21Ladder.sourceShardCount) :
    (canonicalRequestBytes shard).extract 0 8 = requestMagic.toByteArray := by
  unfold canonicalRequestBytes
  rw [ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_left (by simp [requestMagic])

theorem canonicalRequestBytes_version
    (shard : Fin PT21Ladder.sourceShardCount) :
    requestReadU32LE (canonicalRequestBytes shard) 8 =
      some requestVersion := by
  unfold canonicalRequestBytes
  rw [show 8 = requestMagic.toByteArray.size by simp [requestMagic]]
  exact requestReadU32LE_append_encodeRequestU32LE requestMagic.toByteArray
    (encodeRequestU32LE shard.val) requestVersion (by simp [requestVersion])

theorem canonicalRequestBytes_shard
    (shard : Fin PT21Ladder.sourceShardCount) :
    requestReadU32LE (canonicalRequestBytes shard) 12 =
      some shard.val := by
  unfold canonicalRequestBytes
  rw [ByteArray.append_assoc]
  rw [show 12 =
      (requestMagic.toByteArray ++ encodeRequestU32LE requestVersion).size by
    simp [requestMagic]]
  apply requestReadU32LE_append_encodeRequestU32LE_last
  have hshard : shard.val < 2_830 := by
    simpa [PT21Ladder.sourceShardCount] using shard.isLt
  simp only [Nat.reducePow]
  omega

private theorem parseRequest_eq_some_of_fields
    (raw : ByteArray) (shard : Nat)
    (hshard_lt : shard < PT21Ladder.sourceShardCount)
    (hsize : raw.size = requestBytes)
    (hmagic : raw.extract 0 8 = requestMagic.toByteArray)
    (hversion : requestReadU32LE raw 8 = some requestVersion)
    (hshard : requestReadU32LE raw 12 = some shard) :
    parseRequest raw = some { shard, shard_lt := hshard_lt } := by
  unfold parseRequest
  rw [hsize]
  simp only [↓reduceIte]
  rw [hmagic]
  simp only [↓reduceIte]
  rw [hversion]
  simp only [Option.bind_eq_bind, Option.bind_some]
  simp only [if_true]
  rw [hshard]
  simp only [Option.bind_some]
  rw [dif_pos hshard_lt]
  rfl

/-- The canonical request bytes decode to exactly their `Fin 2830` shard.

This is the static parser/index theorem used by every compiled shard run; a
receipt therefore needs to assert only byte execution, never its own request
index or a caller-supplied parsing fact. -/
theorem parseRequest_canonicalRequestBytes
    (shard : Fin PT21Ladder.sourceShardCount) :
    parseRequest (canonicalRequestBytes shard) = some (requestForShard shard) := by
  exact parseRequest_eq_some_of_fields
    (canonicalRequestBytes shard) shard.val shard.isLt
    (canonicalRequestBytes_size shard)
    (canonicalRequestBytes_magic shard)
    (canonicalRequestBytes_version shard)
    (canonicalRequestBytes_shard shard)

end SparkInterval.Zeta.PT21OperationalProducerDenotation
