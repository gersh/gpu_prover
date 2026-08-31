/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorWire

/-!
# Canonical requests for the bounded A.7 interval evaluator

This module supplies the encoder missing from the `TGA7ERQ1` request format
and a canonical, gap-free roster of at-most-128-leaf requests.  All proofs are
symbolic in the manifest and certificate length.  In particular, this file
does not evaluate a retained leaf or run an interval program.
-/

set_option autoImplicit false

namespace SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorRequest

open A7BoundaryCertificate
open A7BoundaryIntervalEvaluatorDenotation
open A7BoundaryIntervalEvaluatorWire

/-! ## Fixed-width request encoder -/

def encodeU32LE (value : Nat) : ByteArray :=
  [UInt8.ofNat (value % 256),
   UInt8.ofNat ((value / 256) % 256),
   UInt8.ofNat ((value / (256 ^ 2)) % 256),
   UInt8.ofNat ((value / (256 ^ 3)) % 256)].toByteArray

def encodeU64LE (value : Nat) : ByteArray :=
  [UInt8.ofNat ((value % (256 ^ 4)) % 256),
   UInt8.ofNat ((value % (256 ^ 4)) / 256 % 256),
   UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 2 % 256),
   UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 3 % 256),
   UInt8.ofNat ((value / (256 ^ 4)) % 256),
   UInt8.ofNat ((value / (256 ^ 4)) / 256 % 256),
   UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 2 % 256),
   UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 3 % 256)].toByteArray

def zeroReserved : ByteArray :=
  (List.replicate 16 (0 : UInt8)).toByteArray

def requestFor (manifest : Manifest) (shard : ShardRequest) : Request where
  shard := shard
  totalLeafCount := manifest.totalLeafCount
  certificateSHA256 := manifest.certificateSHA256
  approximationSHA256 := manifest.approximationSHA256

/-- The fixed 96-byte prefix of a canonical `TGA7ERQ1` request.  Keeping the
prefix named makes the final reserved-field proof small and avoids expanding
the complete request inside `ByteArray.extract`. -/
def canonicalRequestPrefix (manifest : Manifest)
    (shard : ShardRequest) : ByteArray :=
  requestMagic.toByteArray ++
    encodeU32LE formatVersion ++
    encodeU32LE requestBytes ++
    encodeU64LE shard.offset ++
    encodeU32LE shard.count ++
    encodeU32LE manifest.totalLeafCount ++
    manifest.certificateSHA256 ++
    manifest.approximationSHA256

/-- Exact canonical `TGA7ERQ1` spelling of one typed request. -/
def canonicalRequestBytes (manifest : Manifest)
    (shard : ShardRequest) : ByteArray :=
  canonicalRequestPrefix manifest shard ++ zeroReserved

/-- Static conditions under which a manifest has one canonical request
spelling for every well-formed shard of `certificate`. -/
structure ManifestReady (manifest : Manifest)
    (certificate : Certificate) : Prop where
  totalLeafCount_eq : manifest.totalLeafCount = certificate.leaves.length
  totalLeafCount_pos : 0 < manifest.totalLeafCount
  totalLeafCount_u32 : manifest.totalLeafCount < 256 ^ 4
  certificateDigestSize : manifest.certificateSHA256.size = 32
  approximationDigestSize : manifest.approximationSHA256.size = 32
  certificateDigestNonzero :
    A7BoundaryWire.digestNonzero manifest.certificateSHA256 = true
  approximationDigestNonzero :
    A7BoundaryWire.digestNonzero manifest.approximationSHA256 = true

@[simp] theorem encodeU32LE_size (value : Nat) :
    (encodeU32LE value).size = 4 := by
  simp [encodeU32LE]

@[simp] theorem encodeU64LE_size (value : Nat) :
    (encodeU64LE value).size = 8 := by
  simp [encodeU64LE]

@[simp] theorem zeroReserved_size : zeroReserved.size = 16 := by
  simp [zeroReserved]

private theorem checkedSlice?_append_middle
    (head field tail : ByteArray) :
    A7BoundaryWire.checkedSlice? ((head ++ field) ++ tail)
        head.size field.size = some field := by
  unfold A7BoundaryWire.checkedSlice?
  rw [if_pos (by simp)]
  congr 1
  rw [show head.size + field.size = (head ++ field).size by simp]
  rw [ByteArray.extract_append_size_left]
  simpa using
    (ByteArray.extract_append_size_add
      (a := head) (b := field) (i := 0) (j := field.size))

private theorem checkedSlice?_append_middle_right
    (head field tail : ByteArray) :
    A7BoundaryWire.checkedSlice? (head ++ (field ++ tail))
        head.size field.size = some field := by
  rw [← ByteArray.append_assoc]
  exact checkedSlice?_append_middle head field tail

private theorem byteArray_get!_eq_getElem
    (raw : ByteArray) (index : Nat) (hindex : index < raw.size) :
    raw.get! index = raw[index] := by
  cases raw with
  | mk data =>
      simp only [ByteArray.get!]
      exact getElem!_pos data index hindex

private theorem get!_toByteArray
    (values : List UInt8) (index : Nat) (hindex : index < values.length) :
    values.toByteArray.get! index = values[index] := by
  rw [byteArray_get!_eq_getElem values.toByteArray index (by simpa)]
  exact List.getElem_toByteArray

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

private def decodeEight (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  (((((((0 + b0.toNat * 256 ^ 0) + b1.toNat * 256 ^ 1) +
    b2.toNat * 256 ^ 2) + b3.toNat * 256 ^ 3) +
    b4.toNat * 256 ^ 4) + b5.toNat * 256 ^ 5) +
    b6.toNat * 256 ^ 6) + b7.toNat * 256 ^ 7

private theorem decodeEight_eq_split
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    decodeEight b0 b1 b2 b3 b4 b5 b6 b7 =
      decodeFour b0 b1 b2 b3 +
        256 ^ 4 * decodeFour b4 b5 b6 b7 := by
  simp only [decodeEight, decodeFour]
  ring

private theorem decodeFour_encodeU32LE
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

private theorem decodeEight_encodeU64LE
    (value : Nat) (hvalue : value < 256 ^ 8) :
    decodeEight
      (UInt8.ofNat ((value % (256 ^ 4)) % 256))
      (UInt8.ofNat ((value % (256 ^ 4)) / 256 % 256))
      (UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 2 % 256))
      (UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 3 % 256))
      (UInt8.ofNat ((value / (256 ^ 4)) % 256))
      (UInt8.ofNat ((value / (256 ^ 4)) / 256 % 256))
      (UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 2 % 256))
      (UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 3 % 256)) = value := by
  have hbase : 0 < 256 ^ 4 := by positivity
  have hlo : value % (256 ^ 4) < 256 ^ 4 := Nat.mod_lt _ hbase
  have hhi : value / (256 ^ 4) < 256 ^ 4 := by
    apply (Nat.div_lt_iff_lt_mul hbase).2
    norm_num at hvalue ⊢
    exact hvalue
  rw [decodeEight_eq_split]
  rw [decodeFour_encodeU32LE (value % (256 ^ 4)) hlo]
  rw [decodeFour_encodeU32LE (value / (256 ^ 4)) hhi]
  exact Nat.mod_add_div value (256 ^ 4)

private theorem foldl_four
    (f : Nat → Nat → Nat) (initial a b c d : Nat) :
    List.foldl f initial [a, b, c, d] =
      f (f (f (f initial a) b) c) d := by
  rfl

private theorem foldl_eight
    (f : Nat → Nat → Nat)
    (initial a b c d e g h i : Nat) :
    List.foldl f initial [a, b, c, d, e, g, h, i] =
      f (f (f (f (f (f (f (f initial a) b) c) d) e) g) h) i := by
  rfl

private theorem foldDecodeFour (b0 b1 b2 b3 : UInt8) :
    (List.range 4).foldl
        (fun value index =>
          value + ([b0, b1, b2, b3].toByteArray.get! index).toNat *
            256 ^ index) 0 =
      decodeFour b0 b1 b2 b3 := by
  rw [show List.range 4 = [0, 1, 2, 3] by rfl]
  rw [foldl_four]
  rw [get!_four_zero, get!_four_one, get!_four_two, get!_four_three]
  rfl

private theorem foldDecodeEight (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (List.range 8).foldl
        (fun value index =>
          value + ([b0, b1, b2, b3, b4, b5, b6, b7].toByteArray.get!
            index).toNat * 256 ^ index) 0 =
      decodeEight b0 b1 b2 b3 b4 b5 b6 b7 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl]
  rw [foldl_eight]
  rw [get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 0 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 1 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 2 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 3 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 4 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 5 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 6 (by simp),
    get!_toByteArray [b0, b1, b2, b3, b4, b5, b6, b7] 7 (by simp)]
  rfl

private theorem readU32LE_append_four
    (head tail : ByteArray) (b0 b1 b2 b3 : UInt8) :
    A7BoundaryWire.readU32LE
        ((head ++ [b0, b1, b2, b3].toByteArray) ++ tail) head.size =
      some (decodeFour b0 b1 b2 b3) := by
  unfold A7BoundaryWire.readU32LE A7BoundaryWire.readLE
  rw [show (4 : Nat) = [b0, b1, b2, b3].toByteArray.size by simp]
  rw [checkedSlice?_append_middle]
  exact congrArg some (foldDecodeFour b0 b1 b2 b3)

private theorem readU64LE_append_eight
    (head tail : ByteArray) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    A7BoundaryWire.readU64LE
        ((head ++ [b0, b1, b2, b3, b4, b5, b6, b7].toByteArray) ++ tail)
          head.size =
      some (decodeEight b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold A7BoundaryWire.readU64LE A7BoundaryWire.readLE
  rw [show (8 : Nat) =
    [b0, b1, b2, b3, b4, b5, b6, b7].toByteArray.size by simp]
  rw [checkedSlice?_append_middle]
  exact congrArg some (foldDecodeEight b0 b1 b2 b3 b4 b5 b6 b7)

private theorem readU32LE_append_encodeU32LE
    (head tail : ByteArray) (value : Nat) (hvalue : value < 256 ^ 4) :
    A7BoundaryWire.readU32LE
        ((head ++ encodeU32LE value) ++ tail) head.size = some value := by
  exact (readU32LE_append_four head tail
    (UInt8.ofNat (value % 256))
    (UInt8.ofNat (value / 256 % 256))
    (UInt8.ofNat (value / 256 ^ 2 % 256))
    (UInt8.ofNat (value / 256 ^ 3 % 256))).trans
      (congrArg some (decodeFour_encodeU32LE value hvalue))

private theorem readU64LE_append_encodeU64LE
    (head tail : ByteArray) (value : Nat) (hvalue : value < 256 ^ 8) :
    A7BoundaryWire.readU64LE
        ((head ++ encodeU64LE value) ++ tail) head.size = some value := by
  exact (readU64LE_append_eight head tail
    (UInt8.ofNat ((value % (256 ^ 4)) % 256))
    (UInt8.ofNat ((value % (256 ^ 4)) / 256 % 256))
    (UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 2 % 256))
    (UInt8.ofNat ((value % (256 ^ 4)) / 256 ^ 3 % 256))
    (UInt8.ofNat ((value / (256 ^ 4)) % 256))
    (UInt8.ofNat ((value / (256 ^ 4)) / 256 % 256))
    (UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 2 % 256))
    (UInt8.ofNat ((value / (256 ^ 4)) / 256 ^ 3 % 256))).trans
      (congrArg some (decodeEight_encodeU64LE value hvalue))

private theorem readDigest_append_middle
    (head digest tail : ByteArray) (hsize : digest.size = 32) :
    A7BoundaryWire.readDigest ((head ++ digest) ++ tail) head.size =
      some digest := by
  unfold A7BoundaryWire.readDigest
  rw [show (32 : Nat) = digest.size by omega]
  exact checkedSlice?_append_middle head digest tail

private theorem readU32LE_append_encodeU32LE_right
    (head tail : ByteArray) (value : Nat) (hvalue : value < 256 ^ 4) :
    A7BoundaryWire.readU32LE
        (head ++ (encodeU32LE value ++ tail)) head.size = some value := by
  rw [← ByteArray.append_assoc]
  exact readU32LE_append_encodeU32LE head tail value hvalue

private theorem readU64LE_append_encodeU64LE_right
    (head tail : ByteArray) (value : Nat) (hvalue : value < 256 ^ 8) :
    A7BoundaryWire.readU64LE
        (head ++ (encodeU64LE value ++ tail)) head.size = some value := by
  rw [← ByteArray.append_assoc]
  exact readU64LE_append_encodeU64LE head tail value hvalue

private theorem readDigest_append_middle_right
    (head digest tail : ByteArray) (hsize : digest.size = 32) :
    A7BoundaryWire.readDigest (head ++ (digest ++ tail)) head.size =
      some digest := by
  rw [← ByteArray.append_assoc]
  exact readDigest_append_middle head digest tail hsize

@[simp] theorem canonicalRequestBytes_size
    {manifest : Manifest} {certificate : Certificate}
    (ready : ManifestReady manifest certificate) (shard : ShardRequest) :
    (canonicalRequestBytes manifest shard).size = requestBytes := by
  have hmagic : requestMagic.toByteArray.size = 8 := by
    norm_num [requestMagic]
  simp only [canonicalRequestBytes, canonicalRequestPrefix,
    ByteArray.size_append, hmagic,
    encodeU32LE_size, encodeU64LE_size, zeroReserved_size]
  rw [ready.certificateDigestSize, ready.approximationDigestSize]
  rfl

private theorem canonical_magic
    (manifest : Manifest) (shard : ShardRequest) :
    BaseWire.checkedSlice? (canonicalRequestBytes manifest shard) 0 8 =
      some requestMagic.toByteArray := by
  change A7BoundaryWire.checkedSlice?
    (canonicalRequestBytes manifest shard) 0 8 = _
  unfold A7BoundaryWire.checkedSlice?
  rw [if_pos (by simp [canonicalRequestBytes, canonicalRequestPrefix])]
  congr 1

private theorem canonical_version
    (manifest : Manifest) (shard : ShardRequest) :
    BaseWire.readU32LE (canonicalRequestBytes manifest shard) 8 =
      some formatVersion := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 8 = requestMagic.toByteArray.size by simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readU32LE_append_encodeU32LE_right requestMagic.toByteArray
      (encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount ++
        manifest.certificateSHA256 ++ manifest.approximationSHA256 ++
        zeroReserved)
      formatVersion (by norm_num [formatVersion])

private theorem canonical_encodedBytes
    (manifest : Manifest) (shard : ShardRequest) :
    BaseWire.readU32LE (canonicalRequestBytes manifest shard) 12 =
      some requestBytes := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 12 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion).size by
    simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readU32LE_append_encodeU32LE_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion)
      (encodeU64LE shard.offset ++ encodeU32LE shard.count ++
        encodeU32LE manifest.totalLeafCount ++ manifest.certificateSHA256 ++
        manifest.approximationSHA256 ++ zeroReserved)
      requestBytes (by simp [requestBytes])

private theorem canonical_offset
    (manifest : Manifest) (shard : ShardRequest)
    (hoffset : shard.offset < 256 ^ 8) :
    BaseWire.readU64LE (canonicalRequestBytes manifest shard) 16 =
      some shard.offset := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 16 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes).size by simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readU64LE_append_encodeU64LE_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes)
      (encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount ++
        manifest.certificateSHA256 ++ manifest.approximationSHA256 ++
        zeroReserved) shard.offset hoffset

private theorem canonical_count
    (manifest : Manifest) (shard : ShardRequest)
    (hcount : shard.count < 256 ^ 4) :
    BaseWire.readU32LE (canonicalRequestBytes manifest shard) 24 =
      some shard.count := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 24 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset).size by
    simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readU32LE_append_encodeU32LE_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset)
      (encodeU32LE manifest.totalLeafCount ++ manifest.certificateSHA256 ++
        manifest.approximationSHA256 ++ zeroReserved) shard.count hcount

private theorem canonical_total
    (manifest : Manifest) (shard : ShardRequest)
    (htotal : manifest.totalLeafCount < 256 ^ 4) :
    BaseWire.readU32LE (canonicalRequestBytes manifest shard) 28 =
      some manifest.totalLeafCount := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 28 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count).size by simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readU32LE_append_encodeU32LE_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count)
      (manifest.certificateSHA256 ++ manifest.approximationSHA256 ++
        zeroReserved) manifest.totalLeafCount htotal

private theorem canonical_certificateDigest
    (manifest : Manifest) (shard : ShardRequest)
    (hsize : manifest.certificateSHA256.size = 32) :
    BaseWire.readDigest (canonicalRequestBytes manifest shard) 32 =
      some manifest.certificateSHA256 := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 32 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount).size by
    simp [requestMagic]]
  simpa only [ByteArray.append_assoc] using
    readDigest_append_middle_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount)
      manifest.certificateSHA256
      (manifest.approximationSHA256 ++ zeroReserved) hsize

private theorem canonical_approximationDigest
    (manifest : Manifest) (shard : ShardRequest)
    (hcertificateSize : manifest.certificateSHA256.size = 32)
    (hsize : manifest.approximationSHA256.size = 32) :
    BaseWire.readDigest (canonicalRequestBytes manifest shard) 64 =
      some manifest.approximationSHA256 := by
  unfold canonicalRequestBytes canonicalRequestPrefix
  rw [show 64 =
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount ++
        manifest.certificateSHA256).size by
    simp [requestMagic, hcertificateSize]]
  simpa only [ByteArray.append_assoc] using
    readDigest_append_middle_right
      (requestMagic.toByteArray ++ encodeU32LE formatVersion ++
        encodeU32LE requestBytes ++ encodeU64LE shard.offset ++
        encodeU32LE shard.count ++ encodeU32LE manifest.totalLeafCount ++
        manifest.certificateSHA256)
      manifest.approximationSHA256 zeroReserved hsize

private theorem canonical_reserved
    (manifest : Manifest) (shard : ShardRequest)
    (hcertificateSize : manifest.certificateSHA256.size = 32)
    (happroximationSize : manifest.approximationSHA256.size = 32) :
    BaseWire.checkedSlice? (canonicalRequestBytes manifest shard) 96 16 =
      some zeroReserved := by
  have hprefix : (canonicalRequestPrefix manifest shard).size = 96 := by
    simp [canonicalRequestPrefix, requestMagic, hcertificateSize,
      happroximationSize]
  change A7BoundaryWire.checkedSlice?
    (canonicalRequestBytes manifest shard) 96 16 = _
  rw [show canonicalRequestBytes manifest shard =
      canonicalRequestPrefix manifest shard ++ zeroReserved by rfl, ← hprefix]
  rw [show (16 : Nat) = zeroReserved.size by simp]
  simpa only [ByteArray.append_empty] using
    checkedSlice?_append_middle (canonicalRequestPrefix manifest shard)
      zeroReserved ByteArray.empty

/-! Keeping parser reduction generic prevents the 112-byte instantiated
term from being duplicated at every monadic branch. -/

private theorem parseRequest_eq_some_of_fields
    (raw : ByteArray) (offset count totalLeafCount : Nat)
    (certificateSHA256 approximationSHA256 : ByteArray)
    (hsize : raw.size = requestBytes)
    (hmagic : BaseWire.checkedSlice? raw 0 8 =
      some requestMagic.toByteArray)
    (hversion : BaseWire.readU32LE raw 8 = some formatVersion)
    (hencodedBytes : BaseWire.readU32LE raw 12 = some requestBytes)
    (hoffset : BaseWire.readU64LE raw 16 = some offset)
    (hcountRead : BaseWire.readU32LE raw 24 = some count)
    (hcount : 0 < count ∧ count ≤ maximumLeaves)
    (htotalRead : BaseWire.readU32LE raw 28 = some totalLeafCount)
    (htotal : 0 < totalLeafCount ∧ offset + count ≤ totalLeafCount)
    (hcertificate : BaseWire.readDigest raw 32 = some certificateSHA256)
    (happroximation : BaseWire.readDigest raw 64 = some approximationSHA256)
    (hdigests : BaseWire.digestNonzero certificateSHA256 = true ∧
      BaseWire.digestNonzero approximationSHA256 = true)
    (hreserved : BaseWire.checkedSlice? raw 96 16 = some zeroReserved) :
    parseRequest raw = some {
      shard := ⟨offset, count⟩
      totalLeafCount
      certificateSHA256
      approximationSHA256
    } := by
  unfold parseRequest
  rw [hsize]
  rw [if_pos rfl]
  rw [hmagic]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [if_pos True.intro]
  rw [hversion]
  simp only [Option.bind_some]
  rw [if_pos True.intro]
  rw [hencodedBytes]
  simp only [Option.bind_some]
  rw [if_pos True.intro]
  rw [hoffset]
  simp only [Option.bind_some]
  rw [hcountRead]
  simp only [Option.bind_some]
  rw [if_pos (by simp [hcount.1, hcount.2])]
  rw [htotalRead]
  simp only [Option.bind_some]
  rw [if_pos (by simp [htotal.1, htotal.2])]
  rw [hcertificate]
  simp only [Option.bind_some]
  rw [happroximation]
  simp only [Option.bind_some]
  rw [if_pos (by simp [hdigests.1, hdigests.2])]
  rw [hreserved]
  simp only [Option.bind_some]
  simp [zeroReserved]

/-- The canonical request spelling decodes to the exact typed request. -/
theorem parseRequest_canonicalRequestBytes
    {manifest : Manifest} {certificate : Certificate}
    (ready : ManifestReady manifest certificate) (shard : ShardRequest)
    (wellFormed : shard.WellFormed certificate) :
    parseRequest (canonicalRequestBytes manifest shard) =
      some (requestFor manifest shard) := by
  have hcountU32 : shard.count < 256 ^ 4 := by
    have := wellFormed.2.1
    norm_num [maximumShardLeaves] at this ⊢
    omega
  have hoffsetTotal : shard.offset < manifest.totalLeafCount := by
    have hcountPos : 0 < shard.count := wellFormed.1
    have hend : shard.offset + shard.count ≤ manifest.totalLeafCount := by
      simpa only [ready.totalLeafCount_eq] using wellFormed.2.2
    omega
  have hoffsetU64 : shard.offset < 256 ^ 8 := by
    have htotalU64 : manifest.totalLeafCount < 256 ^ 8 :=
      lt_trans ready.totalLeafCount_u32 (by norm_num)
    exact hoffsetTotal.trans htotalU64
  have hend : shard.offset + shard.count ≤ manifest.totalLeafCount := by
    simpa only [ready.totalLeafCount_eq] using wellFormed.2.2
  have parsed := parseRequest_eq_some_of_fields
    (canonicalRequestBytes manifest shard)
    shard.offset shard.count manifest.totalLeafCount
    manifest.certificateSHA256 manifest.approximationSHA256
    (canonicalRequestBytes_size ready shard)
    (canonical_magic manifest shard)
    (canonical_version manifest shard)
    (canonical_encodedBytes manifest shard)
    (canonical_offset manifest shard hoffsetU64)
    (canonical_count manifest shard hcountU32)
    ⟨wellFormed.1, wellFormed.2.1⟩
    (canonical_total manifest shard ready.totalLeafCount_u32)
    ⟨ready.totalLeafCount_pos, hend⟩
    (canonical_certificateDigest manifest shard
      ready.certificateDigestSize)
    (canonical_approximationDigest manifest shard
      ready.certificateDigestSize ready.approximationDigestSize)
    ⟨ready.certificateDigestNonzero, ready.approximationDigestNonzero⟩
    (canonical_reserved manifest shard ready.certificateDigestSize
      ready.approximationDigestSize)
  simpa only [requestFor] using parsed

theorem requestFor_matches
    {manifest : Manifest} {certificate : Certificate}
    (ready : ManifestReady manifest certificate) (shard : ShardRequest)
    (wellFormed : shard.WellFormed certificate) :
    (requestFor manifest shard).Matches manifest certificate := by
  exact ⟨rfl, rfl, rfl, ready.totalLeafCount_eq, wellFormed⟩

/-! ## Canonical gap-free shard roster -/

def shardCount (totalLeafCount : Nat) : Nat :=
  (totalLeafCount + maximumShardLeaves - 1) / maximumShardLeaves

def shardAt (totalLeafCount ordinal : Nat) : ShardRequest where
  offset := ordinal * maximumShardLeaves
  count := min maximumShardLeaves
    (totalLeafCount - ordinal * maximumShardLeaves)

def canonicalShards (totalLeafCount : Nat) : List ShardRequest :=
  (List.range (shardCount totalLeafCount)).map (shardAt totalLeafCount)

private theorem shardCount_mul_ge
    {totalLeafCount : Nat} (_hpositive : 0 < totalLeafCount) :
    totalLeafCount ≤ shardCount totalLeafCount * maximumShardLeaves := by
  have hmod := Nat.mod_lt
    (totalLeafCount + maximumShardLeaves - 1)
    (show 0 < maximumShardLeaves by decide)
  have hdecomp := Nat.div_add_mod'
    (totalLeafCount + maximumShardLeaves - 1) maximumShardLeaves
  unfold shardCount at *
  norm_num [maximumShardLeaves] at hmod hdecomp ⊢
  omega

private theorem shardAt_offset_lt
    {totalLeafCount ordinal : Nat} (_hpositive : 0 < totalLeafCount)
    (hordinal : ordinal < shardCount totalLeafCount) :
    (shardAt totalLeafCount ordinal).offset < totalLeafCount := by
  have hmod := Nat.mod_lt
    (totalLeafCount + maximumShardLeaves - 1)
    (show 0 < maximumShardLeaves by decide)
  have hdecomp := Nat.div_add_mod'
    (totalLeafCount + maximumShardLeaves - 1) maximumShardLeaves
  unfold shardCount at hordinal hdecomp
  simp only [shardAt]
  norm_num [maximumShardLeaves] at hordinal hmod hdecomp ⊢
  omega

theorem shardAt_wellFormed
    {certificate : Certificate} {totalLeafCount ordinal : Nat}
    (htotal : totalLeafCount = certificate.leaves.length)
    (hpositive : 0 < totalLeafCount)
    (hordinal : ordinal < shardCount totalLeafCount) :
    (shardAt totalLeafCount ordinal).WellFormed certificate := by
  have hoffset := shardAt_offset_lt hpositive hordinal
  change
    0 < min maximumShardLeaves
        (totalLeafCount - ordinal * maximumShardLeaves) ∧
      min maximumShardLeaves
          (totalLeafCount - ordinal * maximumShardLeaves) ≤
        maximumShardLeaves ∧
      ordinal * maximumShardLeaves +
          min maximumShardLeaves
            (totalLeafCount - ordinal * maximumShardLeaves) ≤
        certificate.leaves.length
  rw [← htotal]
  constructor
  · exact lt_min_iff.mpr
      ⟨show 0 < maximumShardLeaves by decide, Nat.sub_pos_of_lt hoffset⟩
  constructor
  · exact min_le_left _ _
  · calc
      ordinal * maximumShardLeaves +
          min maximumShardLeaves
            (totalLeafCount - ordinal * maximumShardLeaves) ≤
        ordinal * maximumShardLeaves +
          (totalLeafCount - ordinal * maximumShardLeaves) :=
            Nat.add_le_add_left (min_le_right _ _) _
      _ = totalLeafCount := Nat.add_sub_of_le hoffset.le

theorem canonicalShards_wellFormed
    {certificate : Certificate} {totalLeafCount : Nat}
    (htotal : totalLeafCount = certificate.leaves.length)
    (hpositive : 0 < totalLeafCount) :
    ∀ shard, shard ∈ canonicalShards totalLeafCount →
      shard.WellFormed certificate := by
  intro shard hmem
  simp only [canonicalShards, List.mem_map] at hmem
  obtain ⟨ordinal, hordinal, rfl⟩ := hmem
  exact shardAt_wellFormed htotal hpositive
    (List.mem_range.mp hordinal)

theorem canonicalShards_cover
    {totalLeafCount index : Nat} (hindex : index < totalLeafCount) :
    ∃ shard, shard ∈ canonicalShards totalLeafCount ∧
      shard.Includes index := by
  have hpositive : 0 < totalLeafCount := Nat.zero_lt_of_lt hindex
  let ordinal := index / maximumShardLeaves
  have hge := shardCount_mul_ge hpositive
  have hordinal : ordinal < shardCount totalLeafCount := by
    apply (Nat.div_lt_iff_lt_mul
      (show 0 < maximumShardLeaves by decide)).2
    exact hindex.trans_le hge
  refine ⟨shardAt totalLeafCount ordinal, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨ordinal,
      List.mem_range.mpr hordinal, rfl⟩
  · have hmod := Nat.mod_lt index
      (show 0 < maximumShardLeaves by decide)
    have hdecomp := Nat.div_add_mod' index maximumShardLeaves
    dsimp only [ordinal]
    change
      index / maximumShardLeaves * maximumShardLeaves ≤ index ∧
        index < index / maximumShardLeaves * maximumShardLeaves +
          min maximumShardLeaves
            (totalLeafCount -
              index / maximumShardLeaves * maximumShardLeaves)
    constructor
    · exact Nat.div_mul_le_self index maximumShardLeaves
    · have hremaining :
          index % maximumShardLeaves <
            totalLeafCount -
              index / maximumShardLeaves * maximumShardLeaves := by
        omega
      have hlocal :
          index % maximumShardLeaves <
            min maximumShardLeaves
              (totalLeafCount -
                index / maximumShardLeaves * maximumShardLeaves) :=
        lt_min_iff.mpr ⟨hmod, hremaining⟩
      omega

theorem parseRequest_canonicalShards
    {manifest : Manifest} {certificate : Certificate}
    (ready : ManifestReady manifest certificate) :
    ∀ shard, shard ∈ canonicalShards manifest.totalLeafCount →
      parseRequest (canonicalRequestBytes manifest shard) =
        some (requestFor manifest shard) := by
  intro shard hmem
  apply parseRequest_canonicalRequestBytes ready shard
  apply canonicalShards_wellFormed ready.totalLeafCount_eq
    ready.totalLeafCount_pos shard hmem

#print axioms parseRequest_canonicalRequestBytes
#print axioms canonicalShards_cover
#print axioms parseRequest_canonicalShards

end SparkInterval.TernaryGoldbach.A7BoundaryIntervalEvaluatorRequest
