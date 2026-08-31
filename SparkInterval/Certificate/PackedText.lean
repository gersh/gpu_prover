/- Copyright (c) 2026 Gershon Bialer. All rights reserved.
SPDX-License-Identifier: MIT -/

import SparkInterval.Certificate.SHA256Packed

/-!
# Scalable correspondence between packed bytes and structured text

Large generated artifacts should not be certified by reducing one enormous
`String` equality in the kernel.  This module checks the same equality one
producer-supplied text chunk at a time.  The chunks are not trusted:
`packedTextCheck` compares every UTF-8 byte with a consecutive window of one
`PackedBytes` value and requires the windows to cover it exactly.

`packedTextCheck_sound` then recombines those bounded checks into the ordinary
`ByteSource.Realizes` proposition expected by the proved SHA-256 interface.
There is no axiom, `sorry`, or native evaluation in this module.
-/

set_option autoImplicit false

namespace SparkInterval.Certificate.SHA256

namespace ByteSource

theorem ext_of_fields {left right : ByteSource}
    (hcount : left.byteCount = right.byteCount)
    (hget : left.getNat = right.getNat) : left = right := by
  cases left
  cases right
  simp_all

/-- An exact-length virtual window into a source.  Reads beyond the window are
zero even if the underlying source has more bytes. -/
def window (source : ByteSource) (start count : Nat) : ByteSource where
  byteCount := count
  getNat index :=
    if index < count then source.getNat (start + index) else 0

/-- A finite equality check for normalized byte sources.  The intended uses
below compare a `window` with a `ByteArray` source; their out-of-range behavior
is already fixed by their realization theorems. -/
def eqCheck (left right : ByteSource) : Bool :=
  left.byteCount == right.byteCount &&
    (List.range left.byteCount).all fun index =>
      left.getNat index == right.getNat index

/-- Consecutive windows whose lengths are listed left to right. -/
def consecutiveWindows (source : ByteSource) (start : Nat) :
    List Nat → List ByteSource
  | [] => []
  | count :: counts =>
      window source start count ::
        consecutiveWindows source (start + count) counts

/-- Concatenate virtual sources without materializing their bytes. -/
def concat : List ByteSource → ByteSource
  | [] => { byteCount := 0, getNat := fun _ => 0 }
  | source :: sources => append source (concat sources)

theorem concat_realizes {sources : List ByteSource} {chunks : List (List Nat)}
    (h : List.Forall₂ Realizes sources chunks) :
    (concat sources).Realizes chunks.flatten := by
  induction h with
  | nil =>
      constructor
      · rfl
      · intro index
        simp [concat, byteAt]
  | cons hhead _ ih =>
      simpa [concat] using append_realizes hhead ih

private theorem append_window (source : ByteSource) (start left right : Nat) :
    append (window source start left) (window source (start + left) right) =
      window source start (left + right) := by
  apply ext_of_fields
  · simp only [append, window]
  · funext index
    simp only [append, window]
    by_cases hleft : index < left
    · have htotal : index < left + right := by omega
      simp [hleft, htotal]
    · by_cases htotal : index < left + right
      · have hright : index - left < right := by omega
        simp [hleft, htotal, hright]
        congr 1
        omega
      · have hright : ¬ index - left < right := by omega
        simp [hleft, htotal, hright]

theorem concat_consecutiveWindows (source : ByteSource) (start : Nat)
    (counts : List Nat) :
    concat (consecutiveWindows source start counts) =
      window source start counts.sum := by
  induction counts generalizing start with
  | nil =>
      apply ext_of_fields
      · simp [concat, consecutiveWindows, window]
      · funext index
        simp [concat, consecutiveWindows, window]
  | cons count counts ih =>
      simp only [consecutiveWindows, concat, List.sum_cons]
      rw [ih, append_window]

theorem window_zero_full (source : ByteSource)
    (hzero : ∀ index, source.byteCount ≤ index → source.getNat index = 0) :
    window source 0 source.byteCount = source := by
  apply ext_of_fields
  · rfl
  · funext index
    by_cases hindex : index < source.byteCount
    · simp [window, hindex]
    · simp [window, hindex, hzero index (by omega)]

end ByteSource

/-- UTF-8 bytes of one text chunk. -/
def textBytes (text : String) : List Nat :=
  natBytes text.toUTF8

/-- Byte length, kept separate so artifact generators need not materialize the
linked-list `textBytes` merely to compute window boundaries. -/
def textByteCount (text : String) : Nat :=
  text.toUTF8.size

theorem textBytes_length (text : String) :
    (textBytes text).length = textByteCount text := by
  simp [textBytes, textByteCount, natBytes_length]

/-- Check that `texts` are exactly the consecutive UTF-8 chunks of `bytes`.
The final offset equality rejects gaps, overlaps, prefixes, and suffixes. -/
def packedTextCheckFrom (bytes : PackedBytes) : Nat → List String → Bool
  | offset, [] => offset == bytes.byteCount
  | offset, text :: texts =>
      let count := textByteCount text
      ByteSource.eqCheck
          (ByteSource.window bytes.source offset count)
          (ByteSource.ofByteArray text.toUTF8) &&
        packedTextCheckFrom bytes (offset + count) texts

def packedTextCheck (bytes : PackedBytes) (texts : List String) : Bool :=
  packedTextCheckFrom bytes 0 texts

private theorem realizes_window_of_eqCheck
    {source : ByteSource} {start : Nat} {text : String}
    (hcheck : ByteSource.eqCheck
      (ByteSource.window source start (textByteCount text))
      (ByteSource.ofByteArray text.toUTF8) = true) :
    (ByteSource.window source start (textByteCount text)).Realizes
      (textBytes text) := by
  have hright := ByteSource.ofByteArray_realizes text.toUTF8
  simp only [ByteSource.eqCheck, Bool.and_eq_true] at hcheck
  constructor
  · rw [textBytes_length]
    simpa [ByteSource.window] using hcheck.1
  · intro index
    by_cases hindex : index < textByteCount text
    · have hall := hcheck.2
      rw [List.all_eq_true] at hall
      have hmem : index ∈ List.range
          (ByteSource.window source start (textByteCount text)).byteCount := by
        simpa [ByteSource.window] using hindex
      have heq := of_decide_eq_true (hall index hmem)
      exact heq.trans (hright.2 index)
    · rw [ByteSource.window]
      simp only [hindex, if_false]
      rw [byteAt]
      have hlength : (textBytes text).length = textByteCount text :=
        textBytes_length text
      rw [List.getD_eq_default]
      simpa [hlength] using hindex

private theorem packedTextCheckFrom_sound (bytes : PackedBytes) :
    ∀ {offset : Nat} {texts : List String},
      packedTextCheckFrom bytes offset texts = true →
      offset + (texts.map textByteCount).sum = bytes.byteCount ∧
      List.Forall₂ ByteSource.Realizes
        (ByteSource.consecutiveWindows bytes.source offset
          (texts.map textByteCount))
        (texts.map textBytes) := by
  intro offset texts
  induction texts generalizing offset with
  | nil =>
      intro hcheck
      simp only [packedTextCheckFrom, beq_iff_eq] at hcheck
      constructor
      · simpa using hcheck
      · exact .nil
  | cons text texts ih =>
      intro hcheck
      simp only [packedTextCheckFrom, Bool.and_eq_true] at hcheck
      have htail := ih hcheck.2
      constructor
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.map_cons, ByteSource.consecutiveWindows]
        exact .cons (realizes_window_of_eqCheck hcheck.1) htail.2

def joinText : List String → String
  | [] => ""
  | text :: texts => text ++ joinText texts

private theorem textBytes_joinText : ∀ texts : List String,
    textBytes (joinText texts) = (texts.map textBytes).flatten := by
  intro texts
  induction texts with
  | nil =>
      simp [joinText, textBytes, natBytes, byteArrayToList_eq_dataToList]
  | cons text texts ih =>
      change natBytes (joinText texts).toByteArray =
        (texts.map textBytes).flatten at ih
      simp only [joinText, textBytes, String.toUTF8,
        String.toByteArray_append, natBytes_append, List.map_cons,
        List.flatten_cons, ih]

private theorem packedSource_zero (bytes : PackedBytes) :
    ∀ index, bytes.source.byteCount ≤ index →
      bytes.source.getNat index = 0 := by
  intro index hindex
  change bytes.byteCount ≤ index at hindex
  simp [PackedBytes.source, packedByteSource, hindex]

/-- The reusable payoff: bounded per-chunk byte checks imply exact whole-text
realization by the single packed source used for SHA-256. -/
theorem packedTextCheck_sound {bytes : PackedBytes} {texts : List String}
    (hcheck : packedTextCheck bytes texts = true) :
    bytes.source.Realizes (textBytes (joinText texts)) := by
  have h := packedTextCheckFrom_sound bytes hcheck
  have hconcat := ByteSource.concat_realizes h.2
  rw [ByteSource.concat_consecutiveWindows] at hconcat
  have hsum : (texts.map textByteCount).sum = bytes.byteCount := by omega
  rw [hsum] at hconcat
  have hsourceCount : bytes.source.byteCount = bytes.byteCount := rfl
  rw [← hsourceCount,
    ByteSource.window_zero_full bytes.source (packedSource_zero bytes)] at hconcat
  rwa [textBytes_joinText]

/-- A compact artifact witness.  Producers supply bytes and structured text;
the kernel supplies the meaning of a successful check. -/
structure PackedTextCertificate where
  bytes : PackedBytes
  texts : List String
  check : packedTextCheck bytes texts = true

namespace PackedTextCertificate

theorem realizes (certificate : PackedTextCertificate) :
    certificate.bytes.source.Realizes
      (textBytes (joinText certificate.texts)) :=
  packedTextCheck_sound certificate.check

end PackedTextCertificate

end SparkInterval.Certificate.SHA256
