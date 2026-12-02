import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Fixed-width proof addresses for DHK's query words. -/

namespace PCP.DHK.Encoding

/-- A little-endian query word with a final true sentinel, reduced modulo the address space. -/
def queryWordAddress (width : ℕ) (word : List Bool) : Fin (2 ^ width) :=
  ⟨Cslib.BitString.lsbValue (word ++ [true]) % 2 ^ width,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- The modulo operation preserves a sentinel word that fits in the address space. -/
theorem queryWordAddress_val_of_fits {width : ℕ} {word : List Bool}
    (hword : word.length + 1 ≤ width) :
    (queryWordAddress width word).val = Cslib.BitString.lsbValue (word ++ [true]) := by
  apply Nat.mod_eq_of_lt
  exact (Cslib.BitString.lsbValue_lt (word ++ [true])).trans_le
    (Nat.pow_le_pow_right (by decide) (by simpa using hword))

/-- The address of a query word written as `width + 1` bits, most significant first. -/
def queryWordAddressBits (width : ℕ) (word : List Bool) : List Bool :=
  (Cslib.BitString.lowBits (width + 1) (queryWordAddress width word).val).reverse

@[simp] theorem queryWordAddressBits_length (width : ℕ) (word : List Bool) :
    (queryWordAddressBits width word).length = width + 1 := by
  simp [queryWordAddressBits]

/-- Emit the sentinel address with one leading zero, even when the input word is truncated. -/
theorem queryWordAddressBits_eq_lowBits (width : ℕ) (word : List Bool) :
    queryWordAddressBits width word =
      false :: (Cslib.BitString.lowBits width (Cslib.BitString.lsbValue (word ++ [true]))).reverse := by
  let value := Cslib.BitString.lsbValue (word ++ [true])
  have hbit : (value % 2 ^ width).testBit width = false :=
    Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  change (Cslib.BitString.lowBits (width + 1) (value % 2 ^ width)).reverse = _
  simp only [Cslib.BitString.lowBits, List.range_succ, List.map_append, List.map_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append, hbit]
  change false :: (Cslib.BitString.lowBits width (value % 2 ^ width)).reverse =
    false :: (Cslib.BitString.lowBits width value).reverse
  rw [Cslib.BitString.lowBits_mod_two_pow]

open Turing.MultiTapeTM in
/-- Address serialization is uniform in the width, with the width charged in unary. -/
theorem queryWordAddressBits_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary)
    (hb : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => queryWordAddressBits (width a) (word a)) enc encBits := by
  have hsentinel := ComputableInPolyTime.bitsAppend hb (ComputableInPolyTime.const [true])
  have hval : ComputableInPolyTime (fun a => Cslib.BitString.lsbValue (word a ++ [true])) enc encNat := by
    apply (ComputableInPolyTime.bitsToNat.comp hsentinel).of_enc_eq
    intro a
    rw [Function.comp_apply, ofBits_eq_lsbValue]
  have hrev := ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.bitsLow hw hval)
  simpa only [queryWordAddressBits_eq_lowBits, List.singleton_append, Function.comp_apply] using
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hrev

/-- Serialize a list of query words at one shared width, in list order. -/
def queryWordsAddressVector (width : ℕ) (words : List (List Bool)) : List Bool :=
  words.flatMap (queryWordAddressBits width)

open Turing.MultiTapeTM in
/-- Compile the address vector with the shared width charged in unary. -/
theorem queryWordsAddressVector_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {width : α → ℕ} {words : α → List (List Bool)}
    (hw : ComputableInPolyTime width enc encUnary)
    (hwords : ComputableInPolyTime words enc (encList encBits)) :
    ComputableInPolyTime (fun a => queryWordsAddressVector (width a) (words a)) enc encBits := by
  unfold queryWordsAddressVector
  apply ComputableInPolyTime.flatMapToBitsWithInput hwords
  apply queryWordAddressBits_computableInPolyTime
  · exact hw.comp (ComputableInPolyTime.fst enc encBits)
  · exact ComputableInPolyTime.snd enc encBits

end PCP.DHK.Encoding
