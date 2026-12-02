import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.ZMod.Basic

/-! Fixed-width binary words for field residues in the DHK verifier. -/

namespace PCP.DHK.Encoding

/-- Encode a `ZMod p` value by the fixed-width binary representation of its canonical residue. -/
def encodeZMod (fieldBits p : ℕ) (a : ZMod p) : List Bool :=
  (Cslib.BitString.lowBits fieldBits a.val).reverse

/-- Interpret a fixed-width binary word as an element of `ZMod p`. -/
def decodeZMod (p : ℕ) (bits : List Bool) : ZMod p :=
  Cslib.BitString.binaryValue bits

theorem binaryValue_encodeZMod {p fieldBits : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) (a : ZMod p) :
    Cslib.BitString.binaryValue (encodeZMod fieldBits p a) = a.val := by
  simpa only [encodeZMod, Cslib.BitString.binaryValue, List.foldl_reverse, ← Nat.bit_val,
    Cslib.BitString.lowBits] using
    Nat.foldr_bit_testBit (Nat.size_le.mpr ((ZMod.val_lt a).trans_le hp))

/-- Fixed-width field encoding is exact when the width contains every canonical residue. -/
theorem decodeZMod_encode {p fieldBits : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) (a : ZMod p) :
    decodeZMod p (encodeZMod fieldBits p a) = a := by
  rw [decodeZMod, binaryValue_encodeZMod hp]
  exact ZMod.natCast_zmod_val a

@[simp] theorem encodeZMod_length (fieldBits p : ℕ) (a : ZMod p) :
    (encodeZMod fieldBits p a).length = fieldBits := by
  simp [encodeZMod]

/--
The fixed-width field word of `a` as a bit vector `Fin fieldBits → Bool`, the form read by the
operational verifier interface.  The list codec `encodeZMod` remains the canonical serialized
representation.
-/
def encodeZModBits (fieldBits p : ℕ) (a : ZMod p) : Fin fieldBits → Bool :=
  fun i => (encodeZMod fieldBits p a)[i.val]'(by simp)

@[simp] theorem encodeZModBits_list (fieldBits p : ℕ) (a : ZMod p) :
    List.ofFn (encodeZModBits fieldBits p a) = encodeZMod fieldBits p a := by
  unfold encodeZModBits
  simpa [encodeZMod_length] using
    (@List.ofFn_getElem Bool (encodeZMod fieldBits p a))

theorem encodeZModBits_injective {p fieldBits : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) :
    Function.Injective (encodeZModBits fieldBits p) := by
  intro a b h
  have hlist : List.ofFn (encodeZModBits fieldBits p a) =
      List.ofFn (encodeZModBits fieldBits p b) := congrArg List.ofFn h
  rw [encodeZModBits_list, encodeZModBits_list] at hlist
  have ha := decodeZMod_encode hp a
  have hb := decodeZMod_encode hp b
  rw [← ha, ← hb, hlist]

end PCP.DHK.Encoding
