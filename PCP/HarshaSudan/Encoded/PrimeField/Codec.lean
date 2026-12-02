import PCP.HarshaSudan.Encoded.PrimeField.FrontierCodec
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.FieldTheory.Finite.Basic

/-!
# Binary codes of residues

Elements of `ZMod q` are written as little-endian words of `⌈log₂ q⌉` bits: `primeEncodeValue`
encodes a residue and `primeDecodeValue` decodes a word, sending words of the wrong length or value
to `0`. On a prime `q` the two are mutually inverse on residues and on valid words
(`primeDecodeValue_encode`, `primeEncodeValue_decode`).
-/

namespace PCP.HarshaSudan

/-- The code of `x mod Q` as a little-endian word of `⌈log₂ Q⌉` bits, where `Q = max 2 q`. -/
def primeEncodeValue (q x : ℕ) : List Bool :=
  Cslib.BitString.lowBits (Nat.clog 2 (max 2 q)) (x%(max 2 q))

/-- The residue coded by `bits`, with `Q = max 2 q`: the little-endian value of `bits` when `bits`
has length `⌈log₂ Q⌉` and value below `Q`, and `0` otherwise. The value is capped at `Q` before
the test, so the encoded result stays bounded on every input. -/
def primeDecodeValue (q : ℕ) (bits : List Bool) : ℕ :=
  let Q := max 2 q
  let v := min (Cslib.BitString.lsbValue bits) Q
  if bits.length = Nat.clog 2 Q ∧ v < Q then v else 0

theorem frontierPrimeEncodeValue_eq (q x : ℕ) :
    frontierPrimeEncodeValue q x = primeEncodeValue q x := by
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeEncodeValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q value : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hv : ComputableInPolyTime value enc encNat) :
    ComputableInPolyTime (fun x => primeEncodeValue (q x) (value x)) enc encBits := by
  exact (frontierPrimeEncodeValue_computableInPolyTime hq hv).of_enc_eq fun _ => by
    rfl


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeDecodeValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => primeDecodeValue (q x) (bits x)) enc encNat := by
  exact (frontierPrimeDecodeValue_computableInPolyTime hq hb).of_enc_eq fun _ => by
    simp only [primeDecodeValue, frontierPrimeDecodeValue, Cslib.BitString.lsbValue_eq_foldr_bit]

theorem primeDecodeValue_lt (q : ℕ) (bits : List Bool) :
    primeDecodeValue q bits < max 2 q := by
  dsimp only [primeDecodeValue]
  split
  · exact (by assumption : bits.length = Nat.clog 2 (max 2 q) ∧
      min (Cslib.BitString.lsbValue bits) (max 2 q) < max 2 q).2
  · omega

theorem primeEncodeValue_length (q x : ℕ) :
    (primeEncodeValue q x).length = Nat.clog 2 (max 2 q) := by
  simp [primeEncodeValue]

theorem primeDecodeValue_encode {q : ℕ} [Fact q.Prime] (x : ZMod q) :
    primeDecodeValue q (primeEncodeValue q x.val) = x.val := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hx := ZMod.val_lt x
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) q
  have hbits : Cslib.BitString.lsbValue (primeEncodeValue q x.val) = x.val := by
    simp only [primeEncodeValue, max_eq_right hq, Nat.mod_eq_of_lt hx]
    exact Cslib.BitString.lsbValue_lowBits (hx.trans_le hpow)
  simp only [primeDecodeValue, primeEncodeValue_length, max_eq_right hq, hbits,
    min_eq_left hx.le, hx, and_self, ↓reduceIte]

theorem primeEncodeValue_decode {q : ℕ} [Fact q.Prime] (bits : List Bool)
    (hw : bits.length = Nat.clog 2 q) (hv : Cslib.BitString.lsbValue bits < q) :
    primeEncodeValue q (primeDecodeValue q bits) = bits := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  simp only [primeDecodeValue, max_eq_right hq, min_eq_left hv.le, hw,
    hv, and_self, ↓reduceIte, primeEncodeValue, Nat.mod_eq_of_lt hv]
  rw [← hw, Cslib.BitString.lowBits_lsbValue]


end PCP.HarshaSudan
