import Codes.Spielman.VariableLength

/-!
# Division-free arithmetic for the `eccStar` adapter gates

The adapter layer `eccStarAdapterLayer` interleaves tag bits with the systematic Spielman encoder
output and pads the codeword by repetition. `PCP.BGHSV05.eccStarAdapterGate_eq` writes its gate at
position `i` as arithmetic on natural numbers, but three of the quantities it uses are not directly
available to a Turing machine that only moves heads and counts:

* the *repeated region* `repeatCount t L * L`, a rounded-up multiple of the block length `L`;
* the running remainder `i % L`, a division;
* the tag bit, a parity over `dyadicDimension m` bit positions of a value reduced mod
  `dyadicScale m`.

This file rewrites the first and the third. The second is handled by the stream
`PCP.BGHSV05.adapterStream`, which keeps `i % L` as a counter and a parity bit
(`adapterStream_eq`).

## Main results

* `lt_repeatCount_mul_iff`: `i` lies in the repeated region exactly when the start of its block is
  below `t`. The block start is constant along a block, so this test needs no division.
* `bitAndParity` and `bitAndParity_eq_of_lt_two_pow`: the parity of `m &&& h` over the low `d`
  bits does not depend on `d`, as long as `m < 2 ^ d`. So `adapterTag m h`, taken at the binary
  width of `m`, equals the parity at every larger width, in particular at `dyadicDimension m`.
* `adapterTag_eq`: the tag bit of `eccStarAdapterGate_eq` equals `adapterTag m h`, with both the
  dimension and the reduction mod `dyadicScale m` removed.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

/-! ### 1. The repeated region is a block-start test -/

/-- **The repeated region, as a comparison at the block start.**  `i - i % L` is `(i / L) * L`,
the first position of `i`'s block, and `repeatCount t L * L` is the least multiple of `L` that
reaches `t`. -/
theorem lt_repeatCount_mul_iff {L : ℕ} (hL : 0 < L) (t i : ℕ) :
    i < repeatCount t L * L ↔ i - i % L < t := by
  have hdivmul : i - i % L = i / L * L := by
    have h1 := Nat.div_add_mod i L
    have h2 : L * (i / L) = i / L * L := Nat.mul_comm _ _
    omega
  have hstep₁ : i < repeatCount t L * L ↔ i / L < repeatCount t L :=
    (Nat.div_lt_iff_lt_mul hL).symm
  have hstep₂ : i / L < repeatCount t L ↔ i / L * L < t := by
    rw [repeatCount, Nat.lt_div_iff_mul_lt hL]
    omega
  rw [hdivmul, hstep₁, hstep₂]

/-! ### 2. The tag bit, at any width covering `m` -/

/-- The parity of the bitwise conjunction of `m` and `h`, over the low `d` bit positions. -/
def bitAndParity (d m h : ℕ) : Bool :=
  (List.range d).foldr (fun k b => (m.testBit k && h.testBit k) ^^ b) false

@[simp] theorem bitAndParity_zero (m h : ℕ) : bitAndParity 0 m h = false := rfl

/-- One more bit position is free once `m` has run out of bits. -/
theorem bitAndParity_succ_of_testBit_false {d m : ℕ} (hm : m.testBit d = false) (h : ℕ) :
    bitAndParity (d + 1) m h = bitAndParity d m h := by
  simp only [bitAndParity, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
    hm, Bool.false_and, Bool.false_xor]

/-- Extending the width past `m`'s own bits changes nothing. -/
theorem bitAndParity_eq_of_le {d m : ℕ} (hd : m < 2 ^ d) :
    ∀ {e : ℕ}, d ≤ e → ∀ h : ℕ, bitAndParity e m h = bitAndParity d m h := by
  intro e
  induction e with
  | zero =>
      intro hde h
      have hd0 : d = 0 := by omega
      subst hd0
      rfl
  | succ e ih =>
      intro hde h
      rcases Nat.lt_or_ge d (e + 1) with hlt | hge
      · have hd' : d ≤ e := by omega
        have hbit : m.testBit e = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hd'))
        rw [bitAndParity_succ_of_testBit_false hbit, ih hd' h]
      · have hde' : d = e + 1 := by omega
        subst hde'
        rfl

/-- **The width is irrelevant** as long as it covers `m`. -/
theorem bitAndParity_eq_of_lt_two_pow {d e m : ℕ} (hd : m < 2 ^ d) (he : m < 2 ^ e) (h : ℕ) :
    bitAndParity d m h = bitAndParity e m h := by
  rcases Nat.le_total d e with hde | hed
  · exact (bitAndParity_eq_of_le hd hde h).symm
  · exact bitAndParity_eq_of_le he hed h

/-- A `foldr` over `List.range d` only sees the function at indices below `d`. -/
theorem foldr_range_congr {α : Type*} {f g : ℕ → α → α} :
    ∀ (d : ℕ), (∀ k, k < d → ∀ a, f k a = g k a) → ∀ b : α,
      (List.range d).foldr f b = (List.range d).foldr g b
  | 0, _, _ => rfl
  | d + 1, hfg, b => by
      rw [List.range_succ, List.foldr_append, List.foldr_append, List.foldr_cons, List.foldr_nil,
        hfg d (by omega) b]
      exact foldr_range_congr d (fun k hk a => hfg k (by omega) a) (g d b)

/-- **The tag a machine computes**: the parity of `m &&& h` at `m`'s own binary width, which is
the width of the tape the machine keeps `m` on. -/
def adapterTag (m h : ℕ) : Bool := bitAndParity m.size m h

theorem lt_two_pow_size (m : ℕ) : m < 2 ^ m.size := Nat.lt_size_self m

/-- `m` fits in `dyadicDimension m` bits, because the dyadic scale frames `2 * m + 1`. -/
theorem lt_two_pow_dyadicDimension (m : ℕ) : m < 2 ^ dyadicDimension m := by
  have h := dyadicScale_lower m
  have hs : dyadicScale m = 2 ^ dyadicDimension m := rfl
  omega

/-- The mod-`2 ^ d` reduction is invisible to a width-`d` parity. -/
theorem bitAndParity_mod_two_pow (d m h : ℕ) :
    bitAndParity d m (h % 2 ^ d) = bitAndParity d m h := by
  simp only [bitAndParity]
  refine foldr_range_congr d (fun k hk b => ?_) false
  rw [Nat.testBit_mod_two_pow]
  simp [hk]

/-- The tag bit of `eccStarAdapterGate_eq`, the parity of `m &&& (h % dyadicScale m)` over
`dyadicDimension m` bit positions, equals `adapterTag m h`. -/
theorem adapterTag_eq (m h : ℕ) :
    (List.range (dyadicDimension m)).foldr
      (fun k b => (m.testBit k && (h % dyadicScale m).testBit k) ^^ b) false =
      adapterTag m h := by
  have hscale : dyadicScale m = 2 ^ dyadicDimension m := rfl
  have hfold : (List.range (dyadicDimension m)).foldr
      (fun k b => (m.testBit k && (h % dyadicScale m).testBit k) ^^ b) false =
      bitAndParity (dyadicDimension m) m (h % 2 ^ dyadicDimension m) := by
    rw [bitAndParity, hscale]
  rw [hfold, bitAndParity_mod_two_pow, adapterTag]
  exact bitAndParity_eq_of_lt_two_pow (lt_two_pow_dyadicDimension m) (lt_two_pow_size m) h

end
end PCP.BGHSV05
