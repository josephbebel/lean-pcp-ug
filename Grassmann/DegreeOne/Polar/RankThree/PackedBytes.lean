import Grassmann.DegreeOne.Polar.RankThreeSearch

/-!
# Packing a vector of byte values

The packing is additive as a weighted sum, and bitwise conjunction acts
digit by digit when the inputs are bytes.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

def packBytes : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + 256 * packBytes (fun i => f i.succ)

def byteAt (x i : ℕ) : ℕ := (x / 256 ^ i) % 256

lemma packBytes_add {n : ℕ} (f g : Fin n → ℕ) :
    packBytes (fun i => f i + g i) = packBytes f + packBytes g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packBytes, ih]
    omega

lemma packBytes_modulus {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 256) :
    packBytes f < 256 ^ n := by
  induction n with
  | zero => simp [packBytes]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 := hf 0
    rw [packBytes, pow_succ]
    omega

lemma byteAt_packBytes {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 256) (i : Fin n) :
    byteAt (packBytes f) i.1 = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp [byteAt, packBytes, Nat.add_mod, Nat.mod_eq_of_lt (hf 0)]
    | succ i =>
      have hdiv : packBytes f / 256 = packBytes (fun j => f j.succ) := by
        rw [packBytes, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hf 0), zero_add]
      change (packBytes f / 256 ^ (i.1 + 1)) % 256 = f i.succ
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (fun j => f j.succ) (fun j => hf j.succ) i

lemma byteAt_testBit (x i j : ℕ) (hj : j < 8) :
    (byteAt x i).testBit j = x.testBit (8 * i + j) := by
  unfold byteAt
  rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

lemma byteAt_and (x y i : ℕ) : byteAt (x &&& y) i = byteAt x i &&& byteAt y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · simp only [byteAt_testBit _ _ _ hj, Nat.testBit_and]
  · have hz (v : ℕ) : (byteAt v i).testBit j = false := by
      unfold byteAt
      rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
      simp [hj]
    simp [Nat.testBit_and, hz]

lemma packBytes_and {n : ℕ} (f g : Fin n → ℕ) (hf : ∀ i, f i < 256) (hg : ∀ i, g i < 256) :
    packBytes f &&& packBytes g = packBytes (fun i => f i &&& g i) := by
  have hfg (i : Fin n) : f i &&& g i < 256 := lt_of_le_of_lt Nat.and_le_left (hf i)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j / 8 < n
  · let i : Fin n := ⟨j / 8, h⟩
    have hlow : j % 8 < 8 := Nat.mod_lt _ (by decide)
    have hb : byteAt (packBytes f &&& packBytes g) i.1 =
        byteAt (packBytes (fun i => f i &&& g i)) i.1 := by
      rw [byteAt_and, byteAt_packBytes f hf, byteAt_packBytes g hg, byteAt_packBytes _ hfg]
    have hbit := congrArg (fun x : ℕ => x.testBit (j % 8)) hb
    simpa only [byteAt_testBit _ _ _ hlow,
      show 8 * (i : ℕ) + j % 8 = j by dsimp [i]; omega] using hbit
  · have hj : 8 * n ≤ j := by omega
    have hpow : 256 ^ n ≤ 2 ^ j := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hj
    have hz (a : Fin n → ℕ) (ha : ∀ i, a i < 256) :
        (packBytes a).testBit j = false :=
      Nat.testBit_lt_two_pow ((packBytes_modulus a ha).trans_le hpow)
    simp only [Nat.testBit_and, hz f hf, hz g hg, hz _ hfg, Bool.false_and]

end Grassmann.DegreeOne.Polar.RankThree
