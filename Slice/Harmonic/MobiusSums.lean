import Slice.Fourier
import Mathlib.Data.Nat.Choose.Sum
open Finset

/-!
# Slice Möbius sum identities

Diagonal Möbius/binomial identities on the slice: for `0 < r < n` and an `r`-subset `S`,
`∑_{B ⊆ S} (-1)^(r-|B|) / C(n-|B|, r-|B|) = (n-r)/n` (`moebius_sum_eq`), together with its
normalized form and the binomial sums behind it. The harmonic extension itself is constructed
through `restrictSlice`, `harmonicExtension` and uniqueness, not through these sums.
-/

namespace Slice

open scoped BigOperators
open Slice.Fourier

noncomputable section

variable {n r : ℕ}

/-- Rewrite a powerset sum grouped by subset cardinality. -/
lemma sum_powerset_eq_sum_card {α : Type*} [DecidableEq α] (S : Finset α) (f : Finset α → ℝ) :
    ∑ B ∈ S.powerset, f B =
    ∑ k ∈ Finset.range (S.card + 1), ∑ B ∈ S.powersetCard k, f B := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext B
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_powerset]
    constructor
    · intro hB
      exact ⟨B.card, Nat.lt_succ_of_le (Finset.card_le_card hB), hB, rfl⟩
    · intro ⟨k, _, hB, _⟩
      exact hB
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
    intro B hBi hBj
    omega

/-- Rewrite a weighted Möbius sum over a powerset by subset cardinality. -/
lemma moebius_sum_by_card {n r m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) :
    ∑ B ∈ S.powerset,
      (-1 : ℝ) ^ (r - B.card) / (Nat.choose (n - B.card) (r - B.card) : ℝ) =
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (-1 : ℝ) ^ (r - k) / (Nat.choose (n - k) (r - k) : ℝ) := by
  rw [sum_powerset_eq_sum_card]
  apply Finset.sum_congr
  · rw [hS]
  · intro k hk
    have h_card : ∀ B ∈ S.powersetCard k, B.card = k := fun B hB => (Finset.mem_powersetCard.mp hB).2
    rw [Finset.sum_congr rfl (fun B hB => by rw [h_card B hB])]
    rw [Finset.sum_const, Finset.card_powersetCard k S, hS]
    simp only [nsmul_eq_mul]
    ring

/-- Factor out the sign `(-1)^r` from `(-1)^(r-k)`. -/
lemma neg_one_pow_sub_eq {r k : ℕ} (h : k ≤ r) :
    (-1 : ℝ) ^ (r - k) = (-1) ^ r * (-1) ^ k := by
  calc (-1 : ℝ) ^ (r - k)
      = (-1) ^ (r - k) * 1 := by ring
    _ = (-1) ^ (r - k) * ((-1) ^ k * (-1) ^ k) := by simp [← pow_add, ← two_mul]
    _ = (-1) ^ ((r - k) + k) * (-1) ^ k := by rw [← pow_add]; ring
    _ = (-1) ^ r * (-1) ^ k := by rw [Nat.sub_add_cancel h]

/-- The alternating binomial sum `∑_{k=0}^r (-1)^(r-k) * C(n,k) = C(n-1,r)` for `r < n`. -/
lemma alternating_sum_choose_eq {n r : ℕ} (hrn : r < n) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - k) * (Nat.choose n k : ℝ) =
    (Nat.choose (n - 1) r : ℝ) := by
  have h_factor : ∀ k ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ (r - k) * (Nat.choose n k : ℝ) =
      (-1 : ℝ) ^ r * ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_one_pow_sub_eq hkr]
    ring
  rw [Finset.sum_congr rfl h_factor, ← Finset.mul_sum]
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hrn)).symm
  have h_int : (∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ))) =
      (-1 : ℤ) ^ r * (Nat.choose (n - 1) r : ℤ) := by
    conv_lhs => arg 2; ext k; rw [hn]
    exact Int.alternating_sum_range_choose_eq_choose
  have h_cast : (∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) =
      (-1 : ℝ) ^ r * (Nat.choose (n - 1) r : ℝ) := by
    have := congrArg (fun x : ℤ => (x : ℝ)) h_int
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at this
    exact this
  rw [h_cast]
  have h_neg_sq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨r, rfl⟩
  rw [← mul_assoc, h_neg_sq, one_mul]

/-- The diagonal weighted binomial identity: for `r < n`,
`∑_{k=0}^r C(r,k) (-1)^(r-k) / C(n-k, r-k) = (n-r)/n`. -/
lemma weighted_binomial_sum_eq {n r : ℕ} (_hr : 0 < r) (hrn : r < n) :
    ∑ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) * (-1 : ℝ) ^ (r - k) / (Nat.choose (n - k) (r - k) : ℝ) =
    (n - r : ℝ) / n := by
  have hrn_le : r ≤ n := le_of_lt hrn
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hrn
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have h_ratio : ∀ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) / (Nat.choose (n - k) (r - k) : ℝ) =
      (r.factorial * (n - r).factorial : ℝ) / n.factorial * (Nat.choose n k : ℝ) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := le_trans hkr hrn_le
    have hrk_le_nk : r - k ≤ n - k := Nat.sub_le_sub_right hrn_le k
    rw [Nat.cast_choose ℝ hkr, Nat.cast_choose ℝ hrk_le_nk, Nat.cast_choose ℝ hkn]
    have h2 : n - k - (r - k) = n - r := by omega
    simp only [h2]
    field_simp
  have h_sum_eq : ∑ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) * (-1 : ℝ) ^ (r - k) / (Nat.choose (n - k) (r - k) : ℝ) =
      (r.factorial * (n - r).factorial : ℝ) / n.factorial *
        ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - k) * (Nat.choose n k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hr_eq := h_ratio k hk
    calc (Nat.choose r k : ℝ) * (-1) ^ (r - k) / (Nat.choose (n - k) (r - k) : ℝ)
        = ((Nat.choose r k : ℝ) / (Nat.choose (n - k) (r - k) : ℝ)) * (-1) ^ (r - k) := by ring
      _ = (r.factorial * (n - r).factorial : ℝ) / n.factorial * (Nat.choose n k : ℝ) * (-1) ^ (r - k) := by
          rw [hr_eq]
      _ = (r.factorial * (n - r).factorial : ℝ) / n.factorial * ((-1) ^ (r - k) * (Nat.choose n k : ℝ)) := by
          ring
  rw [h_sum_eq, alternating_sum_choose_eq hrn]
  have hn1r : r ≤ n - 1 := by omega
  rw [Nat.cast_choose ℝ hn1r]
  have h4 : n - 1 - r = n - r - 1 := by omega
  simp only [h4]
  have hn_fact : n.factorial = n * (n - 1).factorial := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn_pos)
    have h2 := Nat.factorial_succ (n - 1)
    simp only [h1] at h2
    exact h2
  have hnr_fact : (n - r).factorial = (n - r) * (n - r - 1).factorial := by
    have h1 : n - r - 1 + 1 = n - r := Nat.sub_add_cancel (Nat.one_le_of_lt hnr_pos)
    have h2 := Nat.factorial_succ (n - r - 1)
    simp only [h1] at h2
    exact h2
  simp only [hn_fact, hnr_fact, Nat.cast_mul]
  have h_sub : (↑(n - r) : ℝ) = ↑n - ↑r := Nat.cast_sub hrn_le
  field_simp
  linarith [h_sub]

/-- The normalized diagonal weighted binomial identity: for `0 < r < n`,
`∑_{k=0}^r C(r,k) (-1)^(r-k) n / ((n-r) C(n-k, r-k)) = 1`. -/
lemma weighted_binomial_sum_normalized_eq_one {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    ∑ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) * (-1 : ℝ) ^ (r - k) * (n : ℝ) /
        ((n - r : ℝ) * (Nat.choose (n - k) (r - k) : ℝ)) = 1 := by
  have hrn_le : r ≤ n := le_of_lt hrn
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have hnr : (n - r : ℕ) ≠ 0 := hnr_pos.ne'
  simp only [← Nat.cast_sub hrn_le]
  have h_term : ∀ k ∈ Finset.range (r + 1),
      (Nat.choose r k : ℝ) * (-1 : ℝ) ^ (r - k) * (n : ℝ) /
        (((n - r : ℕ) : ℝ) * (Nat.choose (n - k) (r - k) : ℝ)) =
      (n : ℝ) / ((n - r : ℕ) : ℝ) *
        ((Nat.choose r k : ℝ) * (-1 : ℝ) ^ (r - k) / (Nat.choose (n - k) (r - k) : ℝ)) := by
    intro k _
    have hc : (Nat.choose (n - k) (r - k) : ℝ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact (Nat.choose_pos (Nat.sub_le_sub_right hrn_le k)).ne'
    have hnr' : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnr
    field_simp
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, weighted_binomial_sum_eq hr hrn]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hrn))
  have hnr_real' : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnr
  have hnr_sub : ((n : ℝ) - ↑r) ≠ 0 := by
    simpa [Nat.cast_sub hrn_le] using hnr_real'
  simp only [Nat.cast_sub hrn_le]
  field_simp [hn, hnr_sub]

/-- For `0 < r < n` and an `r`-subset `S`,
`∑_{B ⊆ S} (-1)^(r-|B|) / C(n-|B|, r-|B|) = (n-r)/n`. -/
lemma moebius_sum_eq {n r : ℕ} (hr : 0 < r) (hrn : r < n) (S : Slice n r) :
    ∑ B ∈ S.1.powerset,
      (-1 : ℝ) ^ (r - B.card) / (Nat.choose (n - B.card) (r - B.card) : ℝ) =
    (n - r : ℝ) / n := by
  rw [moebius_sum_by_card S.1 S.2]
  exact weighted_binomial_sum_eq hr hrn

/-- For `0 < r < n` and an `r`-subset `S`, the normalized diagonal Möbius sum
`∑_{B ⊆ S} (-1)^(r-|B|) n / ((n-r) C(n-|B|, r-|B|))` equals `1`. -/
lemma moebius_sum_normalized_eq_one {n r : ℕ} (hr : 0 < r) (hrn : r < n) (S : Slice n r) :
    ∑ B ∈ S.1.powerset,
      (-1 : ℝ) ^ (r - B.card) * (n : ℝ) /
        ((n - r : ℝ) * (Nat.choose (n - B.card) (r - B.card) : ℝ)) = 1 := by
  have hrn_le : r ≤ n := le_of_lt hrn
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  have hnr : (n - r : ℕ) ≠ 0 := hnr_pos.ne'
  simp only [← Nat.cast_sub hrn_le]
  have h_term : ∀ B ∈ S.1.powerset,
      (-1 : ℝ) ^ (r - B.card) * (n : ℝ) /
        (((n - r : ℕ) : ℝ) * (Nat.choose (n - B.card) (r - B.card) : ℝ)) =
      (n : ℝ) / ((n - r : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (r - B.card) / (Nat.choose (n - B.card) (r - B.card) : ℝ)) := by
    intro B hB
    have hc : (Nat.choose (n - B.card) (r - B.card) : ℝ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      have h : r - B.card ≤ n - B.card := Nat.sub_le_sub_right hrn_le B.card
      exact (Nat.choose_pos h).ne'
    have hnr' : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnr
    field_simp
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, moebius_sum_eq hr hrn S]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hrn))
  have hnr_real' : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnr
  have hnr_sub : ((n : ℝ) - ↑r) ≠ 0 := by
    simpa [Nat.cast_sub hrn_le] using hnr_real'
  simp only [Nat.cast_sub hrn_le]
  field_simp [hn, hnr_sub]

end
