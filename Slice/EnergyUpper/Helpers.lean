import Slice.EnergyUpper.Kr2.OffDiagonalMoments

/-!
# Truncated subtraction, casts, and position functions

Small natural-number facts used in the energy upper bound (truncated subtraction against
thresholds, casts of `m - k` to `ℝ`) and two lemmas on a position function
`pos x = #{y ∈ S | y < x} + 1` of a finite set `S ⊆ Fin n`: it is injective on `S` and
order-preserving.
-/

open Finset
namespace Slice
section


variable {n : ℕ}

/-! ## Truncated subtraction against a threshold -/

section NatArithmetic

/-- For `x ≥ 2`, `x - 2 < T ↔ x ≤ T + 1`. -/
lemma _root_.Slice.UniqueTester.sub_two_lt_iff_le_succ (x T : ℕ) (hx : 2 ≤ x) : x - 2 < T ↔ x ≤ T + 1 := by omega

/-- For `x ≥ 1`, `x - 1 < T ↔ x ≤ T`. -/
lemma _root_.Slice.UniqueTester.sub_one_lt_iff_le (x T : ℕ) (hx : 1 ≤ x) : x - 1 < T ↔ x ≤ T := by omega

/-- For `x ≥ 2`, `x - 1 - 1 = x - 2`. -/
lemma _root_.Slice.UniqueTester.sub_one_sub_one (x : ℕ) (hx : 2 ≤ x) : x - 1 - 1 = x - 2 := by omega

/-- `x - 1 - 0 = x - 1`. -/
lemma _root_.Slice.UniqueTester.sub_one_sub_zero (x : ℕ) : x - 1 - 0 = x - 1 := by omega

end NatArithmetic

/-! ## Consequences of `2 < m` -/

section BoundsDerivation

/-- From `2 < m`, derive `0 < m`. -/
lemma _root_.Slice.UniqueTester.pos_of_gt_two {m : ℕ} (h : 2 < m) : 0 < m := by omega

/-- From `2 < m`, derive `1 < m`. -/
lemma _root_.Slice.UniqueTester.one_lt_of_gt_two {m : ℕ} (h : 2 < m) : 1 < m := by omega

/-- `m - r + 1` is positive for natural numbers (this is `N = n - r + 1`). -/
lemma _root_.Slice.UniqueTester.N_pos (r m : ℕ) : 0 < m - r + 1 := by omega

end BoundsDerivation

/-! ## Casting natural-number subtraction to `ℝ` -/

section NatSubCast

/-- When `k ≤ m`, the cast of `m - k` equals `m - k` in the reals. -/
lemma _root_.Slice.UniqueTester.nat_sub_cast_eq {m k : ℕ} (h : k ≤ m) : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
  have : k ≤ m := h
  exact Nat.cast_sub h

/-- When `r < m`, the cast of `m - r` equals `m - r` in the reals. -/
lemma _root_.Slice.UniqueTester.nat_sub_cast_of_lt {r m : ℕ} (h : r < m) : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := by
  exact Nat.cast_sub (le_of_lt h)

end NatSubCast

/-! ## Position functions

A position function on `S` is any `pos : Fin n → ℕ` with `pos x = #{y ∈ S | y < x} + 1` for
`x ∈ S`. -/

section PositionFilter

variable [DecidableEq (Fin n)]

/-- A position function `pos x = #{y ∈ S | y < x} + 1` is injective on `S`: if
`pos i = pos j` for `i, j ∈ S`, then `i = j`. -/
lemma _root_.Slice.UniqueTester.pos_filter_injective {S : Finset (Fin n)} (pos : Fin n → ℕ)
    (hpos_def : ∀ x ∈ S, pos x = (S.filter (fun y => y < x)).card + 1)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (heq : pos i = pos j) : i = j := by
  obtain hlt | heq_ij | hgt := lt_trichotomy i j
  · -- i < j: then pos i < pos j, contradiction
    have h1 : (S.filter (fun y => y < i)).card < (S.filter (fun y => y < j)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
      · intro h_eq
        have : i ∉ S.filter (fun y => y < i) := by simp [Finset.mem_filter]
        have : i ∈ S.filter (fun y => y < i) := by rw [h_eq]; simp [Finset.mem_filter, hi, hlt]
        contradiction
    rw [hpos_def i hi, hpos_def j hj] at heq
    omega
  · exact heq_ij
  · -- j < i: then pos j < pos i, contradiction
    have h1 : (S.filter (fun y => y < j)).card < (S.filter (fun y => y < i)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
      · intro h_eq
        have : j ∉ S.filter (fun y => y < j) := by simp [Finset.mem_filter]
        have : j ∈ S.filter (fun y => y < j) := by rw [h_eq]; simp [Finset.mem_filter, hj, hgt]
        contradiction
    rw [hpos_def i hi, hpos_def j hj] at heq
    omega

omit [DecidableEq (Fin n)] in
/-- A position function `pos x = #{y ∈ S | y < x} + 1` is order-preserving on `S`: for
`i, j ∈ S`, `i < j ↔ pos i < pos j`. -/
lemma _root_.Slice.UniqueTester.pos_filter_lt_iff {S : Finset (Fin n)} (pos : Fin n → ℕ)
    (hpos_def : ∀ x ∈ S, pos x = (S.filter (fun y => y < x)).card + 1)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) : i < j ↔ pos i < pos j := by
  constructor
  · intro hlt
    rw [hpos_def i hi, hpos_def j hj]
    have h1 : (S.filter (fun y => y < i)).card < (S.filter (fun y => y < j)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
      · intro h_eq
        have : i ∉ S.filter (fun y => y < i) := by simp [Finset.mem_filter]
        have : i ∈ S.filter (fun y => y < i) := by rw [h_eq]; simp [Finset.mem_filter, hi, hlt]
        contradiction
    omega
  · intro hpos_lt
    obtain hlt | heq | hgt := lt_trichotomy i j
    · exact hlt
    · subst heq; omega
    · -- j < i implies pos j < pos i, contradiction
      have h1 : (S.filter (fun y => y < j)).card < (S.filter (fun y => y < i)).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
        · intro h_eq
          have : j ∉ S.filter (fun y => y < j) := by simp [Finset.mem_filter]
          have : j ∈ S.filter (fun y => y < j) := by rw [h_eq]; simp [Finset.mem_filter, hj, hgt]
          contradiction
      rw [hpos_def i hi, hpos_def j hj] at hpos_lt
      omega

end PositionFilter

end
end Slice
