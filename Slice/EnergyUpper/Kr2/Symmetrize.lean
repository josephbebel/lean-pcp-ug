import Slice.EnergyUpper.Kr2.ApplyPiecewise

/-!
# Symmetrizing the overlap-`(r - 2)` sum

`kr2_symmetrize_pairs`: the sum of the three-region formula over triples `(K, a, b)` with
`a ≠ b` is twice the sum over triples with `a < b`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The sum of the three-region formula over the triples `(K, a, b)` with `a ≠ b` is twice the
sum over the triples with `a < b` (for `2 < r`).

The position function is strictly increasing on the complement of `K`, so `a < b` gives
`p_a < p_b`. The summand for `b < a` is the summand for `(b, a)` with the thresholds `T₁`, `T₂` and
the positions `p_a`, `p_b` swapped, so swapping `a` and `b` turns the `b < a` part into the
`a < b` part.
-/
lemma _root_.Slice.UniqueTester.kr2_symmetrize_pairs
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r)
    (U : Finset (Slice n r)) :
    let N : ℕ := n - r + 1
    let hr_pos : 0 < r := by omega
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
    if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
      let compK := Finset.univ \ K
      let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
      let p_a := pos a
      let p_b := pos b
      let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
        omega⟩
      let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
        omega⟩
      let T₁ := fiberCount hr_pos U F₁
      let T₂ := fiberCount hr_pos U F₂
      if p_a < p_b then
        let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
        R₁ + R₂ + R₃
      else
        let R₁ := (Nat.min (p_b - 1) (Nat.min T₂ T₁) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_a - 1) (Nat.min (T₂ + 1) T₁)) p_b : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₂ + 1) (T₁ + 1))) p_a : ℝ)
        R₁ + R₂ + R₃
    else 0) =
    2 * (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
    if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b ∧ a < b then
      let compK := Finset.univ \ K
      let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
      let p_a := pos a
      let p_b := pos b
      let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
        omega⟩
      let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
        rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
        omega⟩
      let T₁ := fiberCount hr_pos U F₁
      let T₂ := fiberCount hr_pos U F₂
      let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
      let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
      let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
      R₁ + R₂ + R₃
    else 0) := by
  intro N hr_pos
  -- Split the sum over `a ≠ b` into the parts `a < b` and `b < a`. Positions preserve the order,
  -- and the `b < a` summand is the `a < b` summand with `(a, b)` and `(T₁, T₂)` swapped.

  have h_split_by_order :
      (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          let p_a := pos a
          let p_b := pos b
          let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
            omega⟩
          let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
            omega⟩
          let T₁ := fiberCount hr_pos U F₁
          let T₂ := fiberCount hr_pos U F₂
          if p_a < p_b then
            let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
            let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
            let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
            R₁ + R₂ + R₃
          else
            let R₁ := (Nat.min (p_b - 1) (Nat.min T₂ T₁) : ℝ)
            let R₂ := (Nat.sub (Nat.min (p_a - 1) (Nat.min (T₂ + 1) T₁)) p_b : ℝ)
            let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₂ + 1) (T₁ + 1))) p_a : ℝ)
            R₁ + R₂ + R₃
        else 0) =
      (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          let p_a := pos a
          let p_b := pos b
          let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
            omega⟩
          let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
            omega⟩
          let T₁ := fiberCount hr_pos U F₁
          let T₂ := fiberCount hr_pos U F₂
          -- `a < b` gives `p_a < p_b`
          let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
          let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
          let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
          R₁ + R₂ + R₃
        else 0) +
      (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          let p_a := pos a
          let p_b := pos b
          let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
            omega⟩
          let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
            omega⟩
          let T₁ := fiberCount hr_pos U F₁
          let T₂ := fiberCount hr_pos U F₂
          -- `b < a` gives `p_b < p_a`
          let R₁ := (Nat.min (p_b - 1) (Nat.min T₂ T₁) : ℝ)
          let R₂ := (Nat.sub (Nat.min (p_a - 1) (Nat.min (T₂ + 1) T₁)) p_b : ℝ)
          let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₂ + 1) (T₁ + 1))) p_a : ℝ)
          R₁ + R₂ + R₃
        else 0) := by

      -- The position is strictly increasing on `compK`
      have pos_mono : ∀ (K : Finset (Fin n)) (x y : Fin n),
          x ∉ K → y ∉ K → x < y →
          ((Finset.univ \ K).filter (fun j => j < x)).card <
          ((Finset.univ \ K).filter (fun j => j < y)).card := by
        intro K x y hx _ hxy
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hxy⟩
        · intro heq
          have hx_mem : x ∈ (Finset.univ \ K).filter (fun j => j < y) := by
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨hx, hxy⟩
          rw [← heq] at hx_mem
          simp only [Finset.mem_filter] at hx_mem
          omega


      conv_rhs =>
        rw [← Finset.sum_add_distrib]
        arg 2; ext K
        rw [← Finset.sum_add_distrib]
        arg 2; ext a
        rw [← Finset.sum_add_distrib]

      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_

      by_cases hcond : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b
      · have hab_trichotomy : a < b ∨ b < a := by
          omega

        rcases hab_trichotomy with hab_lt | hba_lt
        · -- Case `a < b`, so `p_a < p_b`
          have hp_lt : ((Finset.univ \ K).filter (fun j => j < a)).card + 1 <
                       ((Finset.univ \ K).filter (fun j => j < b)).card + 1 := by
            have := pos_mono K a b hcond.2.1 hcond.2.2.1 hab_lt
            omega

          have hcond_ab : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b :=
            ⟨hcond.1, hcond.2.1, hcond.2.2.1, hab_lt⟩
          have hcond_ba_false :
            ¬ (K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a) := by
            intro h'
            have : a < a := lt_trans hab_lt h'.2.2.2
            exact lt_irrefl _ this

          simp only [ite_eq_left hp_lt]
          grind

        · -- Case `b < a`, so `¬ p_a < p_b`
          have hp_not_lt :
            ¬ (((Finset.univ \ K).filter (fun j => j < a)).card + 1 <
               ((Finset.univ \ K).filter (fun j => j < b)).card + 1) := by
            have := pos_mono K b a hcond.2.2.1 hcond.2.1 hba_lt
            omega

          have hcond_ab_false :
            ¬ (K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b) := by
            intro h'
            have : b < b := lt_trans hba_lt h'.2.2.2
            exact lt_irrefl _ this

          have hcond_ba : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a :=
            ⟨hcond.1, hcond.2.1, hcond.2.2.1, hba_lt⟩

          simp only [ite_eq_right hp_not_lt]
          grind

      · have h_ab_neg : ¬(K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b) := by
          intro ⟨h1, h2, h3, h4⟩
          exact hcond ⟨h1, h2, h3, h4.ne⟩
        have h_ba_neg : ¬(K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a) := by
          intro ⟨h1, h2, h3, h4⟩
          exact hcond ⟨h1, h2, h3, h4.ne'⟩
        simp only
        grind

  simp only [h_split_by_order]

  -- Swapping `(a, b)` in the `b < a` part gives the `a < b` part
  have h_swap_symmetry :
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a then
        let compK := Finset.univ \ K
        let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
        let p_a := pos a
        let p_b := pos b
        let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
          omega⟩
        let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
          omega⟩
        let T₁ := fiberCount hr_pos U F₁
        let T₂ := fiberCount hr_pos U F₂
        let R₁ := (Nat.min (p_b - 1) (Nat.min T₂ T₁) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_a - 1) (Nat.min (T₂ + 1) T₁)) p_b : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₂ + 1) (T₁ + 1))) p_a : ℝ)
        R₁ + R₂ + R₃
      else 0) =
    (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b then
        let compK := Finset.univ \ K
        let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
        let p_a := pos a
        let p_b := pos b
        let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]
          omega⟩
        let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]
          omega⟩
        let T₁ := fiberCount hr_pos U F₁
        let T₂ := fiberCount hr_pos U F₂
        let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
        let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
        let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
        R₁ + R₂ + R₃
      else 0) := by
    apply Finset.sum_congr rfl
    intro K _hK
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ b < a
    · have h' : K.card = r - 2 ∧ b ∉ K ∧ a ∉ K ∧ b < a := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
      simp only
      grind
    · have h' : ¬(K.card = r - 2 ∧ b ∉ K ∧ a ∉ K ∧ b < a) := by
        intro ⟨hc, hb, ha, hab⟩
        exact h ⟨hc, ha, hb, hab⟩
      simp only
      grind

  rw [h_swap_symmetry]
  rw [← two_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have equiv : (K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a < b) ↔
               (K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b ∧ a < b) := by
    constructor
    · intro ⟨hc, ha, hb, hab⟩
      exact ⟨hc, ha, hb, by omega, hab⟩
    · intro ⟨hc, ha, hb, _, hab⟩
      exact ⟨hc, ha, hb, hab⟩
  simp only [equiv]

end
end Slice
