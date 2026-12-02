import Slice.EnergyUpper.Phase3Extraction

/-!
# The piecewise overlap-`(r - 2)` sum as a moment polynomial

`kr2_group_by_degree`: for a left-compressed family `U` and `2 < r < n`, twice the sum of the
three-region formula `R₁ + R₂ + R₃` over the triples `(K, a, b)` with `a < b` is an affine form in
`sumT_sq` and `sumT`, with coefficients that may depend on `U`. The proof identifies that sum
with the off-diagonal sum `offDiagonalK hr U (r - 2)`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For a left-compressed family `U` and `2 < r < n`, the overlap-`(r - 2)` piecewise sum
`S_kr2_sum` (over the triples `(K, a, b)` with `a < b`) satisfies
    `2 * S_kr2_sum = A_kr2 * sumT_sq + B_kr2 * sumT + D_kr2`
for some reals `A_kr2`, `B_kr2`, `D_kr2`. The coefficients are existentially quantified for each
`U`, so they may depend on `U`.

The proof shows `2 * S_kr2_sum = offDiagonalK U (r - 2)`: the sum over all `a ≠ b` is twice the
sum over `a < b` (`kr2_symmetrize_pairs`), each summand is `innerCount F₁ F₂`
(`kr2_apply_piecewise_formula`), and the triples reindex the fiber pairs
(`kr2_pairs_reindex_bijection`). It then applies `offDiagonal_kr2_moments`.
-/
lemma _root_.Slice.UniqueTester.kr2_group_by_degree
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) :
    let N : ℕ := n - r + 1
    let hr_pos : 0 < r := by omega
    let hr' : 1 < r := by omega
    let S_kr2_sum : ℝ :=
      ∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        if hcond : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b ∧ a < b then
          let compK := Finset.univ \ K
          let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
          let p_a := pos a
          let p_b := pos b
          let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.1, hcond.1]
            omega⟩
          let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.2.1, hcond.1]
            omega⟩
          let T₁ := fiberCount hr_pos U F₁
          let T₂ := fiberCount hr_pos U F₂
          let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
          let R₂ := (Nat.sub (Nat.min (p_b - 1) (Nat.min (T₁ + 1) T₂)) p_a : ℝ)
          let R₃ := (Nat.sub (Nat.min (N + 1) (Nat.min (T₁ + 1) (T₂ + 1))) p_b : ℝ)
          R₁ + R₂ + R₃
        else 0
    ∃ A_kr2 B_kr2 D_kr2 : ℝ,
      2 * S_kr2_sum =
        A_kr2 * sumT_sq hr' U + B_kr2 * sumT hr' U + D_kr2 := by
  classical
  intro N hr_pos hr' S_kr2_sum

  -- Moment decomposition of `offDiagonalK (r - 2)`
  obtain ⟨A_kr2, B_kr2, D_kr2, h_decomp⟩ :=
    offDiagonal_kr2_moments (n := n) (r := r) (by omega : 1 < r) hrn U hLC


  refine ⟨A_kr2, B_kr2, D_kr2, ?_⟩

  -- The sum over all `a ≠ b` is twice the sum over `a < b`
  have h_sym : (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
      if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
        let compK := Finset.univ \ K
        let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
        let p_a := pos a
        let p_b := pos b
        let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]; omega⟩
        let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
          rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]; omega⟩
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
      else 0) = 2 * S_kr2_sum := kr2_symmetrize_pairs hr U

  calc 2 * S_kr2_sum
      = (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
          if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
            let compK := Finset.univ \ K
            let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
            let p_a := pos a
            let p_b := pos b
            let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
              rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]; omega⟩
            let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
              rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]; omega⟩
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
          else 0) := h_sym.symm
    _ = (∑ K : Finset (Fin n), ∑ a : Fin n, ∑ b : Fin n,
          if h : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b then
            let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
              rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.1, h.1]; omega⟩
            let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
              rw [Finset.union_singleton, Finset.card_insert_of_notMem h.2.2.1, h.1]; omega⟩
            innerCount hr' U F₁ F₂
          else 0) := by
      -- Each summand is `innerCount F₁ F₂`
      convert (kr2_apply_piecewise_formula hr hrn U).symm using 2
    _ = offDiagonalK hr' U (r - 2) := by
      -- The triples `(K, a, b)` reindex the fiber pairs with overlap `r - 2`
      simpa [offDiagonalK] using (kr2_pairs_reindex_bijection hr U).symm
    _ = A_kr2 * sumT_sq hr' U + B_kr2 * sumT hr' U + D_kr2 := h_decomp

end
end Slice
