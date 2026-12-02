import Slice.EnergyUpper.UniformCoeffs
open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-!
# Test threshold profiles for the overlap-`(r - 2)` sum

The off-diagonal sum `S_kr2 = offDiagonalK hr U (r - 2)` has the form
`A_kr2 · sum_T_sq + B_kr2 · sum_T + D_kr2` with `A_kr2 = (r - 1)/(N - 1)`
(`offDiagonal_kr2_moments_with_formula`). One way to determine `B_kr2` and `D_kr2` is to evaluate
`S_kr2` on threshold profiles where the piecewise formulas collapse:

a) constant thresholds: `T(F) = t` for all `F`;
b) a single bump: `T(F₀) = t` for one fiber and `0` for the others.

The two lemmas of this file treat only `t = 0`, realized by the empty family, where
`S_kr2 = 0`.
-/

/-- Constant threshold test case with `t = 0`: there is a left-compressed family (the empty one)
whose fiber thresholds are all `0` and whose overlap-`(r - 2)` off-diagonal sum vanishes.
-/
lemma _root_.Slice.UniqueTester.offDiagonal_kr2_constant_thresholds
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (_hrn : r < n)
    (t : ℕ) (ht_eq : t = 0) :
    let hr_pos : 0 < r := by omega
    let _N := n - r + 1
    let _C_n_r1 := Nat.choose n (r - 1)
    -- The constant threshold profile `T(F) = t = 0`
    ∃ (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U),
      -- All thresholds equal `t = 0`
      (∀ F : Slice n (r - 1), fiberCount hr_pos U F = t) ∧
      -- The off-diagonal sum is `0`
      (let hr' : 1 < r := by omega
       let S_kr2 := offDiagonalK hr' U (r - 2)
       S_kr2 = 0) := by
  classical
  intro hr_pos N C_n_r1

  -- The empty family gives every fiber the threshold `0`
  subst ht_eq
  let U : Finset (Slice n r) := ∅

  -- The empty family is left-compressed
  have hLC : Slice.LeftCompressed U := by
    intro i j hij S hS
    simp only [U] at hS
    exact absurd hS (Finset.notMem_empty S)

  use U, hLC
  constructor

  -- All thresholds are `0`
  · intro F
    simp only [U]
    unfold fiberCount
    have h_filter_empty : (fiberChoices F).attach.filter (fun x =>
          fiberMember hr_pos F x.1
            (by
              have : x.1 ∈ fiberChoices F := x.2
              exact (mem_fiberChoices (F:=F) (x:=x.1)).1 this)
            ∈ (∅ : Finset (Slice n r))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
    rw [h_filter_empty, Finset.card_empty]

  -- `S_kr2 = 0`, since every `innerCount` vanishes
  · intro hr' S_kr2
    simp only [S_kr2, offDiagonalK, U]
    have h_inner_zero : ∀ F₁ F₂ : Slice n (r - 1), innerCount hr' ∅ F₁ F₂ = 0 := by
      intro F₁ F₂
      unfold innerCount
      simp only [fiberCount]
      -- `fiberCount ∅ F = 0` for every `F`
      have h_thresh_F1 : (fiberChoices F₁).attach.filter (fun x =>
            fiberMember hr_pos F₁ x.1
              (by
                have : x.1 ∈ fiberChoices F₁ := x.2
                exact (mem_fiberChoices (F:=F₁) (x:=x.1)).1 this)
              ∈ (∅ : Finset (Slice n r))) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
      have h_thresh_F2 : (fiberChoices F₂).attach.filter (fun x =>
            fiberMember hr_pos F₂ x.1
              (by
                have : x.1 ∈ fiberChoices F₂ := x.2
                exact (mem_fiberChoices (F:=F₂) (x:=x.1)).1 this)
              ∈ (∅ : Finset (Slice n r))) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
      simp only [h_thresh_F1, h_thresh_F2, Finset.card_empty]
      -- All thresholds are `0`, so no coordinate satisfies the condition
      have : ∀ i : Fin n, ¬(i ∉ (F₁ : Finset _) ∧
               fiberRank F₁ i < 0 ∧
               i ∉ (F₂ : Finset _) ∧
               fiberRank F₂ i < 0) := by
        intro i ⟨_, h, _, _⟩
        omega
      simp only [this, ↓reduceIte, Finset.sum_const_zero]
    simp only [h_inner_zero, Finset.sum_const_zero]

/-- Single-bump test case with `t = 0`: there are a left-compressed family (the empty one) and a
fiber `F₀` with `T(F₀) = t = 0`, `T(F) = 0` for every other fiber, and vanishing overlap-`(r - 2)`
off-diagonal sum. With `t = 0` this is the same profile as `offDiagonal_kr2_constant_thresholds`.
-/
lemma _root_.Slice.UniqueTester.offDiagonal_kr2_single_bump
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n)
    (t : ℕ) (ht_eq : t = 0) :
    let hr_pos : 0 < r := by omega
    -- The single-bump profile with `t = 0`
    ∃ (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) (F₀ : Slice n (r - 1)),
      -- Only `F₀` may have a nonzero threshold (all are `0` when `t = 0`)
      (fiberCount hr_pos U F₀ = t) ∧
      (∀ F : Slice n (r - 1), F ≠ F₀ → fiberCount hr_pos U F = 0) ∧
      -- The off-diagonal sum is `0`
      (let hr' : 1 < r := by omega
       let S_kr2 := offDiagonalK hr' U (r - 2)
       S_kr2 = 0) := by
  classical
  intro hr_pos
  let N := n - r + 1
  -- For `t = 0`, take the empty family
  subst ht_eq
  let U : Finset (Slice n r) := ∅

  -- The empty family is left-compressed
  have hLC : Slice.LeftCompressed U := by
    intro i j hij S hS
    simp only [U] at hS
    exact absurd hS (Finset.notMem_empty S)

  -- Any fiber `F₀` works; `Slice n (r - 1)` is nonempty since `r - 1 ≤ n`
  have hr1_pos : 0 < r - 1 := by omega
  have hr1_le_n : r - 1 ≤ n := by omega

  have h_nonempty : Nonempty (Slice n (r - 1)) := by
    have : 0 < Fintype.card (Slice n (r - 1)) := by
      rw [Slice.card]
      have : 0 < Nat.choose n (r - 1) := Nat.choose_pos hr1_le_n
      exact this
    exact Fintype.card_pos_iff.mp this

  let F₀ : Slice n (r - 1) := Classical.choice h_nonempty

  use U, hLC, F₀

  constructor
  -- `T(F₀) = 0`
  · simp only [U]
    unfold fiberCount
    have h_filter_empty : (fiberChoices F₀).attach.filter (fun x =>
          fiberMember hr_pos F₀ x.1
            (by
              have : x.1 ∈ fiberChoices F₀ := x.2
              exact (mem_fiberChoices (F:=F₀) (x:=x.1)).1 this)
            ∈ (∅ : Finset (Slice n r))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
    rw [h_filter_empty, Finset.card_empty]

  constructor
  -- Every other threshold is `0`
  · intro F hF
    simp only [U]
    unfold fiberCount
    have h_filter_empty : (fiberChoices F).attach.filter (fun x =>
          fiberMember hr_pos F x.1
            (by
              have : x.1 ∈ fiberChoices F := x.2
              exact (mem_fiberChoices (F:=F) (x:=x.1)).1 this)
            ∈ (∅ : Finset (Slice n r))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
    rw [h_filter_empty, Finset.card_empty]

  -- `S_kr2 = 0`, since every `innerCount` vanishes
  · intro hr' S_kr2
    simp only [S_kr2, offDiagonalK, U]
    have h_inner_zero : ∀ F₁ F₂ : Slice n (r - 1), innerCount hr' ∅ F₁ F₂ = 0 := by
      intro F₁ F₂
      unfold innerCount
      simp only [fiberCount]
      -- `fiberCount ∅ F = 0` for every `F`
      have h_thresh_F1 : (fiberChoices F₁).attach.filter (fun x =>
            fiberMember hr_pos F₁ x.1
              (by
                have : x.1 ∈ fiberChoices F₁ := x.2
                exact (mem_fiberChoices (F:=F₁) (x:=x.1)).1 this)
              ∈ (∅ : Finset (Slice n r))) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
      have h_thresh_F2 : (fiberChoices F₂).attach.filter (fun x =>
            fiberMember hr_pos F₂ x.1
              (by
                have : x.1 ∈ fiberChoices F₂ := x.2
                exact (mem_fiberChoices (F:=F₂) (x:=x.1)).1 this)
              ∈ (∅ : Finset (Slice n r))) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, and_false]
      simp only [h_thresh_F1, h_thresh_F2, Finset.card_empty]
      -- All thresholds are `0`, so no coordinate satisfies the condition
      have : ∀ i : Fin n, ¬(i ∉ (F₁ : Finset _) ∧
               fiberRank F₁ i < 0 ∧
               i ∉ (F₂ : Finset _) ∧
               fiberRank F₂ i < 0) := by
        intro i ⟨_, h, _, _⟩
        omega
      simp only [this, ↓reduceIte, Finset.sum_const_zero]
    simp only [h_inner_zero, Finset.sum_const_zero]

end
end Slice
