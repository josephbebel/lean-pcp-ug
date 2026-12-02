import Slice.EnergyUpper.Kr2.MomentSum

/-!
# Off-diagonal sums of fiber thresholds

Definitions for the off-diagonal part of `∑ᵢ αᵢ²` in the energy upper bound on the slice: the
real-valued fiber thresholds `fiberT`, their moments `sumT` and `sumT_sq`, the pair count
`innerCount F₁ F₂` of coordinates below both thresholds, the off-diagonal sum `offDiagonal` over
ordered pairs `F₁ ≠ F₂`, and its overlap classes `offDiagonalK k`. The lemma
`offDiagonal_partition` splits `offDiagonal` into the classes `k = 0, …, r - 2`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The fiber threshold `T(F) = fiberCount U F`, as a real number. -/
def _root_.Slice.UniqueTester.fiberT
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (F : Slice n (r - 1)) : ℝ :=
  let hr_pos : 0 < r := by omega
  (fiberCount hr_pos U F : ℝ)

/-- Sum of squared thresholds over all `(r - 1)`-fibers: `∑_F T(F)²`, the second moment of the
threshold distribution. -/
def _root_.Slice.UniqueTester.sumT_sq
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r)) : ℝ :=
  ∑ F : Slice n (r - 1), (fiberT hr U F) ^ 2

/-- Sum of thresholds over all `(r - 1)`-fibers: `∑_F T(F)`, the first moment of the threshold
distribution. -/
def _root_.Slice.UniqueTester.sumT
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r)) : ℝ :=
  ∑ F : Slice n (r - 1), fiberT hr U F

/-- Inner off-diagonal count for a pair of fibers `(F₁, F₂)`: the number of coordinates `i` with

- `i ∉ F₁` and `fiberRank F₁ i < T(F₁)`, and
- `i ∉ F₂` and `fiberRank F₂ i < T(F₂)`.

This is the summand of the off-diagonal sum in the profile identity for `∑ᵢ αᵢ²`.
-/
def _root_.Slice.UniqueTester.innerCount
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) : ℝ :=
  let hr_pos : 0 < r := by omega
  ∑ i : Fin n,
    (if i ∉ (F₁ : Finset _) ∧
         fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
         i ∉ (F₂ : Finset _) ∧
         fiberRank F₂ i < fiberCount hr_pos U F₂
     then (1 : ℝ) else 0)

/-- Off-diagonal sum over all ordered pairs `F₁ ≠ F₂`: `∑_{F₁ ≠ F₂} innerCount F₁ F₂`, which
appears in the profile identity for `∑ᵢ αᵢ²`.
-/
def _root_.Slice.UniqueTester.offDiagonal
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r)) : ℝ :=
  ∑ F₁ : Slice n (r - 1),
    ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ => F₁ ≠ F₂),
      innerCount hr U F₁ F₂

/-- The overlap-`k` part of the off-diagonal sum: `offDiagonal` restricted to the pairs
`(F₁, F₂)` with `|F₁ ∩ F₂| = k`.
-/
def _root_.Slice.UniqueTester.offDiagonalK
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (k : ℕ) : ℝ :=
  ∑ F₁ : Slice n (r - 1),
    ∑ F₂ ∈
        (Finset.univ : Finset (Slice n (r - 1))).filter
          (fun F₂ => F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = k),
      innerCount hr U F₁ F₂

/-- The off-diagonal sum is the sum of its overlap classes:
`offDiagonal = ∑_{k=0}^{r-2} offDiagonalK k`. The class `k = r - 2` consists of the pairs
`K ∪ {a}`, `K ∪ {b}` with `|K| = r - 2`.
-/
lemma _root_.Slice.UniqueTester.offDiagonal_partition
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (U : Finset (Slice n r)) :
  offDiagonal hr U = ∑ k ∈ Finset.range (r - 1), offDiagonalK hr U k := by
  classical
  unfold offDiagonal offDiagonalK
  -- Sum over `k`, then `F₁`, then `F₂`
  rw [Finset.sum_comm]
  congr 1
  funext F₁
  -- For fixed `F₁`, partition the `F₂ ≠ F₁` by `k = |F₁ ∩ F₂|`
  have partition_filter :
      (∑ F₂ ∈ Finset.univ.filter (fun F₂ => F₁ ≠ F₂), innerCount hr U F₁ F₂) =
      ∑ k ∈ Finset.range (r - 1),
        ∑ F₂ ∈ Finset.univ.filter (fun F₂ => F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = k),
          innerCount hr U F₁ F₂ := by
    have : Finset.univ.filter (fun F₂ => F₁ ≠ F₂) =
           Finset.biUnion (Finset.range (r - 1))
             (fun k => Finset.univ.filter (fun F₂ => F₁ ≠ F₂ ∧ (F₁.val ∩ F₂.val).card = k)) := by
      ext F₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                 Finset.mem_range]
      constructor
      · intro hne
        -- `|F₁ ∩ F₂| < r - 1` when `F₁ ≠ F₂`
        have hcard : (F₁.val ∩ F₂.val).card < r - 1 := by
          by_contra h
          push Not at h
          have hle : (F₁.val ∩ F₂.val).card ≤ r - 1 := by
            have : (F₁.val ∩ F₂.val).card ≤ F₁.val.card :=
              Finset.card_le_card Finset.inter_subset_left
            rw [F₁.2] at this
            exact this
          have heq : (F₁.val ∩ F₂.val).card = r - 1 := by omega
          -- If `|F₁ ∩ F₂| = r - 1 = |F₁| = |F₂|`, then `F₁ = F₂`
          have hval_eq : F₁.val = F₂.val := by
            have h1 : F₁.val ∩ F₂.val ⊆ F₁.val := Finset.inter_subset_left
            have h2 : F₁.val ∩ F₂.val ⊆ F₂.val := Finset.inter_subset_right
            have hcard1 : (F₁.val ∩ F₂.val).card = F₁.val.card := by rw [heq, F₁.2]
            have hcard1' : F₁.val.card ≤ (F₁.val ∩ F₂.val).card := le_of_eq hcard1.symm
            have eq1 : F₁.val ∩ F₂.val = F₁.val :=
              Finset.eq_of_subset_of_card_le h1 hcard1'
            rw [← eq1]
            have hcard2 : (F₁.val ∩ F₂.val).card = F₂.val.card := by rw [heq, F₂.2]
            have hcard2' : F₂.val.card ≤ (F₁.val ∩ F₂.val).card := le_of_eq hcard2.symm
            exact Finset.eq_of_subset_of_card_le h2 hcard2'
          exact hne (Subtype.ext hval_eq)
        exact ⟨(F₁.val ∩ F₂.val).card, hcard, hne, rfl⟩
      · intro ⟨k, _, hne, _⟩
        exact hne
    rw [this, Finset.sum_biUnion]
    · intro k₁ _ k₂ _ hne
      -- Different values of `k` give disjoint classes
      simp only [Function.onFun]
      rw [Finset.disjoint_iff_ne]
      intro F₂ hF₂₁ F₂' hF₂₂ heq_F
      subst heq_F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF₂₁ hF₂₂
      have : k₁ = k₂ := hF₂₁.2.symm.trans hF₂₂.2
      exact hne this
  exact partition_filter


end
end Slice
