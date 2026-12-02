import Slice.EnergyUpper.ProfileSumThreshold

/-!
# Structure of overlap-`(r - 2)` fiber pairs

`kr2_pair_structure`: two distinct `(r - 1)`-fibers with `|F₁ ∩ F₂| = r - 2` are `K ∪ {a}` and
`K ∪ {b}` with `K = F₁ ∩ F₂` and distinct `a, b ∉ K`. Also `compK_card` (`|Kᶜ| = n - r + 2` when
`|K| = r - 2`) and `indicator_product_kr2`, which rewrites the sum of products of the two threshold
indicators as a count. The primed versions take the bounds `2 < r < n` from a `SliceContext`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/--
Structure of fiber pairs with overlap `r - 2`, the largest overlap of two distinct
`(r - 1)`-fibers.

If `2 < r` and two distinct `(r - 1)`-fibers `F₁, F₂` have `|F₁ ∩ F₂| = r - 2`, then
`K := F₁ ∩ F₂` has cardinality `r - 2`, and `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` for some distinct
`a, b ∉ K`.
-/
lemma _root_.Slice.UniqueTester.kr2_pair_structure {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (_hrn : r < n)
    (F₁ F₂ : Slice n (r - 1))
    (h_ne : F₁ ≠ F₂)
    (h_overlap : (F₁.val ∩ F₂.val).card = r - 2) :
    ∃ (K : Finset (Fin n)) (a b : Fin n),
      K.card = r - 2 ∧
      a ≠ b ∧
      a ∉ K ∧
      b ∉ K ∧
      K = F₁.val ∩ F₂.val ∧
      F₁.val = K ∪ {a} ∧
      F₂.val = K ∪ {b} := by
  set K := F₁.val ∩ F₂.val with hK_def

  have h_F1_card : F₁.val.card = r - 1 := F₁.property
  have h_F2_card : F₂.val.card = r - 1 := F₂.property
  have h_K_card : K.card = r - 2 := h_overlap

  -- `F₁ \ K` has exactly one element
  have h_F1_diff_card : (F₁.val \ K).card = 1 := by
    have h_inter_sub : K ⊆ F₁.val := Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset h_inter_sub, h_F1_card, h_K_card]
    have hr_ge_3 : r ≥ 3 := hr
    omega

  -- `F₂ \ K` has exactly one element
  have h_F2_diff_card : (F₂.val \ K).card = 1 := by
    have h_inter_sub : K ⊆ F₂.val := by
      rw [hK_def]
      exact Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset h_inter_sub, h_F2_card, h_K_card]
    have hr_ge_3 : r ≥ 3 := hr
    omega

  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h_F1_diff_card
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h_F2_diff_card

  use K, a, b

  refine ⟨h_K_card, ?_, ?_, ?_, rfl, ?_, ?_⟩

  · -- `a ≠ b`
    intro hab
    -- If `a = b`, then `F₁ = F₂`
    have h_F1_eq : F₁.val = K ∪ {a} := by
      have h_K_sub_F1 : K ⊆ F₁.val := Finset.inter_subset_left
      have : (F₁.val \ K) ∪ K = F₁.val := Finset.sdiff_union_of_subset h_K_sub_F1
      rw [ha_eq, Finset.union_comm] at this
      exact this.symm
    have h_F2_eq : F₂.val = K ∪ {b} := by
      have h_K_sub_F2 : K ⊆ F₂.val := by
        rw [hK_def]
        exact Finset.inter_subset_right
      have : (F₂.val \ K) ∪ K = F₂.val := Finset.sdiff_union_of_subset h_K_sub_F2
      rw [hb_eq, Finset.union_comm] at this
      exact this.symm
    rw [hab] at h_F1_eq
    have : F₁ = F₂ := by
      ext x
      simp [h_F1_eq, h_F2_eq]
    exact h_ne this

  · -- `a ∉ K`
    have : a ∈ F₁.val \ K := by rw [ha_eq]; simp
    exact Finset.mem_sdiff.mp this |>.2

  · -- `b ∉ K`
    have : b ∈ F₂.val \ K := by rw [hb_eq]; simp
    exact Finset.mem_sdiff.mp this |>.2

  · -- `F₁ = K ∪ {a}`
    have h_K_sub_F1 : K ⊆ F₁.val := Finset.inter_subset_left
    have : (F₁.val \ K) ∪ K = F₁.val := Finset.sdiff_union_of_subset h_K_sub_F1
    rw [ha_eq, Finset.union_comm] at this
    exact this.symm

  · -- `F₂ = K ∪ {b}`
    have h_K_sub_F2 : K ⊆ F₂.val := by
      rw [hK_def]
      exact Finset.inter_subset_right
    have : (F₂.val \ K) ∪ K = F₂.val := Finset.sdiff_union_of_subset h_K_sub_F2
    rw [hb_eq, Finset.union_comm] at this
    exact this.symm

/-- `kr2_pair_structure` with the bounds taken from a `SliceContext`. -/
lemma _root_.Slice.UniqueTester.kr2_pair_structure' {n r : ℕ} [DecidableEq (Fin n)]
    (ctx : SliceContext n r)
    (F₁ F₂ : Slice n (r - 1))
    (h_ne : F₁ ≠ F₂)
    (h_overlap : (F₁.val ∩ F₂.val).card = r - 2) :
    ∃ (K : Finset (Fin n)) (a b : Fin n),
      K.card = r - 2 ∧
      a ≠ b ∧
      a ∉ K ∧
      b ∉ K ∧
      K = F₁.val ∩ F₂.val ∧
      F₁.val = K ∪ {a} ∧
      F₂.val = K ∪ {b} :=
  kr2_pair_structure ctx.hr ctx.hrn F₁ F₂ h_ne h_overlap

/--
For `|K| = r - 2`, the complement of `K` has exactly `n - r + 2 = N + 1` elements, where
`N = n - r + 1`. For a pair `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}`, these are the coordinates outside `K`.
-/
lemma _root_.Slice.UniqueTester.compK_card {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n)
    (K : Finset (Fin n))
    (hK : K.card = r - 2) :
    (Finset.univ \ K).card = n - r + 2 := by
  have h : (Finset.univ \ K).card + K.card = (Finset.univ : Finset (Fin n)).card := by
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [hK] at h
  omega

/-- `compK_card` with the bounds taken from a `SliceContext`. -/
lemma _root_.Slice.UniqueTester.compK_card' {n r : ℕ} [DecidableEq (Fin n)]
    (ctx : SliceContext n r)
    (K : Finset (Fin n))
    (hK : K.card = r - 2) :
    (Finset.univ \ K).card = n - r + 2 :=
  compK_card ctx.hr ctx.hrn K hK

/--
The sum of products of threshold indicators of two fibers is a count.

For two `(r - 1)`-fibers `F₁, F₂`, the sum `∑ᵢ 1[i ∉ F₁, rank_F₁(i) < T(F₁)] ·
1[i ∉ F₂, rank_F₂(i) < T(F₂)]` is the number of coordinates `i ∉ F₁ ∪ F₂` with
`rank_F₁(i) < T(F₁)` and `rank_F₂(i) < T(F₂)`. No overlap hypothesis is needed.
-/
lemma _root_.Slice.UniqueTester.indicator_product_kr2 {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) :
    let hr_pos : 0 < r := by omega
    let indicator_F₁ := fun (i : Fin n) =>
      if i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁
      then (1 : ℝ) else 0
    let indicator_F₂ := fun (i : Fin n) =>
      if i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
      then (1 : ℝ) else 0
    ∑ i : Fin n, indicator_F₁ i * indicator_F₂ i =
    (Finset.univ.filter (fun i =>
      i ∉ F₁.val ∧ i ∉ F₂.val ∧
      fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
      fiberRank F₂ i < fiberCount hr_pos U F₂)).card := by
  let hr_pos : 0 < r := by omega

  -- The product of the indicators is the indicator of the four conditions
  have h_product : ∀ i : Fin n,
    (if i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ then (1 : ℝ) else 0) *
    (if i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂ then (1 : ℝ) else 0) =
    if i ∉ F₁.val ∧ i ∉ F₂.val ∧
       fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
       fiberRank F₂ i < fiberCount hr_pos U F₂
    then (1 : ℝ) else 0 := by
    intro i
    by_cases h1 : i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁
    · by_cases h2 : i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
      · simp only [h1, h2]
        have h4 : i ∉ F₁.val ∧ i ∉ F₂.val ∧
                  fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                  fiberRank F₂ i < fiberCount hr_pos U F₂ :=
          ⟨h1.1, h2.1, h1.2, h2.2⟩
        simp
      · simp only [h1, h2, ite_false, mul_zero]
        split_ifs
        · rename_i h4
          exfalso
          exact h2 ⟨h4.2.1, h4.2.2.2⟩
        · rfl
    · simp only [h1, ite_false, zero_mul]
      split_ifs
      · rename_i h4
        exfalso
        exact h1 ⟨h4.1, h4.2.2.1⟩
      · rfl

  calc ∑ i : Fin n,
        (if i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ then (1 : ℝ) else 0) *
        (if i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂ then (1 : ℝ) else 0)
      = ∑ i : Fin n, if i ∉ F₁.val ∧ i ∉ F₂.val ∧
                        fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                        fiberRank F₂ i < fiberCount hr_pos U F₂
                     then (1 : ℝ) else 0 := by
          congr 1
          ext i
          exact h_product i
    _ = (Finset.univ.filter (fun i =>
          i ∉ F₁.val ∧ i ∉ F₂.val ∧
          fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
          fiberRank F₂ i < fiberCount hr_pos U F₂)).card := by
          rw [Finset.sum_ite]
          simp [Finset.sum_const, nsmul_eq_mul, mul_one]


end
end Slice
