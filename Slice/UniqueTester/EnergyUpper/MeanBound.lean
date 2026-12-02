import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Slice.Basic
import Slice.Fiber.MemberChoice

open scoped BigOperators

namespace Slice.UniqueTester
open Probability

/-- Binomial identity: C(n,r) * r = C(n,r-1) * (n-r+1) -/
lemma choose_mul_eq_choose_pred_mul_sub (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
  Nat.choose n r * r = Nat.choose n (r - 1) * (n - r + 1) := by
  have h := Nat.choose_succ_right_eq n (r - 1)
  -- h : n.choose (r - 1 + 1) * (r - 1 + 1) = n.choose (r - 1) * (n - (r - 1))
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hn1 : n - (r - 1) = n - r + 1 := by omega
  simp only [hr1, hn1] at h
  exact h

section AvgHelpers

variable {β ι κ : Type*}
variable [Fintype β] [Fintype ι] [Fintype κ]
variable [DecidableEq β] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq β] in
/-- Uniform average over a finite type (matches the usage in your files). -/
@[simp] lemma avg_def (g : β → ℝ) :
  avg g = (∑ x : β, g x) / (Fintype.card β : ℝ) := by
  unfold avg
  rfl

omit [DecidableEq β] [DecidableEq ι] in
/-- Linearity in one finite sum under the average. -/
lemma avg_sum (g : β → ι → ℝ) :
  avg (fun x : β => ∑ i : ι, g x i)
  = ∑ i : ι, avg (fun x : β => g x i) := by
  classical
  simp only [avg_def]
  have : ∑ x : β, ∑ i : ι, g x i = ∑ i : ι, ∑ x : β, g x i := Finset.sum_comm
  rw [this, Finset.sum_div]

omit [DecidableEq β] [DecidableEq ι] [DecidableEq κ] in
/-- Linearity in a finite **double** sum under the average. -/
lemma avg_sum₂ (g : β → ι → κ → ℝ) :
  avg (fun x : β => ∑ i : ι, ∑ j : κ, g x i j)
  = ∑ i : ι, ∑ j : κ, avg (fun x : β => g x i j) := by
  classical
  rw [avg_sum]
  congr 1
  ext i
  rw [avg_sum]

end AvgHelpers
section JensenSq

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- `E[X^2] ≥ (E[X])^2` for the uniform average on a finite type. -/
lemma avg_sq_ge_sq_avg (g : β → ℝ) [Nonempty β] :
  avg (fun x => (g x)^2) ≥ (avg g)^2 := by
  classical
  -- Write m = avg g and use ∑ (g - m)^2 ≥ 0.
  have h_nonneg : 0 ≤ ∑ x : β, (g x - avg g)^2 := by
    refine Finset.sum_nonneg fun x _ => ?_
    positivity
  -- Expand ∑(g - m)^2 = ∑ g^2 - 2 m ∑ g + (card) m^2.
  have hcard : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  -- Expand the squares and simplify
  have h_expand : ∑ x : β, (g x - avg g)^2 =
      ∑ x : β, ((g x)^2 - 2 * (g x) * (avg g) + (avg g)^2) := by
    refine Finset.sum_congr rfl fun x_val _ => ?_
    ring
  rw [h_expand] at h_nonneg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h_nonneg
  -- Rearrange: extract the constant from the middle sum
  have h_nonneg' : 0 ≤ (∑ x : β, (g x)^2) - 2 * avg g * (∑ x : β, g x) + Fintype.card β * (avg g)^2 := by
    have h1 : (∑ x : β, 2 * g x * avg g) = 2 * avg g * (∑ x : β, g x) := by
      trans (∑ x : β, avg g * (2 * g x))
      · congr 1; ext x; ring
      · rw [← Finset.mul_sum]
        ring_nf
        have : ∑ x : β, g x * 2 = (∑ x : β, g x) * 2 := by
          rw [← Finset.sum_mul]
        rw [this]
        ring
    have h2 : Finset.univ.card = Fintype.card β := Finset.card_univ
    calc 0 ≤ (∑ x : β, (g x)^2) - (∑ x : β, 2 * g x * avg g) + Finset.univ.card * (avg g)^2 := h_nonneg
        _ = (∑ x : β, (g x)^2) - 2 * avg g * (∑ x : β, g x) + Fintype.card β * (avg g)^2 := by
          rw [h1, h2]
  -- Divide both sides by card β and conclude
  have h_div : ((∑ x : β, (g x)^2) / Fintype.card β) ≥ 2 * avg g * ((∑ x : β, g x) / Fintype.card β) - (avg g)^2 := by
    have h_card_pos : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have : 0 ≤ ((∑ x : β, (g x)^2) - 2 * avg g * (∑ x : β, g x) + Fintype.card β * (avg g)^2) / Fintype.card β :=
      div_nonneg h_nonneg' (le_of_lt h_card_pos)
    calc ((∑ x : β, (g x)^2) / Fintype.card β)
        = ((∑ x : β, (g x)^2) - 2 * avg g * (∑ x : β, g x) + Fintype.card β * (avg g)^2) / Fintype.card β
            + 2 * avg g * ((∑ x : β, g x) / Fintype.card β) - (avg g)^2 := by field_simp; ring
      _ ≥ 0 + 2 * avg g * ((∑ x : β, g x) / Fintype.card β) - (avg g)^2 := by linarith
      _ = 2 * avg g * ((∑ x : β, g x) / Fintype.card β) - (avg g)^2 := by ring
  have : (∑ x, g x) / (Fintype.card β : ℝ) = avg g := by simp [avg_def]
  calc avg (fun x => (g x)^2)
      = (∑ x, (g x)^2) / Fintype.card β := by simp [avg_def]
    _ ≥ 2 * avg g * ((∑ x, g x) / Fintype.card β) - (avg g)^2 := h_div
    _ = 2 * avg g * (avg g) - (avg g)^2 := by rw [this]
    _ = (avg g)^2 := by ring

omit [DecidableEq β] in
/-- Jensen for the **difference**: `E[(X-Y)^2] ≥ (E[X]-E[Y])^2`. -/
lemma avg_sq_diff_ge_sq_avg_diff (g h : β → ℝ) [Nonempty β] :
  avg (fun x => (g x - h x)^2) ≥ (avg g - avg h)^2 := by
  have := avg_sq_ge_sq_avg (fun x => g x - h x)
  simp only [avg_def] at this ⊢
  convert this using 2
  rw [Finset.sum_sub_distrib, sub_div]

end JensenSq
section RestrictMonotone

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
/-- If `φ i j ≥ 0` for all `i,j`, then restricting both indices to a finset `S`
can only decrease the double sum. -/
lemma sum₂_restrict_le_unrestrict_of_nonneg
  (S : Finset ι) (φ : ι → ι → ℝ)
  (hφ : ∀ i j : ι, 0 ≤ φ i j) :
  (∑ i ∈ S, ∑ j ∈ S, φ i j)
    ≤ (∑ i : ι, ∑ j : ι, φ i j) := by
  classical
  -- Use the fact that φ ≥ 0 means adding more terms increases the sum
  calc (∑ i ∈ S, ∑ j ∈ S, φ i j)
      ≤ ∑ i ∈ S, ∑ j : ι, φ i j := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => hφ i j)
    _ ≤ ∑ i : ι, ∑ j : ι, φ i j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_
        intro i _ _
        exact Finset.sum_nonneg (fun j _ => hφ i j)

end RestrictMonotone
section WeightedJensen

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- Weighted Jensen/Cauchy in `avg` form:
`avg (w·X^2) * avg w ≥ (avg (w·X))^2`, for `w ≥ 0`. -/
lemma avg_weighted_sq_mul_avg_w_ge_sq_avg_weighted
  (w X : β → ℝ) (hw : ∀ x, 0 ≤ w x) [Nonempty β] :
  avg (fun x => w x * (X x)^2) * avg w ≥ (avg (fun x => w x * X x))^2 := by
  classical
  -- Convert to sums and apply classical Cauchy–Schwarz on sequences `sqrt w * X` and `sqrt w * 1`.
  have card_ne : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  -- Let S1 = ∑ w X^2, S2 = ∑ w X, W = ∑ w. We want: (S1/card)*(W/card) ≥ (S2/card)^2.
  -- Equivalently: S1*W ≥ S2^2. This is Cauchy–Schwarz with `(√w X)` and `(√w)`.
  have cauchy :
    (∑ x, (Real.sqrt (w x) * X x) * (Real.sqrt (w x) * 1))^2
      ≤ (∑ x, (Real.sqrt (w x) * X x)^2) * (∑ x, (Real.sqrt (w x) * 1)^2) := by
    convert Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (w x) * X x) (fun x => Real.sqrt (w x) * 1) using 2
  -- Simplify each piece.
  have hS1 : ∑ x, (Real.sqrt (w x) * X x)^2 = ∑ x, w x * (X x)^2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have hW : ∑ x, (Real.sqrt (w x) * 1)^2 = ∑ x, w x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_one, Real.sq_sqrt (hw x)]
  have hS2 : ∑ x, (Real.sqrt (w x) * X x) * (Real.sqrt (w x) * 1) = ∑ x, w x * X x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_one, mul_assoc, mul_left_comm (Real.sqrt (w x))]
    rw [← pow_two, Real.sq_sqrt (hw x), mul_comm]
  -- Put them into CS:
  have h_cs : (∑ x, w x * X x)^2 ≤ (∑ x, w x * (X x)^2) * (∑ x, w x) := by
    rw [← hS1, ← hW, ← hS2]
    exact cauchy
  -- Divide both sides by card^2 to go back to `avg`.
  simp only [avg_def]
  calc ((∑ x, w x * (X x)^2) / Fintype.card β) * ((∑ x, w x) / Fintype.card β)
      = ((∑ x, w x * (X x)^2) * (∑ x, w x)) / (Fintype.card β * Fintype.card β) := by ring
    _ ≥ (∑ x, w x * X x)^2 / (Fintype.card β * Fintype.card β) := by
        exact div_le_div_of_nonneg_right h_cs (by positivity)
    _ = ((∑ x, w x * X x) / Fintype.card β)^2 := by rw [div_pow]; ring

omit [DecidableEq β] in
/-- Convenient corollary: if `avg w > 0`, then
`avg (w·X^2) ≥ (avg (w·X))^2 / avg w`. -/
lemma avg_weighted_sq_ge_sq_avg_weighted_div_avg_w
  (w X : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hW : 0 < avg w) [Nonempty β] :
  avg (fun x => w x * (X x)^2) ≥ (avg (fun x => w x * X x))^2 / (avg w) := by
  have h := avg_weighted_sq_mul_avg_w_ge_sq_avg_weighted w X hw
  -- h : avg (fun x => w x * (X x)^2) * avg w ≥ (avg (fun x => w x * X x))^2
  have : (avg (fun x => w x * X x))^2 / avg w ≤ avg (fun x => w x * (X x)^2) := by
    rw [div_le_iff₀ hW]
    exact h
  exact this

end WeightedJensen

namespace SliceInvariance

variable {n r : ℕ}
variable [DecidableEq (Fin n)]

/-- `avg_F aF(F,i) = ((n - r + 1)/n) * α i`.
The fiber average equals the probability that i ∉ F times α_i. -/
lemma fiber_avg_pick_eq_N_over_n
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) (i : Fin n) :
  let α : Fin n → ℝ := fun j => conditionalMean (indicator U) j
  let compF := fun F : Slice n (r-1) => (Finset.univ \ F.1)
  let aF : (Slice n (r-1)) → (Fin n → ℝ) :=
    fun F j => if j ∈ compF F ∧ fiberRank F j
                   < fiberCount hr U F
               then (1 : ℝ) else 0
  avg (fun F : Slice n (r-1) => aF F i)
  = ((n - r + 1 : ℝ) / (n : ℝ)) * α i := by
  classical
  intro α compF aF

  -- Unfold `avg` as a uniform sum.
  have havg : avg (fun F : Slice n (r-1) => aF F i)
      = (∑ F : Slice n (r-1), aF F i) / (Fintype.card (Slice n (r-1)) : ℝ) := by
    simp [avg]

  -- The indicator aF F i equals 1 iff i ∉ F.1 and fiberMember hr F i _ ∈ U
  have haF_eq : ∀ F : Slice n (r-1), aF F i =
      if ∃ (hi : i ∉ F.1), fiberMember hr F i hi ∈ U then 1 else 0 := by
    intro F
    simp only [aF, compF, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hi : i ∈ F.1
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_and]
      have hchar := leftCompressed_threshold_characterization hr U hLC F i hi
      by_cases hmem : fiberMember hr F i hi ∈ U
      · simp only [hmem, exists_const]
        rw [hchar] at hmem
        simp [hmem]
      · simp only [hmem, exists_const, ↓reduceIte]
        have : ¬(fiberRank F i < fiberCount hr U F) := by
          intro h
          exact hmem (hchar.mpr h)
        simp [this]

  -- Reduce the sum to a cardinality count
  have hsum_to_card :
      (∑ F : Slice n (r-1), aF F i)
      = ((Finset.univ.filter
            (fun F : Slice n (r-1) =>
              ∃ (hi : i ∉ F.1), fiberMember hr F i hi ∈ U)).card : ℝ) := by
    conv_lhs => arg 2; ext F; rw [haF_eq F]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_one]

  -- Establish bijection between filtered fibers and slices in U containing i
  set A : Finset (Slice n (r-1)) := Finset.univ.filter
    (fun F => ∃ (hi : i ∉ F.1), fiberMember hr F i hi ∈ U)
  set B : Finset (Slice n r) := U.filter (fun S => i ∈ S.1)

  have hAB_card : A.card = B.card := by
    -- Bijection: F ↦ fiberMember hr F i _
    refine Finset.card_bij (fun F hF => ?_) (fun F hF => ?_) (fun F₁ hF₁ F₂ hF₂ h => ?_) (fun S hS => ?_)
    · -- Forward map
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hF
      -- Use Classical.choose to extract the witness
      exact fiberMember hr F i (Classical.choose hF)
    · -- Image is in B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hF ⊢
      exact ⟨Classical.choose_spec hF, Finset.mem_insert_self i F.1⟩
    · -- Injectivity
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hF₁ hF₂
      have heq_val : (fiberMember hr F₁ i (Classical.choose hF₁)).1 =
                     (fiberMember hr F₂ i (Classical.choose hF₂)).1 := congrArg Subtype.val h
      unfold fiberMember at heq_val
      simp only at heq_val
      have : F₁.1 = F₂.1 := by
        ext x
        by_cases hx : x = i
        · subst hx
          constructor <;> intro hx <;> [exact absurd hx (Classical.choose hF₁); exact absurd hx (Classical.choose hF₂)]
        · have h_insert : insert i (F₁.1 : Finset (Fin n)) = insert i (F₂.1 : Finset (Fin n)) := heq_val
          have : x ∈ insert i F₁.1 ↔ x ∈ insert i F₂.1 := by rw [h_insert]
          simp only [Finset.mem_insert, hx, false_or] at this
          exact this
      exact Subtype.ext this
    · -- Surjectivity
      simp only [Finset.mem_filter, B, A] at hS ⊢
      have ⟨hS_U, hi_mem⟩ := hS
      let F : Slice n (r-1) := ⟨S.1.erase i, by
        rw [Finset.card_erase_of_mem hi_mem, S.2]⟩
      use F
      refine ⟨⟨Finset.mem_univ F, ?_⟩, ?_⟩
      · use (by simp [F] : i ∉ F.1)
        convert hS_U using 1
        apply Subtype.ext
        unfold fiberMember F
        simp only
        exact Finset.insert_erase hi_mem
      · apply Subtype.ext
        unfold fiberMember F
        simp only
        exact Finset.insert_erase hi_mem

  -- Now express B.card in terms of α i
  have hB_card_eq_alpha : (B.card : ℝ) = α i * ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ) := by
    -- α i is defined as the conditional mean
    have hα : α i = avg (fun S : Slice n r => if i ∈ S.1 then indicator U S else 0) / ((r : ℝ) / (n : ℝ)) := by
      unfold α conditionalMean
      have h_denom_ne : (r : ℝ) / (n : ℝ) ≠ 0 := by
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
        exact div_ne_zero hr_pos.ne' hn_pos.ne'
      simp [h_denom_ne]

    have h_avg_eq : avg (fun S : Slice n r => if i ∈ S.1 then indicator U S else 0) =
        (B.card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
      unfold avg indicator B
      have h_sum : (Finset.univ : Finset (Slice n r)).sum (fun S => if i ∈ S.1 then (if S ∈ U then (1:ℝ) else 0) else 0)
          = (U.filter (fun S => i ∈ S.1)).card := by
        have h1 : (∑ S : Slice n r, if i ∈ S.1 then (if S ∈ U then (1:ℝ) else 0) else 0) =
                  ∑ S ∈ (Finset.univ.filter (fun S : Slice n r => i ∈ S.1 ∧ S ∈ U)), (1:ℝ) := by
          have h_eq : (∑ S : Slice n r, if i ∈ S.1 then (if S ∈ U then (1:ℝ) else 0) else 0) =
                      (∑ S : Slice n r, if i ∈ S.1 ∧ S ∈ U then (1:ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            by_cases hi : i ∈ S.1 <;> by_cases hU : S ∈ U <;> simp [*, and_true, and_false]
          rw [h_eq, ← Finset.sum_filter]
        rw [h1]
        have h2 : (Finset.univ.filter (fun S : Slice n r => i ∈ S.1 ∧ S ∈ U)) =
                  U.filter (fun S => i ∈ S.1) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [h2]
        simp [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h_sum]

    rw [hα, h_avg_eq]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
    have hcard_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      norm_cast
      rw [Fintype.card_finset_len]; simp [Fintype.card_fin]
      exact Nat.choose_pos (Nat.le_of_lt hrn)
    field_simp [hr_pos.ne', hn_pos.ne', hcard_pos.ne']

  -- Main calculation
  calc avg (fun F : Slice n (r-1) => aF F i)
      = (∑ F : Slice n (r-1), aF F i) / (Fintype.card (Slice n (r-1)) : ℝ) := havg
    _ = (A.card : ℝ) / (Fintype.card (Slice n (r-1)) : ℝ) := by
        rw [hsum_to_card]
    _ = (B.card : ℝ) / (Fintype.card (Slice n (r-1)) : ℝ) := by
        rw [hAB_card]
    _ = (α i * ((r : ℝ) / (n : ℝ)) * (Fintype.card (Slice n r) : ℝ)) / (Fintype.card (Slice n (r-1)) : ℝ) := by
        rw [hB_card_eq_alpha]
    _ = α i * ((r : ℝ) / (n : ℝ)) * ((Fintype.card (Slice n r) : ℝ) / (Fintype.card (Slice n (r-1)) : ℝ)) := by
        ring
    _ = α i * ((r : ℝ) / (n : ℝ)) * (((n - r + 1) : ℝ) / (r : ℝ)) := by
        -- Use C(n,r) / C(n,r-1) = (n-r+1) / r
        have h_card_r : Fintype.card (Slice n r) = Nat.choose n r := by
          rw [Fintype.card_finset_len]; simp [Fintype.card_fin]
        have h_card_r1 : Fintype.card (Slice n (r-1)) = Nat.choose n (r-1) := by
          rw [Fintype.card_finset_len]; simp [Fintype.card_fin]
        rw [h_card_r, h_card_r1]
        -- Prove: α i * (r/n) * (C(n,r) / C(n,r-1)) = α i * (r/n) * (r / (n-r+1))
        have hr_le_n : r ≤ n := Nat.le_of_lt hrn
        have h_choose_r_pos : 0 < Nat.choose n r := Nat.choose_pos hr_le_n
        have h_choose_r1_pos : 0 < Nat.choose n (r-1) := Nat.choose_pos (by omega)
        have h_nr1_pos : 0 < n - r + 1 := by omega
        have h_nat := choose_mul_eq_choose_pred_mul_sub n r hr hr_le_n
        have hr_pos_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
        have h_nr1_pos_real : (0 : ℝ) < (n - r + 1 : ℕ) := Nat.cast_pos.mpr h_nr1_pos
        have h_choose_r_pos_real : (0 : ℝ) < n.choose r := Nat.cast_pos.mpr h_choose_r_pos
        have h_choose_r1_pos_real : (0 : ℝ) < n.choose (r-1) := Nat.cast_pos.mpr h_choose_r1_pos
        -- From h_nat: (n.choose r) * r = (n.choose (r-1)) * (n-r+1)
        -- We derive: (n.choose r) / (n.choose (r-1)) = (n-r+1) / r
        have h_real : (n.choose r : ℝ) * (r : ℝ) = (n.choose (r - 1) : ℝ) * ((n - r + 1 : ℕ) : ℝ) := by
          exact_mod_cast h_nat
        -- From h_real, derive: (n.choose r) / (n.choose (r-1)) = (n-r+1) / r
        have h_div : (n.choose r : ℝ) / (n.choose (r-1) : ℝ) = ((n - r + 1 : ℕ) : ℝ) / (r : ℝ) := by
          have hr_ne : (r : ℝ) ≠ 0 := hr_pos_real.ne'
          have hc_ne : (n.choose (r - 1) : ℝ) ≠ 0 := h_choose_r1_pos_real.ne'
          field_simp [hr_ne, hc_ne]
          exact h_real
        -- Now show that ↑(n - r + 1) = ↑n - ↑r + 1
        have h_cast : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
          have hr_le : r ≤ n := Nat.le_of_lt hrn
          have h_eq : n - r + 1 = (n - r) + 1 := rfl
          rw [h_eq, Nat.cast_add, Nat.cast_sub hr_le]
          ring
        rw [h_div, h_cast]
    _ = ((n : ℝ) - (r : ℝ) + 1) / (n : ℝ) * α i := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrn)
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        field_simp [hn_pos.ne', hr_pos.ne']

/-- If all summands are nonnegative, restricting both indices to `comp` can only decrease the sum. -/
lemma sum₂_restrict_le_unrestrict_of_nonneg
  {ι : Type*} [DecidableEq ι] [Fintype ι]
  (comp : Finset ι) (φ : ι → ι → ℝ)
  (hφ : ∀ i j, 0 ≤ φ i j) :
  (∑ i ∈ comp, ∑ j ∈ comp, φ i j) ≤ (∑ i, ∑ j, φ i j) := by
  have h_filter : ∀ i, (∑ j ∈ comp, φ i j) ≤ (∑ j, φ i j) := by
    intro i
    calc (∑ j ∈ comp, φ i j)
        ≤ ∑ j ∈ comp, φ i j + ∑ j ∈ (Finset.univ \ comp), φ i j := by
          have : 0 ≤ ∑ j ∈ (Finset.univ \ comp), φ i j := by
            apply Finset.sum_nonneg
            intro j _
            exact hφ i j
          linarith
      _ = ∑ j, φ i j := by
          rw [← Finset.sum_union]
          · congr 1
            ext j
            simp
          · exact Finset.disjoint_sdiff
  calc (∑ i ∈ comp, ∑ j ∈ comp, φ i j)
      ≤ ∑ i ∈ comp, ∑ j, φ i j := by
        apply Finset.sum_le_sum
        intro i _
        exact h_filter i
    _ ≤ ∑ i, ∑ j, φ i j := by
        calc (∑ i ∈ comp, ∑ j, φ i j)
            ≤ ∑ i ∈ comp, ∑ j, φ i j + ∑ i ∈ (Finset.univ \ comp), ∑ j, φ i j := by
              have : 0 ≤ ∑ i ∈ (Finset.univ \ comp), ∑ j, φ i j := by
                apply Finset.sum_nonneg
                intro i _
                apply Finset.sum_nonneg
                intro j _
                exact hφ i j
              linarith
          _ = ∑ i, ∑ j, φ i j := by
              rw [← Finset.sum_union]
              · congr 1
                ext i
                simp
              · exact Finset.disjoint_sdiff

/-- Weighted Jensen/Cauchy in `avg` form:
`avg (w·X^2) * avg w ≥ (avg (w·X))^2`, for `w ≥ 0`. -/
lemma avg_weighted_sq_mul_avg_w_ge_sq_avg_weighted
  {β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
  (w X : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
  avg (fun x => w x * (X x)^2) * avg w ≥ (avg (fun x => w x * X x))^2 := by
  -- Expand `avg` as sums divided by card β
  have hN_card_pos : 0 < Fintype.card β := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr hN_card_pos
  unfold avg
  rw [div_mul_div_comm, div_pow]
  -- Goal: (∑ w x * x² · ∑ w) / card² ≥ (∑ w x * x)² / card²
  rw [ge_iff_le]
  have h_denom_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  -- First normalize the right side denominator
  have h_eq_denom : (Fintype.card β : ℝ) * (Fintype.card β : ℝ) = (Fintype.card β : ℝ) ^ 2 := by ring
  rw [← h_eq_denom]
  -- Now we have same denominators on both sides
  have h_denom_pos' : (0 : ℝ) < (Fintype.card β : ℝ) * (Fintype.card β : ℝ) := by
    rw [h_eq_denom]; exact h_denom_pos
  -- a/c ≤ b/c iff a ≤ b for c > 0
  have : ∀ a b c : ℝ, 0 < c → (a / c ≤ b / c ↔ a ≤ b) := fun a b c hc => by
    rw [div_le_div_iff₀ hc hc]
    constructor
    · intro h
      calc a = a * c / c := by rw [mul_div_cancel_right₀ _ (ne_of_gt hc)]
        _ ≤ b * c / c := div_le_div_of_nonneg_right h (le_of_lt hc)
        _ = b := by rw [mul_div_cancel_right₀ _ (ne_of_gt hc)]
    · intro h
      exact mul_le_mul_of_nonneg_right h (le_of_lt hc)
  rw [this _ _ _ h_denom_pos']
  -- Goal: (∑ w x * x)² ≤ (∑ w x * x²) * (∑ w)
  -- Use Cauchy-Schwarz: set f = √w, g = √w · X
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * X x)
  -- Simplify: (∑ √w * √w * X)² ≤ (∑ w) * (∑ (√w * X)²)
  -- which becomes: (∑ w * X)² ≤ (∑ w) * (∑ w * X²)
  have h_simp : (∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * X i)) = ∑ x, w x * X x := by
    congr 1
    ext x
    have : Real.sqrt (w x) * (Real.sqrt (w x) * X x) = Real.sqrt (w x) * Real.sqrt (w x) * X x := by ring
    rw [this]
    have h_sq : Real.sqrt (w x) * Real.sqrt (w x) = Real.sqrt (w x) ^ 2 := by ring
    rw [h_sq, Real.sq_sqrt (hw x)]
  have h_simp2 : (∑ x, (Real.sqrt (w x) * X x) ^ 2) = ∑ x, w x * X x ^ 2 := by
    congr 1
    ext x
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have h_simp3 : ∑ x, Real.sqrt (w x) ^ 2 = ∑ x, w x := by
    congr 1
    ext x
    exact Real.sq_sqrt (hw x)
  rw [h_simp, h_simp2, h_simp3] at cs
  calc (∑ x, w x * X x) ^ 2
      ≤ (∑ x, w x) * ∑ x, w x * X x ^ 2 := cs
    _ = (∑ x, w x * X x ^ 2) * Finset.univ.sum w := by ring

/-- For random `F : Slice n (r-1)`, the probability both `i,j` lie in the fiber complement
is `((n - r + 1)(n - r)) / (n (n - 1))`. -/
lemma avg_pair_in_comp
  {n r : ℕ} (hr : 0 < r) (hrn : r < n) (i j : Fin n) (hij : i ≠ j) :
  let compF := fun F : Slice n (r - 1) => (Finset.univ \ F.1)
  avg (fun F : Slice n (r - 1) => if i ∈ compF F ∧ j ∈ compF F then (1 : ℝ) else 0)
  = ((n - r + 1 : ℝ) * (n - r : ℝ)) / ((n : ℝ) * ((n - 1) : ℝ)) := by
  intro compF
  -- Simplify membership in complement
  have mem_comp : ∀ F : Slice n (r - 1), i ∈ compF F ↔ i ∉ F.1 := by
    intro F
    simp only [compF, Finset.mem_sdiff, Finset.mem_univ, true_and]
  -- Rewrite the condition using this
  have equiv : ∀ F : Slice n (r - 1),
      (if i ∈ compF F ∧ j ∈ compF F then (1 : ℝ) else 0) =
      (if i ∉ F.1 ∧ j ∉ F.1 then (1 : ℝ) else 0) := by
    intro F
    have : (i ∈ compF F ∧ j ∈ compF F) ↔ (i ∉ F.1 ∧ j ∉ F.1) := by
      have mem_comp_j : j ∈ compF F ↔ j ∉ F.1 := by
        simp only [compF, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hi, hj⟩
        exact ⟨(mem_comp F).mp hi, mem_comp_j.mp hj⟩
      · intro ⟨hi, hj⟩
        exact ⟨(mem_comp F).mpr hi, mem_comp_j.mpr hj⟩
    by_cases h : i ∈ compF F ∧ j ∈ compF F
    · simp [h, this.mp h]
    · simp [h, mt this.mpr h]
  conv_lhs =>
    arg 1
    ext F
    rw [equiv F]
  unfold avg
  -- Convert sum to counting
  have sum_eq : (∑ F : Slice n (r - 1), if i ∉ F.1 ∧ j ∉ F.1 then (1 : ℝ) else 0) =
      (Finset.univ.filter (fun F : Slice n (r - 1) => i ∉ F.1 ∧ j ∉ F.1)).card := by
    rw [← Finset.sum_boole]
  rw [sum_eq]
  -- The number of (r-1)-slices avoiding both i and j is C(n-2, r-1)
  have hr1_le : r - 1 ≤ n - 2 := by omega
  have count_both_out : (Finset.univ.filter (fun F : Slice n (r - 1) => i ∉ F.1 ∧ j ∉ F.1)).card =
      Nat.choose (n - 2) (r - 1) := by
    -- Slices avoiding i and j correspond to (r-1)-subsets of the (n-2) elements other than i,j
    have h1 : n ≥ 2 := by omega
    -- Use bijection: slices not containing i,j ↔ subsets of size r-1 from n-2 elements
    have bij_card : ∃ (f : {F : Slice n (r - 1) // i ∉ F.1 ∧ j ∉ F.1} →
        {S : Finset (Fin n) // S.card = r - 1 ∧ ∀ x ∈ S, x ≠ i ∧ x ≠ j}), Function.Bijective f := by
      use fun F => ⟨F.1.1, F.1.2, fun x hx => by
        have : x ∈ F.1.1 := hx
        have hi := F.2.1
        have hj := F.2.2
        constructor
        · intro rfl
          exact hi this
        · intro rfl
          exact hj this⟩
      constructor
      · intro F1 F2 h
        simp at h
        ext a
        rw [h]
      · intro S
        have hS_sub : S.1 ⊆ Finset.univ := Finset.subset_univ _
        use ⟨⟨S.1, S.2.1⟩, by
          constructor
          · intro hi
            have := S.2.2 i hi
            exact this.1 rfl
          · intro hj
            have := S.2.2 j hj
            exact this.2 rfl⟩
    obtain ⟨f, hf_bij⟩ := bij_card
    have card1 : (Finset.univ.filter (fun F : Slice n (r - 1) => i ∉ F.1 ∧ j ∉ F.1)).card =
        Fintype.card {F : Slice n (r - 1) // i ∉ F.1 ∧ j ∉ F.1} := by
      rw [Fintype.card_subtype]
    rw [card1, Fintype.card_of_bijective hf_bij]
    -- Count subsets of size r-1 avoiding i,j
    have card2 : Fintype.card {S : Finset (Fin n) // S.card = r - 1 ∧ ∀ x ∈ S, x ≠ i ∧ x ≠ j} =
        Nat.choose (n - 2) (r - 1) := by
      -- This requires showing bijection with C(n-2, r-1)
      -- The n-2 elements are those in Fin n \ {i, j}
      classical
      have h_sub : ∀ S : Finset (Fin n), (∀ x ∈ S, x ≠ i ∧ x ≠ j) → S ⊆ Finset.univ.filter (fun x => x ≠ i ∧ x ≠ j) := by
        intro S hS x hx
        simp [hS x hx]
      -- The set Finset.univ.filter (fun x => x ≠ i ∧ x ≠ j) has cardinality n - 2
      have card_base : (Finset.univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j)).card = n - 2 := by
        -- Show that the complement is {i, j}
        have h_compl : (Finset.univ : Finset (Fin n)) \ (Finset.univ.filter (fun x => x ≠ i ∧ x ≠ j)) = {i, j} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_insert, Finset.mem_singleton, not_and_or, not_not]
        have h_sub : (Finset.univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j)) ⊆ Finset.univ := Finset.filter_subset _ _
        have this := Finset.card_sdiff_of_subset h_sub
        rw [h_compl] at this
        have h_i_not_mem_j : i ∉ ({j} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact hij
        have h_card_ij : ({i, j} : Finset (Fin n)).card = 2 := by
          rw [Finset.card_insert_of_notMem h_i_not_mem_j, Finset.card_singleton]
        rw [h_card_ij] at this
        have h_univ_card : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
        rw [h_univ_card] at this
        omega
      -- Use standard choose counting for subsets
      have : Fintype.card {S : Finset (Fin n) // S.card = r - 1 ∧ ∀ x ∈ S, x ≠ i ∧ x ≠ j} =
          ((Finset.univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j)).powersetCard (r - 1)).card := by
        -- Establish bijection via membership
        have bij : ∀ S : Finset (Fin n), (S.card = r - 1 ∧ ∀ x ∈ S, x ≠ i ∧ x ≠ j) ↔
            S ∈ (Finset.univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j)).powersetCard (r - 1) := by
          intro S
          rw [Finset.mem_powersetCard]
          constructor
          · intro ⟨hcard, havoid⟩
            constructor
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact havoid x hx
            · exact hcard
          · intro ⟨hsub, hcard⟩
            constructor
            · exact hcard
            · intro x hx
              have := hsub hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
        -- Use bijection between subtype and powerset
        rw [Fintype.card_subtype]
        congr 1
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hcard, hall⟩
          constructor
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hall x hx
          · exact hcard
        · intro ⟨hsub, hcard⟩
          constructor
          · exact hcard
          · intro x hx
            have : x ∈ (Finset.univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j)) := hsub hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
      rw [this, Finset.card_powersetCard, card_base]
    exact card2
  rw [count_both_out, Slice.card]
  -- Now simplify: C(n-2, r-1) / C(n, r-1) = (n-r+1)(n-r) / (n(n-1))
  have hr1_le_n : r - 1 ≤ n := by omega
  have hr1_le_n2 : r - 1 ≤ n - 2 := by omega
  have hn_pos_nat : 0 < n := Nat.zero_lt_of_lt hrn
  have hn1_pos_nat : 0 < n - 1 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by
      have : 1 < n := by omega
      exact Nat.one_lt_cast.mpr this
    linarith
  have h_choose_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) := by
    exact Nat.cast_pos.mpr (Nat.choose_pos hr1_le_n)
  -- C(n-2, r-1) / C(n, r-1) = (n-r+1)(n-r) / (n(n-1))
  -- This is a standard binomial coefficient identity
  have key : ((n - 2).choose (r - 1) : ℝ) / (n.choose (r - 1) : ℝ) =
      ((n - r + 1) * (n - r) : ℕ) / ((n * (n - 1)) : ℕ) := by
    -- Prove using factorial representations
    --  C(n-2,r-1) = (n-2)! / ((r-1)! * (n-r-1)!)
    --  C(n,r-1) = n! / ((r-1)! * (n-r+1)!)
    -- Their ratio simplifies to (n-r+1)(n-r) / (n(n-1))
    have h1 := Nat.choose_mul_factorial_mul_factorial hr1_le_n2
    have h2 := Nat.choose_mul_factorial_mul_factorial hr1_le_n
    have eq1 : n - 2 - (r - 1) = n - r - 1 := by omega
    have eq2 : n - (r - 1) = n - r + 1 := by omega
    rw [eq1] at h1
    rw [eq2] at h2
    -- h1: C(n-2, r-1) * (r-1)! * (n-r-1)! = (n-2)!
    -- h2: C(n, r-1) * (r-1)! * (n-r+1)! = n!
    -- Express factorials: n! = n*(n-1)*(n-2)!, (n-r+1)! = (n-r+1)*(n-r)*(n-r-1)!
    have hn_fact : Nat.factorial n = n * Nat.factorial (n - 1) := by
      have : n = n - 1 + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ]
      rw [← this]
    have hn1_fact : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
      have : n - 1 = n - 2 + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ]
      rw [← this]
    have hnr1_fact : Nat.factorial (n - r + 1) = (n - r + 1) * Nat.factorial (n - r) := by
      have : n - r + 1 = (n - r) + 1 := by ring
      conv_lhs => rw [this]
      rw [Nat.factorial_succ]
    have hnr_fact : Nat.factorial (n - r) = (n - r) * Nat.factorial (n - r - 1) := by
      have : n - r = (n - r - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ]
      rw [← this]
    rw [hn_fact, hn1_fact, hnr1_fact, hnr_fact] at h2
    -- Now h2: C(n,r-1) * (r-1)! * (n-r+1) * (n-r) * (n-r-1)! = n * (n-1) * (n-2)!
    -- From h1 and h2, derive the ratio identity
    -- From h1: C(n-2,r-1) = (n-2)! / ((r-1)! * (n-r-1)!)
    -- From h2: C(n,r-1) * (n-r+1) * (n-r) = n * (n-1) * (n-2)! / ((r-1)! * (n-r-1)!)
    -- So: C(n,r-1) * (n-r+1) * (n-r) = n * (n-1) * C(n-2,r-1)
    -- Therefore: C(n-2,r-1) / C(n,r-1) = (n-r+1) * (n-r) / (n * (n-1))
    have key_nat : (n - 2).choose (r - 1) * (n * (n - 1)) = n.choose (r - 1) * ((n - r + 1) * (n - r)) := by
      -- From h2: C(n,r-1) * (r-1)! * (n-r+1) * (n-r) * (n-r-1)! = n * (n-1) * (n-2)!
      -- From h1: C(n-2,r-1) * (r-1)! * (n-r-1)! = (n-2)!
      -- Multiply h1 by n * (n-1): C(n-2,r-1) * (r-1)! * (n-r-1)! * n * (n-1) = (n-2)! * n * (n-1)
      -- From h2: C(n,r-1) * (r-1)! * (n-r+1) * (n-r) * (n-r-1)! = n * (n-1) * (n-2)!
      -- So: C(n-2,r-1) * (r-1)! * (n-r-1)! * n * (n-1) = C(n,r-1) * (r-1)! * (n-r+1) * (n-r) * (n-r-1)!
      -- Cancel (r-1)! * (n-r-1)!:
      have r1_pos := Nat.factorial_pos (r - 1)
      have nr1_pos := Nat.factorial_pos (n - r - 1)
      have prod_pos := Nat.mul_pos r1_pos nr1_pos
      have h1_mul := Nat.mul_left_cancel prod_pos (by
        calc (r - 1).factorial * (n - r - 1).factorial * ((n - 2).choose (r - 1) * (n * (n - 1)))
          = ((n - 2).choose (r - 1) * (r - 1).factorial * (n - r - 1).factorial) * (n * (n - 1)) := by ring
          _ = (n - 2).factorial * (n * (n - 1)) := by rw [h1]
          _ = n * (n - 1) * (n - 2).factorial := by ring
          _ = n * ((n - 1) * (n - 2).factorial) := by ring
          _ = n.choose (r - 1) * (r - 1).factorial * ((n - r + 1) * ((n - r) * (n - r - 1).factorial)) := by rw [← h2]
          _ = n.choose (r - 1) * (r - 1).factorial * (n - r + 1) * (n - r) * (n - r - 1).factorial := by ring
          _ = (r - 1).factorial * (n - r - 1).factorial * (n.choose (r - 1) * ((n - r + 1) * (n - r))) := by ring)
      exact h1_mul
    -- From key_nat, derive the division identity using field_simp
    have hn_mul_pos : 0 < n * (n - 1) := Nat.mul_pos hn_pos_nat hn1_pos_nat
    have hchoose_pos : 0 < n.choose (r - 1) := Nat.choose_pos hr1_le_n
    field_simp [ne_of_gt hchoose_pos, ne_of_gt hn_mul_pos]
    exact_mod_cast key_nat
  -- Now use key to convert to the target form
  rw [key]
  -- Convert cast of products to products of casts using norm_cast
  have hr_le : r ≤ n := Nat.le_of_lt hrn
  have h1_le : 1 ≤ n := Nat.one_le_of_lt hrn
  -- Use norm_cast to handle all the cast conversions automatically
  norm_cast

/-!
Small helper: within a finite set `S` of size `N` with a `0/1` labeling having exactly `T` ones,
the number of unordered pairs {i,j} with opposite labels is `T*(N-T)`. Equivalently,
the sum over `i<j` of `(a i - a j)^2` (with `a : S → {0,1} ⊆ ℝ`) equals `T*(N-T)`.
-/

/-- Counting pairs split by a `0/1` labeling: sum over unordered pairs of the squared difference. -/
lemma pairsSplit_sum_sq [LinearOrder α]
    (S : Finset α) [DecidableEq α]
    (a : α → ℝ) (h01 : ∀ x ∈ S, a x = 0 ∨ a x = 1)
    (T : ℕ) (hT : ((∑ x ∈ S, a x) : ℝ) = T) :
  (∑ x ∈ S, ∑ y ∈ S, if x < y then (a x - a y)^2 else 0)
  = (T : ℝ) * ((S.card - T : ℕ) : ℝ) := by
  classical
  -- Expand `(a x - a y)^2` knowing each `a _ ∈ {0,1}`: it’s `1` iff labels differ, else `0`.
  have lab_diff :
    ∀ {x y}, x ∈ S → y ∈ S → x < y →
      (a x - a y)^2 = if a x = a y then 0 else 1 := by
    intro x y hx hy hxy
    rcases h01 x hx with hx0 | hx1
    · rcases h01 y hy with hy0 | hy1
      · -- both 0
        simp [hx0, hy0]
      · -- 0 vs 1
        simp [hx0, hy1]
    · rcases h01 y hy with hy0 | hy1
      · -- 1 vs 0
        simp [hx1, hy0]
      · -- both 1
        simp [hx1, hy1]

  -- Let `S1` be the set of ones, `S0` the set of zeros.
  let S1 : Finset α := S.filter (fun x => a x = 1)
  let S0 : Finset α := S.filter (fun x => a x = 0)
  have disj : Disjoint S1 S0 := by
    classical
    refine Finset.disjoint_left.2 ?_
    intro x hx1 hx0
    simp [S1, S0] at hx1 hx0
    rcases hx1 with ⟨hxS, hx1⟩
    rcases hx0 with ⟨_, hx0⟩
    rw [hx1] at hx0
    norm_num at hx0
  have cover : S = S1 ∪ S0 := by
    classical
    ext x
    simp [S1, S0, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases h01 x hx with hx0 | hx1
      · right; exact ⟨hx, hx0⟩
      · left; exact ⟨hx, hx1⟩
    · intro h
      cases h with
      | inl h => exact h.1
      | inr h => exact h.1

  -- Counts of S1 and S0:
  have hTnat : (∑ x ∈ S, a x) = (T : ℝ) := by simpa using hT
  have hS1_card :
      (S1.card : ℝ) = (∑ x ∈ S, a x) := by
    classical
    -- since a x ∈ {0,1}, the sum equals the count of ones
    have : (∑ x ∈ S, a x) = ∑ x ∈ S, (if a x = 1 then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rcases h01 x hx with hx0 | hx1
      · simp [hx0]
      · simp [hx1]
    rw [this]
    have : (∑ x ∈ S, if a x = 1 then (1:ℝ) else 0) = (S.filter (fun x => a x = 1)).card := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [this]

  have hS0_card :
      (S0.card : ℝ) = (S.card : ℝ) - (T : ℝ) := by
    -- S is the disjoint union S1 ∪ S0, so S.card = S1.card + S0.card
    have h_card_nat : S0.card = S.card - S1.card := by
      -- From cover: S = S1 ∪ S0 and disj: Disjoint S1 S0
      have h_union : S.card = S1.card + S0.card := by
        calc S.card
            = (S1 ∪ S0).card := by rw [← cover]
          _ = S1.card + S0.card := Finset.card_union_of_disjoint disj
      -- Therefore S0.card = S.card - S1.card
      omega
    -- Cast to reals
    have h_card_real : (S0.card : ℝ) = (S.card : ℝ) - (S1.card : ℝ) := by
      have : (S.card : ℝ) = (S1.card : ℝ) + (S0.card : ℝ) := by
        calc (S.card : ℝ)
            = (S1 ∪ S0).card := by rw [← cover]
          _ = ((S1.card + S0.card) : ℕ) := by rw [Finset.card_union_of_disjoint disj]
          _ = (S1.card : ℝ) + (S0.card : ℝ) := by norm_cast
      linarith
    -- Substitute S1.card = T using hS1_card and hTnat
    calc (S0.card : ℝ)
        = (S.card : ℝ) - (S1.card : ℝ) := h_card_real
      _ = (S.card : ℝ) - (∑ x ∈ S, a x) := by rw [← hS1_card]
      _ = (S.card : ℝ) - (T : ℝ) := by rw [hTnat]

  -- Now count the pairs with different labels: exactly S1.card * S0.card unordered pairs.
  have main :
    (∑ x ∈ S, ∑ y ∈ S, if x < y then (a x - a y)^2 else 0)
      = (S1.card : ℝ) * (S0.card : ℝ) := by
    classical
    -- Each unordered pair contributes 1 iff labels differ; that is exactly cross pairs S1×S0.
    -- We can count by splitting S into S1 ⊎ S0 and summing.
    have : (∑ x ∈ S, ∑ y ∈ S, if x < y then
               if a x = a y then 0 else 1 else 0)
           = (S1.card : ℝ) * (S0.card : ℝ) := by
      -- Each unordered pair {x,y} with x∈S1, y∈S0 contributes exactly once.
      -- This is a combinatorial counting argument:
      -- - Pairs within S1 or within S0 have equal labels, contributing 0
      -- - Pairs with one from S1 and one from S0 have different labels, contributing 1
      -- - There are S1.card * S0.card such unordered pairs
      rw [cover]
      -- The sum over S1 ∪ S0 can be split
      rw [Finset.sum_union disj]
      -- Split each inner sum over S1 ∪ S0
      simp only [Finset.sum_union disj]
      -- Distribute the sums
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Now we have 4 double sums: S1×S1, S1×S0, S0×S1, S0×S0

      -- S1×S1 contributes 0 (equal labels)
      have s1s1_zero : (∑ x ∈ S1, ∑ y ∈ S1, if x < y then if a x = a y then (0:ℝ) else 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte]
          have ax1 : a x = 1 := by simp [S1] at hx; exact hx.2
          have ay1 : a y = 1 := by simp [S1] at hy; exact hy.2
          simp [ax1, ay1]
        · simp [hxy]

      -- S0×S0 contributes 0 (equal labels)
      have s0s0_zero : (∑ x ∈ S0, ∑ y ∈ S0, if x < y then if a x = a y then (0:ℝ) else 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte]
          have ax0 : a x = 0 := by simp [S0] at hx; exact hx.2
          have ay0 : a y = 0 := by simp [S0] at hy; exact hy.2
          simp [ax0, ay0]
        · simp [hxy]

      -- S1×S0 cross-pairs: count those with x < y
      have s1s0_count : (∑ x ∈ S1, ∑ y ∈ S0, if x < y then if a x = a y then (0:ℝ) else 1 else 0) =
          ((Finset.filter (fun (p : α × α) => p.1 ∈ S1 ∧ p.2 ∈ S0 ∧ p.1 < p.2) (S1 ×ˢ S0)).card : ℝ) := by
        calc (∑ x ∈ S1, ∑ y ∈ S0, if x < y then if a x = a y then (0:ℝ) else 1 else 0)
            = (∑ x ∈ S1 ×ˢ S0, if x.1 < x.2 then if a x.1 = a x.2 then (0:ℝ) else 1 else 0) := by
                rw [← Finset.sum_product']
          _ = (∑ x ∈ S1 ×ˢ S0, if x.1 < x.2 then (1:ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro p hp
                by_cases hlt : p.1 < p.2
                · simp only [hlt, ↓reduceIte]
                  simp [Finset.mem_product] at hp
                  have ap1 : a p.1 = 1 := by simp [S1] at hp; exact hp.1.2
                  have ap0 : a p.2 = 0 := by simp [S0] at hp; exact hp.2.2
                  simp [ap1, ap0]
                · simp [hlt]
          _ = ((Finset.filter (fun p => p.1 < p.2) (S1 ×ˢ S0)).card : ℝ) := by
                rw [← Finset.sum_filter]
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((Finset.filter (fun (p : α × α) => p.1 ∈ S1 ∧ p.2 ∈ S0 ∧ p.1 < p.2) (S1 ×ˢ S0)).card : ℝ) := by
                congr 1
                congr 1
                ext p
                simp only [Finset.mem_filter, Finset.mem_product]
                tauto

      -- S0×S1 cross-pairs: count those with x < y
      have s0s1_count : (∑ x ∈ S0, ∑ y ∈ S1, if x < y then if a x = a y then (0:ℝ) else 1 else 0) =
          ((Finset.filter (fun (p : α × α) => p.1 ∈ S0 ∧ p.2 ∈ S1 ∧ p.1 < p.2) (S0 ×ˢ S1)).card : ℝ) := by
        calc (∑ x ∈ S0, ∑ y ∈ S1, if x < y then if a x = a y then (0:ℝ) else 1 else 0)
            = (∑ x ∈ S0 ×ˢ S1, if x.1 < x.2 then if a x.1 = a x.2 then (0:ℝ) else 1 else 0) := by
                rw [← Finset.sum_product']
          _ = (∑ x ∈ S0 ×ˢ S1, if x.1 < x.2 then (1:ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro p hp
                by_cases hlt : p.1 < p.2
                · simp only [hlt, ↓reduceIte]
                  simp [Finset.mem_product] at hp
                  have ap0 : a p.1 = 0 := by simp [S0] at hp; exact hp.1.2
                  have ap1 : a p.2 = 1 := by simp [S1] at hp; exact hp.2.2
                  simp [ap0, ap1]
                · simp [hlt]
          _ = ((Finset.filter (fun p => p.1 < p.2) (S0 ×ˢ S1)).card : ℝ) := by
                rw [← Finset.sum_filter]
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((Finset.filter (fun (p : α × α) => p.1 ∈ S0 ∧ p.2 ∈ S1 ∧ p.1 < p.2) (S0 ×ˢ S1)).card : ℝ) := by
                congr 1
                congr 1
                ext p
                simp only [Finset.mem_filter, Finset.mem_product]
                tauto

      -- Total is s1s0_count + s0s1_count (since the other two are 0)
      -- The goal is ((S1×S1 + S1×S0) + (S0×S1 + S0×S0)) = S1.card * S0.card
      calc ((∑ x ∈ S1, ∑ y ∈ S1, if x < y then if a x = a y then (0:ℝ) else 1 else 0) +
            ∑ x ∈ S1, ∑ y ∈ S0, if x < y then if a x = a y then (0:ℝ) else 1 else 0) +
           ((∑ x ∈ S0, ∑ y ∈ S1, if x < y then if a x = a y then (0:ℝ) else 1 else 0) +
            ∑ x ∈ S0, ∑ y ∈ S0, if x < y then if a x = a y then (0:ℝ) else 1 else 0)
          = (0 + ↑(Finset.filter (fun (p : α × α) => p.1 ∈ S1 ∧ p.2 ∈ S0 ∧ p.1 < p.2) (S1 ×ˢ S0)).card) +
            (↑(Finset.filter (fun (p : α × α) => p.1 ∈ S0 ∧ p.2 ∈ S1 ∧ p.1 < p.2) (S0 ×ˢ S1)).card + 0) := by
              rw [s1s1_zero, s0s0_zero, s1s0_count, s0s1_count]
        _ = (S1.card : ℝ) * (S0.card : ℝ) := by
              -- The key insight: unordered pairs from S1 × S0 total to S1.card * S0.card
              -- We count them by summing over both (S1 first, S0 second with <) and (S0 first, S1 second with <)
              -- Since S1 and S0 are disjoint, for each pair (a,b) ∈ S1×S0, exactly one of a<b or b<a holds
              -- So the two filters partition all cross-pairs, giving S1.card * S0.card total

              -- Simplify the LHS
              ring_nf

              -- Show the two filter sets are disjoint
              have filt_disj : Disjoint
                (Finset.filter (fun (p : α × α) => p.1 ∈ S1 ∧ p.2 ∈ S0 ∧ p.1 < p.2) (S1 ×ˢ S0))
                (Finset.filter (fun (p : α × α) => p.1 ∈ S0 ∧ p.2 ∈ S1 ∧ p.1 < p.2) (S0 ×ˢ S1)) := by
                apply Finset.disjoint_left.mpr
                intro p hp1 hp2
                simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
                -- p.1 ∈ S1 from hp1 and p.1 ∈ S0 from hp2, contradicting disjointness
                exact Finset.disjoint_left.mp disj hp1.2.1 hp2.2.1

              -- The union of the two filters equals all pairs from S1×S0 union S0×S1 where first < second
              -- But actually, we need to show their cards sum to S1.card * S0.card

              -- Use a different approach: establish a bijection
              -- Map each (a,b) ∈ S1 × S0 to (a,b) if a<b (in filt1) or (b,a) if b<a (in filt2)

              have bij_count : ((Finset.filter (fun (p : α × α) => p.1 < p.2) (S1 ×ˢ S0)).card : ℝ) +
                               ((Finset.filter (fun (p : α × α) => p.1 < p.2) (S0 ×ˢ S1)).card : ℝ) =
                               ((S1 ×ˢ S0).card : ℝ) := by
                -- Every pair in S1 × S0 either has first < second or second < first (not equal by disjointness)
                -- Let F1 = filter(S1 × S0, <) and F2_inv = filter(S1 × S0, >)
                -- Then |F1| + |F2_inv| = |S1 × S0|
                -- But F2_inv swaps to F2 = filter(S0 × S1, <) via bijection (a,b) ↦ (b,a)

                let F1 := Finset.filter (fun (p : α × α) => p.1 < p.2) (S1 ×ˢ S0)
                let F1_comp := Finset.filter (fun (p : α × α) => ¬(p.1 < p.2)) (S1 ×ˢ S0)
                let F2 := Finset.filter (fun (p : α × α) => p.1 < p.2) (S0 ×ˢ S1)

                -- F1 and F1_comp partition S1 × S0
                have partition : F1.card + F1_comp.card = (S1 ×ˢ S0).card := by
                  have : F1 ∪ F1_comp = S1 ×ˢ S0 := by
                    ext p
                    simp only [F1, F1_comp, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
                    tauto
                  have disj_F : Disjoint F1 F1_comp := by
                    apply Finset.disjoint_filter.mpr
                    intro p _ h1 h2
                    exact h2 h1
                  calc F1.card + F1_comp.card
                      = (F1 ∪ F1_comp).card := (Finset.card_union_of_disjoint disj_F).symm
                    _ = (S1 ×ˢ S0).card := by rw [this]

                -- In F1_comp, all pairs satisfy p.2 < p.1 (since p.1 ≠ p.2 by disjointness)
                have F1_comp_gt : F1_comp = Finset.filter (fun (p : α × α) => p.2 < p.1) (S1 ×ˢ S0) := by
                  ext p
                  simp only [F1_comp, Finset.mem_filter, Finset.mem_product]
                  constructor
                  · intro ⟨hp, hnlt⟩
                    constructor
                    · exact hp
                    · -- p ∈ S1 × S0 means p.1 ∈ S1, p.2 ∈ S0
                      -- Since S1 ∩ S0 = ∅, we have p.1 ≠ p.2
                      have ne : p.1 ≠ p.2 := by
                        intro heq
                        obtain ⟨hp1, hp2⟩ := hp
                        rw [← heq] at hp2
                        exact Finset.disjoint_left.mp disj hp1 hp2
                      -- Since p.1 ≠ p.2 and ¬(p.1 < p.2), we have p.2 < p.1
                      obtain hlt | heq | hgt := lt_trichotomy p.1 p.2
                      · exact absurd hlt hnlt
                      · exact absurd heq ne
                      · exact hgt
                  · intro ⟨hp, hgt⟩
                    exact ⟨hp, fun hlt => absurd (lt_trans hlt hgt) (lt_irrefl _)⟩

                -- F1_comp swaps bijectively to F2
                have swap_bij : F1_comp.card = F2.card := by
                  rw [F1_comp_gt]
                  -- Use Finset.card_bij with swap map (a,b) ↦ (b,a)
                  apply Finset.card_bij (fun (p : α × α) (hp : p ∈ Finset.filter (fun p => p.2 < p.1) (S1 ×ˢ S0)) => (p.2, p.1))
                  · -- (p.2, p.1) ∈ F2
                    intro p hp
                    simp only [F2, Finset.mem_filter, Finset.mem_product] at hp ⊢
                    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
                  · -- Injectivity
                    intro p1 hp1 p2 hp2 heq
                    simp only [Prod.mk.injEq] at heq
                    ext <;> [exact heq.2; exact heq.1]
                  · -- Surjectivity
                    intro q hq
                    refine ⟨(q.2, q.1), ?_, ?_⟩
                    · simp only [F2, Finset.mem_filter, Finset.mem_product] at hq ⊢
                      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
                    · rfl

                -- Conclude
                calc ((F1.card : ℝ) + (F2.card : ℝ))
                    = (F1.card : ℝ) + (F1_comp.card : ℝ) := by rw [← swap_bij]
                  _ = (F1.card + F1_comp.card : ℕ) := by norm_cast
                  _ = ((S1 ×ˢ S0).card : ℕ) := by rw [partition]
                  _ = ((S1 ×ˢ S0).card : ℝ) := by norm_cast

              have eq_filt : (Finset.filter (fun (p : α × α) => p.1 ∈ S1 ∧ p.2 ∈ S0 ∧ p.1 < p.2) (S1 ×ˢ S0)) =
                             (Finset.filter (fun (p : α × α) => p.1 < p.2) (S1 ×ˢ S0)) := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_product]
                tauto

              have eq_filt2 : (Finset.filter (fun (p : α × α) => p.1 ∈ S0 ∧ p.2 ∈ S1 ∧ p.1 < p.2) (S0 ×ˢ S1)) =
                              (Finset.filter (fun (p : α × α) => p.1 < p.2) (S0 ×ˢ S1)) := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_product]
                tauto

              rw [eq_filt, eq_filt2] at *
              rw [bij_count]
              have : (S1 ×ˢ S0).card = S1.card * S0.card := Finset.card_product _ _
              rw [this]
              norm_cast
    -- Replace `(a x - a y)^2` by the {equal,different} indicator already established.
    refine (Finset.sum_congr rfl ?_).trans this
    intro x hx
    refine Finset.sum_congr rfl ?_
    intro y hy
    by_cases hlt : x < y
    · simp [hlt, lab_diff hx hy hlt]
    · simp [hlt]

  -- Substitute the counts:
  have : (S1.card : ℝ) * (S0.card : ℝ)
        = (T : ℝ) * ((S.card - T : ℕ) : ℝ) := by
    have hS1 : (S1.card : ℝ) = T := by simpa [hTnat] using hS1_card
    have hS0 : (S0.card : ℝ) = (S.card : ℝ) - T := by simpa using hS0_card
    -- Show `((S.card - T : ℕ) : ℝ) = (S.card : ℝ) - T`
    -- This requires T ≤ S.card, which holds since T is the sum of 0/1 values over S
    have h_le : T ≤ S.card := by
      -- T = ∑ a x where each a x ≤ 1, so T ≤ card S
      have h_sum_le : (∑ x ∈ S, a x) ≤ (S.card : ℝ) := by
        calc (∑ x ∈ S, a x)
            ≤ ∑ x ∈ S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rcases h01 x hx with h0 | h1
              · simp [h0]
              · simp [h1]
          _ = S.card := by simp [Finset.sum_const, nsmul_eq_mul]
      calc T
          = ⌊(T : ℝ)⌋₊ := by simp [Nat.floor_natCast]
        _ = ⌊∑ x ∈ S, a x⌋₊ := by rw [← hT]
        _ ≤ ⌊(S.card : ℝ)⌋₊ := Nat.floor_mono h_sum_le
        _ = S.card := by simp
    have h_cast : ((S.card - T : ℕ) : ℝ) = (S.card : ℝ) - T := by
      exact Nat.cast_sub h_le
    rw [hS1, hS0, h_cast]

  simpa [this] using main

/-- Fiberwise profile identity (energy-level slice invariance). -/
lemma sliceInvariance_energy_fiberwise
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) :
  let N : ℕ := n - r + 1
  energy (indicator U)
    =
  (1 : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
    * avg (fun F : Slice n (r - 1) =>
      -- On this fiber, define the 0/1 profile on the N complement points:
      let T := fiberCount hr U F
      let comp : Finset (Fin n) := (Finset.univ \ F.1)
      let a : Fin n → ℝ := fun i =>
        if i ∈ comp ∧ fiberRank F i < T then (1 : ℝ) else (0 : ℝ)
      (∑ i ∈ comp, ∑ j ∈ comp, if i < j then (a i - a j)^2 else 0)) := by
  classical
  intro N
  -- From the energy-threshold identity proven earlier:
  --   E = avg_F [ T(F)*(N - T(F)) / (N(N-1)) ].
  have hE := energy_threshold_identity hr (U:=U) (N:=N) (hN:=rfl)
  -- It suffices to show the fiber integrand matches `T(N-T)` via the pairs-split lemma.
  -- We need to prove that the two formulas for the fiber integrand are equal
  suffices h_integrand : ∀ F : Slice n (r - 1),
      let T := fiberCount hr U F
      let comp : Finset (Fin n) := (Finset.univ \ F.1)
      let a : Fin n → ℝ := fun i =>
        if i ∈ comp ∧ fiberRank F i < T then (1 : ℝ) else 0
      (∑ i ∈ comp, ∑ j ∈ comp, if i < j then (a i - a j)^2 else 0) =
      (T : ℝ) * ((N : ℝ) - (T : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ))
    by
      have hN_pos : N ≥ 1 := by
        simp only [N]
        omega
      have hN_sub : N - 1 > 0 := by
        simp only [N]
        omega
      rw [hE hrn]
      simp only [avg]
      congr 2
      · rw [Nat.cast_sub hN_pos]
        norm_num
      · apply Finset.sum_congr rfl
        intro F _
        simp only [h_integrand F]
        have : (N - 1 : ℝ) ≠ 0 := by
          norm_cast
          omega
        field_simp [this]
  -- Prove h_integrand
  intro F
  -- Fiber data.
  set T := fiberCount hr U F with hT
  set comp : Finset (Fin n) := (Finset.univ \ F.1) with hcomp
  set a : Fin n → ℝ := fun i =>
        if i ∈ comp ∧ fiberRank F i < T then (1 : ℝ) else (0 : ℝ) with ha
  -- `a` is 0/1 on `comp`, and the number of ones is exactly `T`.
  have h01 : ∀ i ∈ comp, a i = 0 ∨ a i = 1 := by
    intro i hi
    simp only [ha, hi, true_and]
    split <;> simp
  have ones_count :
      ((∑ i ∈ comp, a i) : ℝ) = (T : ℝ) := by
    -- Exactly the `T` elements below the threshold are marked 1.
    -- This is the definition of `fiberCount` for a left-compressed fiber.
    classical
    -- First show the sum equals the count of elements with fiberRank < T
    have sum_eq_card : (∑ i ∈ comp, a i) = (comp.filter (fun i => fiberRank F i < T)).card := by
      -- Rewrite sum using the indicator property
      have h_indicator : ∀ i ∈ comp, a i = if fiberRank F i < T then (1 : ℝ) else 0 := by
        intro i hi
        simp only [ha, hi, true_and]
      rw [Finset.sum_congr rfl h_indicator]
      -- Now sum of 0/1 indicator equals card of filter
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

    -- Now we need to show that the filtered set has cardinality T
    -- This follows from the definition of fiberCount and the threshold characterization
    have card_eq_T : (comp.filter (fun i => fiberRank F i < T)).card = T := by
      -- By definition, T = fiberCount is the count of x ∉ F with fiberMember hr F x ∈ U
      -- By leftCompressed_threshold_characterization, fiberMember hr F x ∈ U ↔ fiberRank F x < T
      -- Therefore, the number of x with fiberRank F x < T equals T by definition

      -- The filtered set equals the set defining the threshold
      rw [hT]

      -- We need to show:
      -- (comp.filter (λ i => fiberRank F i < T)).card =
      -- ((comp).attach.filter (λ x => fiberMember hr F x.1 _ ∈ U)).card

      -- Use the threshold characterization to relate the two predicates
      have h_filter_eq : comp.filter (fun i => fiberRank F i < T) =
          comp.filter (fun i => ∃ (hi : i ∉ F.1), fiberMember hr F i hi ∈ U) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · intro ⟨hi_comp, hrank⟩
          have hi_not_F : i ∉ F.1 := by
            simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi_comp
            exact hi_comp
          constructor
          · exact hi_comp
          · use hi_not_F
            rw [leftCompressed_threshold_characterization hr U hLC F i hi_not_F]
            exact hrank
        · intro ⟨hi_comp, ⟨hi_not_F, hmem⟩⟩
          constructor
          · exact hi_comp
          · rw [← leftCompressed_threshold_characterization hr U hLC F i hi_not_F]
            exact hmem

      rw [h_filter_eq]

      -- Now relate comp.filter to comp.attach.filter by standard Finset bijection
      have h_attach_card : (comp.filter (fun i =>
          ∃ (hi : i ∉ F.1), fiberMember hr F i hi ∈ U)).card =
          (comp.attach.filter (fun x =>
            ∃ (hx : x.1 ∉ F.1), fiberMember hr F x.1 hx ∈ U)).card := by
        -- Use Finset.card_bij to establish bijection
        refine Finset.card_bij (fun i hi => ⟨i, ?_⟩) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun b hb => ?_)
        · -- i ∈ comp from the filter condition
          simp only [Finset.mem_filter] at hi
          exact hi.1
        · -- Show ⟨i, _⟩ is in the filtered attach
          simp only [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_attach _ _, hi.2⟩
        · -- Injectivity: from ⟨i₁, _⟩ = ⟨i₂, _⟩ we get i₁ = i₂
          exact Subtype.mk.inj h
        · -- Surjectivity
          obtain ⟨b_val, hb_comp⟩ := b
          simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb
          refine ⟨b_val, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨hb_comp, hb⟩
          · rfl

      rw [h_attach_card]

      -- Simplify the exists: since x.1 ∈ comp means x.1 ∉ F.1, the exists is redundant
      have h_exists_simp : (comp.attach.filter (fun (x : {x // x ∈ comp}) =>
            ∃ (hx : x.1 ∉ F.1), fiberMember hr F x.1 hx ∈ U)) =
          (comp.attach.filter (fun (x : {x // x ∈ comp}) =>
            let hx : x.1 ∉ F.1 := by
              have : x.1 ∈ comp := x.2
              simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
              exact this
            fiberMember hr F x.1 hx ∈ U)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · intro ⟨hx_proof, hmem⟩
          let hx : x.1 ∉ F.1 := by
            have : x.1 ∈ comp := x.2
            simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
            exact this
          -- fiberMember is proof-irrelevant in its membership proof
          convert hmem
        · intro hmem
          have hx : x.1 ∉ F.1 := by
            have : x.1 ∈ comp := x.2
            simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
            exact this
          use hx

      rw [h_exists_simp]

      -- This matches the definition of fiberCount after unfolding
      -- The key insight: comp = Finset.univ \ F = fiberChoices F by definition
      -- So comp.attach.filter ≅ (fiberChoices F).attach.filter up to proof irrelevance

      -- We'll show this directly using rfl after simplification
      have comp_def_eq : comp = fiberChoices F := by
        simp only [fiberChoices, hcomp]
        ext
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]

      -- The filtered attach has the same cardinality as fiberCount
      -- by comp = fiberChoices F and proof irrelevance
      calc (comp.attach.filter (fun (x : {x // x ∈ comp}) =>
              let hx : x.1 ∉ F.1 := by
                have : x.1 ∈ comp := x.2
                simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                exact this
              fiberMember hr F x.1 hx ∈ U)).card
        _ = ((fiberChoices F).attach.filter (fun x =>
              fiberMemberOfChoice hr F x ∈ U)).card := by
          -- Use comp = fiberChoices F and proof irrelevance
          -- The key is that both predicates are equal by proof irrelevance
          -- First show LHS equals a version using mem_fiberChoices
          have : (comp.attach.filter (fun (x : {x // x ∈ comp}) =>
                    let hx : x.1 ∉ F.1 := by
                      have : x.1 ∈ comp := x.2
                      simp only [hcomp, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
                      exact this
                    fiberMember hr F x.1 hx ∈ U)).card =
                 (comp.attach.filter (fun (x : {x // x ∈ comp}) =>
                    fiberMember hr F x.1 (mem_fiberChoices.1 (comp_def_eq ▸ x.2)) ∈ U)).card := by
            congr 1
          rw [this]
          -- Now substitute comp = fiberChoices F
          -- Use a bijection since comp.attach and (fiberChoices F).attach have different types
          refine Finset.card_bij (fun x hx => ⟨x.1, ?_⟩) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun y hy => ?_)
          · -- Show x.1 ∈ fiberChoices F using comp_def_eq
            exact comp_def_eq ▸ x.2
          · -- Show the mapped element is in the filtered (fiberChoices F).attach
            simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx ⊢
            simpa [fiberMemberOfChoice] using hx
          · -- Injectivity: from ⟨x₁.1, _⟩ = ⟨x₂.1, _⟩ get x₁ = x₂
            have : x₁.1 = x₂.1 := Subtype.mk.inj h
            exact Subtype.ext this
          · -- Surjectivity: for each y in filtered (fiberChoices F).attach, find preimage
            refine ⟨⟨y.1, ?_⟩, ?_, ?_⟩
            · -- Show y.1 ∈ comp
              rw [comp_def_eq]
              exact y.2
            · -- Show it's in the filtered comp.attach
              simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hy ⊢
              simpa [fiberMemberOfChoice] using hy
            · -- Show they're equal
              rfl

    rw [sum_eq_card, card_eq_T]

  -- Apply the pairs-split lemma on `comp` with labeling `a` and T ones.
  have fiber_eq :
    (∑ i ∈ comp, ∑ j ∈ comp, if i < j then (a i - a j)^2 else 0)
      = (T : ℝ) * ((comp.card - T : ℕ) : ℝ) := by
    exact pairsSplit_sum_sq (S:=comp) (a:=a) (h01:=h01) (T:=T) (hT:=ones_count)

  -- `comp.card = N` on each fiber, by definition `N := n - r + 1`.
  have comp_card : comp.card = N := by
    -- The complement of an (r-1)-subset inside `n` has size `n - (r-1) = n - r + 1 = N`.
    classical
    have h_F_card : F.1.card = r - 1 := F.property
    have h_univ_card : (Finset.univ : Finset (Fin n)).card = n := by simp
    have h_subset : F.1 ⊆ Finset.univ := Finset.subset_univ _
    calc comp.card
        = (Finset.univ : Finset (Fin n)).card - F.1.card := by
          rw [hcomp]
          exact Finset.card_sdiff_of_subset h_subset
      _ = n - (r - 1) := by rw [h_univ_card, h_F_card]
      _ = n - r + 1 := by
          have : 0 < r := hr
          omega
      _ = N := rfl
  -- Replace `(comp.card - T)` by `(N - T)`.
  -- We need to show the sum equals T * (N - T) / (N * (N-1)) * (N * (N-1))
  -- We have fiber_eq: sum = T * (comp.card - T)
  -- We have comp_card: comp.card = N
  -- So sum = T * (N - T), and the RHS simplifies to T * (N - T) after canceling
  calc (∑ i ∈ comp, ∑ j ∈ comp, if i < j then (a i - a j)^2 else 0)
      = (T : ℝ) * ((comp.card - T : ℕ) : ℝ) := fiber_eq
    _ = (T : ℝ) * ((N - T : ℕ) : ℝ) := by rw [comp_card]
    _ = (T : ℝ) * ((N : ℝ) - (T : ℝ)) := by
        have hT_le : T ≤ N := by
          rw [← comp_card]
          -- fiberCount ≤ card of fiberChoices, and fiberChoices = comp
          have : fiberChoices F = comp := by
            ext x
            simp only [fiberChoices, hcomp, Finset.mem_filter, Finset.mem_sdiff,
                       Finset.mem_univ, true_and]
          rw [← this]
          exact fiberCount_le hr U F
        rw [Nat.cast_sub hT_le]
    _ = (T : ℝ) * ((N : ℝ) - (T : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
        have hN_pos : (N : ℝ) ≠ 0 := by norm_cast
        have hN_sub : ((N - 1 : ℕ) : ℝ) ≠ 0 := by norm_cast; omega
        field_simp [hN_pos, hN_sub]

/-- The set of pairs `(S,i)` with `S : Slice n r` and `i ∈ S.1`. -/
def slicePairs_r (n r : ℕ) : Type :=
  Σ (S : Slice n r), {i : Fin n // i ∈ S.1}

/-- The set of pairs `(F,p)` with `F : Slice n (r-1)` and `p ∉ F.1`. -/
def slicePairs_rminus (n r : ℕ) : Type :=
  Σ (F : Slice n (r - 1)), {p : Fin n // p ∉ F.1}

instance : Fintype (slicePairs_r n r) := by
  classical
  change Fintype (Σ (S : Slice n r), {i : Fin n // i ∈ S.1})
  exact Sigma.instFintype

instance : Fintype (slicePairs_rminus n r) := by
  classical
  change Fintype (Σ (F : Slice n (r - 1)), {p : Fin n // p ∉ F.1})
  exact Sigma.instFintype

namespace slicePairs

omit [DecidableEq (Fin n)] in
lemma card_slicePairs_r :
  Fintype.card (slicePairs_r n r) = r * Fintype.card (Slice n r) := by
  classical
  -- `card Σ S, {i // i ∈ S.1} = ∑_S card {i // i ∈ S.1} = ∑_S S.1.card = r * |Ω_r|`
  have : Fintype.card (slicePairs_r n r)
      = ∑ S : Slice n r, Fintype.card {i : Fin n // i ∈ S.1} := by
    change Fintype.card (Σ (S : Slice n r), {i : Fin n // i ∈ S.1})
        = ∑ S : Slice n r, Fintype.card {i : Fin n // i ∈ S.1}
    rw [Fintype.card_sigma]
  have h_sub : ∀ S : Slice n r, Fintype.card {i : Fin n // i ∈ S.1} = S.1.card := by
    intro S
    exact Fintype.card_coe S.1
  calc
    Fintype.card (slicePairs_r n r)
        = ∑ S : Slice n r, Fintype.card {i : Fin n // i ∈ S.1} := this
    _ = ∑ S : Slice n r, S.1.card := by
          refine Finset.sum_congr rfl ?_
          intro S _; simp [h_sub S]
    _ = ∑ _S : Slice n r, r := by
          refine Finset.sum_congr rfl ?_
          intro S _; simp [S.2]  -- `S.2 : S.1.card = r`
    _ = r * Fintype.card (Slice n r) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [mul_comm]

lemma card_slicePairs_rminus (hr : 0 < r) (hrn : r ≤ n) :
  Fintype.card (slicePairs_rminus n r) = (n - r + 1) * Fintype.card (Slice n (r - 1)) := by
  classical
  -- `card Σ F, {p // p ∉ F.1} = ∑_F card {p // p ∉ F.1} = ∑_F (n - (r-1))`
  have : Fintype.card (slicePairs_rminus n r)
      = ∑ F : Slice n (r - 1), Fintype.card {p : Fin n // p ∉ F.1} := by
    change Fintype.card (Σ (F : Slice n (r - 1)), {p : Fin n // p ∉ F.1})
        = ∑ F : Slice n (r - 1), Fintype.card {p : Fin n // p ∉ F.1}
    rw [Fintype.card_sigma]
  have h_sub : ∀ F : Slice n (r - 1), Fintype.card {p : Fin n // p ∉ F.1}
      = (Finset.univ \ F.1).card := by
    intro F
    have h : {p : Fin n // p ∉ F.1} ≃ ((Finset.univ \ F.1) : Finset (Fin n)) := by
      refine { toFun := fun p => ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, p.2⟩⟩,
               invFun := fun p => ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩,
               left_inv := fun _ => by simp,
               right_inv := fun _ => by simp }
    rw [Fintype.card_congr h, Fintype.card_coe]
  have h_card_comp : ∀ F : Slice n (r - 1), (Finset.univ \ F.1).card = n - (r - 1) := by
    intro F
    have h_sub : F.1 ⊆ Finset.univ := Finset.subset_univ F.1
    have h_eq : (Finset.univ \ F.1).card + F.1.card = Finset.card (Finset.univ : Finset (Fin n)) :=
      Finset.card_sdiff_add_card_eq_card h_sub
    have h_univ : Finset.card (Finset.univ : Finset (Fin n)) = n := by simp
    have h_card : F.1.card = r - 1 := F.2
    omega
  calc
    Fintype.card (slicePairs_rminus n r)
        = ∑ F : Slice n (r - 1), Fintype.card {p : Fin n // p ∉ F.1} := this
    _ = ∑ F : Slice n (r - 1), (Finset.univ \ F.1).card := by
          refine Finset.sum_congr rfl ?_
          intro F _; simp [h_sub F]
    _ = ∑ _F : Slice n (r - 1), (n - (r - 1)) := by
          refine Finset.sum_congr rfl ?_
          intro F _; simp [h_card_comp F]
    _ = (n - r + 1) * Fintype.card (Slice n (r - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          -- Rewrite n - (r - 1) = n - r + 1 using hr : 0 < r and hrn : r ≤ n
          have h_arith : n - (r - 1) = n - r + 1 := by
            have h1 : r - 1 < r := Nat.sub_lt hr Nat.one_pos
            have h2 : r - 1 ≤ n := Nat.le_trans (Nat.le_of_lt h1) hrn
            omega
          simp [h_arith]
          ring

/-- The canonical bijection `(F,p) ↔ (S,i)` described in the text. -/
def equiv_pairs (n r : ℕ) (hr : 0 < r) :
  slicePairs_rminus n r ≃ slicePairs_r n r := by
  classical
  refine
  { toFun := fun ⟨F, ⟨p, hp⟩⟩ =>
      -- map (F,p) to (S:=F∪{p}, i:=p)
      let Sset := insert p F.1
      have hcard : Sset.card = r := by
        have hF : F.1.card = r - 1 := F.2
        rw [Finset.card_insert_of_notMem hp, hF]
        -- r - 1 + 1 = r using hr : 0 < r
        exact Nat.sub_add_cancel hr
      ⟨⟨Sset, hcard⟩, ⟨p, by simp [Sset]⟩⟩
    , invFun := fun ⟨S, ⟨i, hi⟩⟩ =>
      -- map (S,i) to (F:=S\{i}, p:=i)
      let Fset := Finset.erase S.1 i
      have hcard : Fset.card = r - 1 := by
        rw [Finset.card_erase_of_mem hi]
        have : S.1.card = r := S.2
        omega
      have hnot : i ∉ Fset := by simp [Fset]
      ⟨⟨Fset, hcard⟩, ⟨i, by simp [Fset]⟩⟩
    , left_inv := fun ⟨F, p, hp⟩ => by
        -- inverse round-trip: erase (insert …) = id
        refine Sigma.ext ?_ ?_
        · exact Subtype.ext (Finset.erase_insert hp)
        · dsimp only
          rw [Subtype.heq_iff_coe_eq]
          intro x
          simp [Finset.erase_insert hp]
    , right_inv := fun ⟨S, i, hi⟩ => by
        -- inverse round-trip: insert (erase …) = id
        refine Sigma.ext ?_ ?_
        · exact Subtype.ext (Finset.insert_erase hi)
        · dsimp only
          rw [Subtype.heq_iff_coe_eq]
          intro x
          simp [Finset.insert_erase hi] }

lemma slice_pair_count_identity_nat (hr : 0 < r) (hrn : r ≤ n) :
  r * Fintype.card (Slice n r)
    = (n - r + 1) * Fintype.card (Slice n (r - 1)) := by
  classical
  -- card(Σ S,i∈S) = card(Σ F,p∉F) by the equivalence, but each side
  -- also equals `r * |Ω_r|` and `(n-r+1) * |Ω_{r-1}|` respectively.
  have := Fintype.card_congr (equiv_pairs n r hr)
  -- evaluate both sides using the two `card_…` lemmas
  have lhs := card_slicePairs_r (n:=n) (r:=r)
  have rhs := card_slicePairs_rminus hr hrn
  -- combine:
  -- Fintype.card (slicePairs_r) = Fintype.card (slicePairs_rminus)
  -- but also equals the explicit expressions
  calc
    r * Fintype.card (Slice n r)
        = Fintype.card (slicePairs_r n r) := by simp [lhs]
    _ = Fintype.card (slicePairs_rminus n r) := by simp only [this.symm]
    _ = (n - r + 1) * Fintype.card (Slice n (r - 1)) := by simp [rhs]

/-- Real-number version of the pair–count identity. -/
lemma slice_pair_count_identity_real
  (hr : 0 < r) (hrn : r < n) :
  (r : ℝ) * (Fintype.card (Slice n r) : ℝ)
    = (n - r + 1 : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ) := by
  -- Just `Nat.cast` the previous identity
  have hr_le : r ≤ n := Nat.le_of_lt hrn
  have h := slice_pair_count_identity_nat hr hr_le
  calc (r : ℝ) * (Fintype.card (Slice n r) : ℝ)
      = ↑(r * Fintype.card (Slice n r)) := by norm_cast
    _ = ↑((n - r + 1) * Fintype.card (Slice n (r - 1))) := by rw [h]
    _ = ((n - r + 1) : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ) := by
        rw [Nat.cast_mul]
        congr 1
        rw [show n - r + 1 = (n - r) + 1 by rfl]
        rw [Nat.cast_add, Nat.cast_sub hr_le, Nat.cast_one]

end slicePairs
/-- **Double–count for fiber counts.**
`∑_F fiberCount(F) = r · |U|`. Equivalently, the number of pairs
`(F,p)` with `F∈Slice(n,r-1)`, `p∉F`, and `F∪{p}∈U` equals the number of pairs
`(S,i)` with `S∈U` and `i∈S`. -/
lemma sum_fiberCount_eq_r_cardU
  {n r : ℕ} (hr : 0 < r)
  (U : Finset (Slice n r)) :
  ∑ F : Slice n (r - 1), fiberCount hr U F = r * U.card := by
  classical
  -- Interpret the LHS as the cardinality of a sigma-type
  --   Σ F, {p : Fin n // p ∉ F.1 ∧ (⟨insert p F.1, …⟩ ∈ U)}
  -- which bijects with
  --   Σ S∈U, {i : Fin n // i ∈ S.1}.
  -- Each sigma cardinal collapses by `Fintype.card_sigma` and the fiber counts.

  -- Helper: construct Slice n r from F and p with explicit proof
  let mkSlice : (F : Slice n (r - 1)) → (p : Fin n) → p ∉ F.1 → Slice n r :=
    fun F p hp => ⟨insert p F.1, by
      have hF : F.1.card = r - 1 := F.2
      rw [Finset.card_insert_of_notMem hp, hF]
      omega⟩

  -- Re-express `fiberCount` as a cardinal of a subtype over the complement fiber
  -- We need to show the original definition equals a nested subtype form
  have fiber_as_card :
    ∀ F : Slice n (r - 1),
      (fiberCount hr U F : ℕ)
        = Fintype.card {p : {p : Fin n // p ∉ F.1} // mkSlice F p.1 p.2 ∈ U} := by
    intro F
    -- Key observation: fiberMember and mkSlice are the same construction
    -- Both insert p into F.1 to create a slice
    have fiberMember_eq_mkSlice : ∀ (p : Fin n) (hp : p ∉ F.1),
        fiberMember hr F p hp = mkSlice F p hp := by
      intro p hp
      -- Both are ⟨insert p F.1, proof⟩, so they're equal by Slice extensionality
      rfl

    -- Use this to show fiberCount equals the Fintype.card form
    unfold fiberCount
    -- The filtered finset's card equals the Fintype.card of the corresponding subtype
    -- Key: fiberChoices F is the finset of elements not in F.1
    -- and filtering by membership in U gives us the desired subtype
    simp_rw [fiberMember_eq_mkSlice]
    -- Now we have:  ((fiberChoices F).attach.filter (fun x => mkSlice F x.1 ... ∈ U)).card
    -- Goal: Fintype.card {p : {p : Fin n // p ∉ F.1} // mkSlice F p.1 p.2 ∈ U}

    -- Build an equivalence between the filtered attach and the nested subtype
    have h_equiv : ((fiberChoices F).attach.filter fun x => mkSlice F x.1 (fiberChoices_witness F x) ∈ U)
        ≃ {p : {p : Fin n // p ∉ F.1} // mkSlice F p.1 p.2 ∈ U} := by
      -- fiberChoices F is exactly {p : Fin n | p ∉ F.1}
      -- and fiberChoices_witness extracts the membership proof
      refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
      · intro ⟨x, hx⟩
        have hxmem : x.1 ∈ fiberChoices F := x.2
        have hxnotin : x.1 ∉ F.1 := fiberChoices_witness F x
        refine ⟨⟨x.1, hxnotin⟩, ?_⟩
        exact (Finset.mem_filter.mp hx).2
      · intro ⟨⟨p, hp⟩, hmem⟩
        refine ⟨⟨p, by simp [fiberChoices]; exact hp⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨by simp, hmem⟩
      · intro ⟨x, hx⟩; simp
      · intro ⟨⟨p, hp⟩, hmem⟩; simp
    rw [← Fintype.card_congr h_equiv, Fintype.card_coe]

  -- Count the sigma-type on the `F`-side
  have lhs_as_sigma :
    (∑ F : Slice n (r - 1), fiberCount hr U F)
    = Fintype.card
        (Σ F : Slice n (r - 1),
          {pp : {p : Fin n // p ∉ F.1} // mkSlice F pp.1 pp.2 ∈ U}) := by
    conv_lhs => arg 2; ext F; rw [fiber_as_card]
    rw [Fintype.card_sigma]

  -- Define the matching sigma-type on the `S`-side
  -- Use singly-nested structure (instead of doubly-nested)
  set LhsType :=
    {x : (Σ (F : Slice n (r - 1)), {p : Fin n // p ∉ F.1}) // mkSlice x.1 x.2.1 x.2.2 ∈ U} with hL

  -- Prove that LhsType is equivalent to the original nested structure
  have lhs_equiv : LhsType ≃
      (Σ F : Slice n (r - 1), {pp : {p : Fin n // p ∉ F.1} // mkSlice F pp.1 pp.2 ∈ U}) := by
    refine { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩,
             invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
             left_inv := fun x => rfl,
             right_inv := fun x => rfl }

  -- Derive Fintype instance for LhsType using the equivalence
  have : Fintype LhsType := Fintype.ofEquiv _ lhs_equiv.symm

  set RhsType :=
    (Σ S : {S : Slice n r // S ∈ U}, {i : Fin n // i ∈ S.1.1}) with hR

  -- Bijection between LHS and RHS types
  have e : LhsType ≃ RhsType := by
    classical
    -- Forward: ⟨⟨F, p_subtype⟩, hmem⟩ ↦ (F ∪ {p}, p)
    let f : LhsType → RhsType := fun x =>
      let F := x.1.1
      let p := x.1.2.1
      let hp := x.1.2.2
      let S := mkSlice F p hp
      ⟨⟨S, x.2⟩, ⟨p, by unfold mkSlice; exact Finset.mem_insert_self p F.1⟩⟩
    -- Backward: (S, i) ↦ ⟨⟨S \ {i}, i_subtype⟩, hmem⟩
    let g : RhsType → LhsType := fun ⟨S, i⟩ =>
      let F : Slice n (r-1) := ⟨S.1.1.erase i.1, by
        rw [Finset.card_erase_of_mem i.2, S.1.2]⟩
      have hnot : i.1 ∉ F.1 := by simp [F]
      have heq : mkSlice F i.1 hnot = S.1 := by
        apply Subtype.ext; unfold mkSlice; exact Finset.insert_erase i.2
      ⟨⟨F, ⟨i.1, hnot⟩⟩, by rw [heq]; exact S.2⟩
    refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
    · -- left_inv: g (f x) = x
      intro x
      simp only [f, g, mkSlice]
      -- Prove Subtype equality: underlying Sigma must be equal
      ext : 2
      · -- First: Sigma.fst = F
        exact Subtype.ext (Finset.erase_insert x.1.2.2)
      · -- Second: Sigma.snd = p_subtype (coordinate)
        rfl
    · -- right_inv: f (g x) = x
      intro ⟨S, i⟩
      simp only [f, g, mkSlice]
      refine Sigma.ext ?_ ?_
      · ext; simp [Finset.insert_erase i.2]
      · dsimp only; rw [Subtype.heq_iff_coe_eq]; intro x; simp [Finset.insert_erase i.2]

  -- Evaluate the `RhsType` cardinal in two steps:
  --   card Σ S∈U, {i // i∈S} = ∑_{S∈U} S.card = ∑_{S∈U} r = r * |U|.
  have rhs_card :
    Fintype.card RhsType = r * U.card := by
    classical
    -- but `Fintype.card {i // i∈S}` equals `r`
    have each_r :
      ∀ (S : {S : Slice n r // S ∈ U}),
        Fintype.card {i : Fin n // i ∈ S.1.1} = r := by
      intro S
      -- Fintype.card {i // i ∈ S.1.1} = S.1.1.card = r (since S : Slice n r)
      have : Fintype.card {i : Fin n // i ∈ S.1.1} = S.1.1.card := by
        have : {i : Fin n // i ∈ S.1.1} ≃ (S.1.1 : Finset (Fin n)) := {
          toFun := fun i => ⟨i.1, i.2⟩
          invFun := fun i => ⟨i.1, i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        rw [Fintype.card_congr this, Fintype.card_coe]
      rw [this, S.1.2]
    -- Now compute: `Fintype.card RhsType = ∑_{S∈U} card {i // i∈S} = ∑_{S∈U} r`
    -- using the sigma decomposition Fintype.card_sigma
    have h1 : Fintype.card RhsType = ∑ S : {S : Slice n r // S ∈ U}, Fintype.card {i : Fin n // i ∈ S.1.1} := by
      show Fintype.card (Σ S : {S : Slice n r // S ∈ U}, {i : Fin n // i ∈ S.1.1}) = _
      rw [Fintype.card_sigma]
    have h2 : Fintype.card RhsType = ∑ _ : {S : Slice n r // S ∈ U}, r := by
      simp only [h1, each_r]
    -- but the sigma over the subtype `{S // S∈U}` has cardinal `U.card`
    calc Fintype.card RhsType
        = ∑ _ : {S : Slice n r // S ∈ U}, r := h2
      _ = (Fintype.card {S : Slice n r // S ∈ U}) * r := Finset.sum_const _
      _ = U.card * r := by
          have hcardU : Fintype.card {S : Slice n r // S ∈ U} = U.card := by
            exact Fintype.card_coe (s := U)
          simp only [Slice, hcardU]
      _ = r * U.card := mul_comm _ _

  -- Conclude by equating the two sigma cardinals via the equivalences.
  calc
    ∑ F : Slice n (r - 1), fiberCount hr U F
        = Fintype.card (Σ F : Slice n (r - 1), {pp : {p : Fin n // p ∉ F.1} // mkSlice F pp.1 pp.2 ∈ U}) := lhs_as_sigma
    _ = Fintype.card LhsType := Fintype.card_congr lhs_equiv.symm
    _ = Fintype.card RhsType := Fintype.card_congr e
    _ = r * U.card := rhs_card
/-- On a left-compressed family, each `(r-1)`-fiber section is an initial segment
of the total order by the inserted element. Concretely:
if `p < q`, `p ∉ F`, and `F ∪ {q} ∈ U`, then `F ∪ {p} ∈ U`. -/
lemma leftCompressed_initial_segment_on_fiber
  {n r : ℕ} (hr : 0 < r)
  {U : Finset (Slice n r)} (hLC : Slice.LeftCompressed U)
  (F : Slice n (r - 1)) {p q : Fin n}
  (hp : p ∉ F.1) (hq : q ∉ F.1) (hpq : p < q)
  (hmem : (⟨insert q F.1,
             by
               have : F.1.card = r - 1 := F.2
               rw [Finset.card_insert_of_notMem hq, this]
               omega⟩ : Slice n r) ∈ U) :
  (⟨insert p F.1,
     by
       have : F.1.card = r - 1 := F.2
       rw [Finset.card_insert_of_notMem hp, this]
       omega⟩ : Slice n r) ∈ U := by
  classical
  -- Replace `q` by `p` in the set; by left-compression this keeps membership.
  -- The key is that shift p q hpq replaces q with p in any slice containing q but not p
  let Sq : Slice n r := ⟨insert q F.1, by have : F.1.card = r - 1 := F.2; rw [Finset.card_insert_of_notMem hq, this]; omega⟩
  suffices h : Slice.shift p q hpq Sq = ⟨insert p F.1, by have : F.1.card = r - 1 := F.2; rw [Finset.card_insert_of_notMem hp, this]; omega⟩ by
    rw [← h]
    exact hLC hpq hmem
  -- Prove the shift equality
  unfold Slice.shift
  classical
  have hq_in : q ∈ Sq.1 := Finset.mem_insert_self q F.1
  have hp_out : p ∉ Sq.1 := by
    intro hmem
    simp only [Sq, Finset.mem_insert] at hmem
    cases hmem with
    | inl h => omega  -- p = q contradicts p < q
    | inr h => exact hp h  -- p ∈ F contradicts hp
  have hcond : q ∈ Sq.1 ∧ p ∉ Sq.1 := ⟨hq_in, hp_out⟩
  rw [dite_eq_left hcond]
  apply Subtype.ext
  simp only []
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Sq]
  by_cases hxp : x = p
  · simp only [hxp, true_or]
  · simp only [hxp, false_or]
    by_cases hxq : x = q
    · simp only [hxq]
      constructor
      · intro; omega
      · intro hmem
        exfalso
        exact hq hmem
    · simp only [hxq, false_or]
      constructor
      · intro ⟨_, h⟩; exact h
      · intro h; exact ⟨hxq, h⟩


set_option maxHeartbeats 400000 in
/-- The fiber-averaged profile for a left-compressed family.
    For each coordinate i, this is the average (over fibers F not containing i)
    of the indicator that i's rank in the fiber complement is below the threshold. -/
noncomputable def fiberProfile {n r : ℕ} [DecidableEq (Fin n)] (hr : 0 < r)
    (U : Finset (Slice n r)) :
    Fin n → ℝ :=
  fun i => avg (fun F : Slice n (r - 1) =>
    if i ∈ (Finset.univ \ F.1)
       ∧ fiberRank F i < fiberCount hr U F
    then (1 : ℝ) else 0)

/-- Unfolding lemma for fiberProfile at a specific coordinate. -/
lemma fiberProfile_apply {n r : ℕ} [DecidableEq (Fin n)] (hr : 0 < r)
    (U : Finset (Slice n r)) (i : Fin n) :
    fiberProfile hr U i = avg (fun F : Slice n (r - 1) =>
      if i ∈ (Finset.univ \ F.1) ∧ fiberRank F i < fiberCount hr U F
      then (1 : ℝ) else 0) :=
  rfl

attribute [irreducible] fiberProfile

/-- The pairwise conditional fiber profile: for a pair (i,j), this is the fiber-averaged value
    of the indicator that i is in comp, j is in comp, and i meets the threshold condition.
    This is needed for the Jensen inequality because conditioning on "both i,j in comp" gives
    a different distribution than the marginal fiberProfile. -/
noncomputable def pairwiseFiberProfile {n r : ℕ} [DecidableEq (Fin n)] (hr : 0 < r)
    (U : Finset (Slice n r)) (i j : Fin n) : ℝ :=
  avg (fun F : Slice n (r - 1) =>
    let comp := Finset.univ \ F.1
    if i ∈ comp ∧ j ∈ comp ∧ fiberRank F i < fiberCount hr U F
    then (1 : ℝ) else 0)

/-- When you sum over a subset `s`, that's the same as summing over the universe with
    the membership test pushed into the summand. This is the *correct* replacement
    for the (false) statement equating to the unfiltered universe sum. -/
lemma sum_indicator_squared_diff_extend_filtered
  {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  (s : Finset α) (a : α → ℝ) :
  (∑ i ∈ s, ∑ j ∈ s, if i < j then (a i - a j)^2 else 0)
  =
  (∑ i : α, ∑ j : α,
    if (i ∈ s ∧ j ∈ s ∧ i < j) then (a i - a j)^2 else 0) := by
  classical
  -- Push membership tests into the summand twice
  calc
    (∑ i ∈ s, ∑ j ∈ s, if i < j then (a i - a j)^2 else 0)
        = (∑ i : α, if i ∈ s then (∑ j ∈ s, if i < j then (a i - a j)^2 else 0) else 0) := by
              -- standard “sum over subset = sum with indicator”
              simp
    _ = (∑ i : α, ∑ j : α,
          if i ∈ s then (if j ∈ s then (if i < j then (a i - a j)^2 else 0) else 0) else 0) := by
              simp
    _ = (∑ i : α, ∑ j : α,
          if (i ∈ s ∧ j ∈ s ∧ i < j) then (a i - a j)^2 else 0) := by
              -- combine the nested ifs
              refine Finset.sum_congr rfl ?_
              intro i _
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hi : i ∈ s
              · by_cases hj : j ∈ s
                · by_cases hij : i < j
                  · simp [hi,hj,hij]
                  · simp [hi,hj,hij]
                · simp [hi,hj]
              · simp [hi]

/-- A quick corollary: because `(a i - a j)^2 ≥ 0`, the filtered sum is at most the
    unfiltered universe sum. Useful when you only need an upper bound. -/
lemma sum_indicator_squared_diff_le_universe
  {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  (s : Finset α) (a : α → ℝ) :
  (∑ i ∈ s, ∑ j ∈ s, if i < j then (a i - a j)^2 else 0)
  ≤ (∑ i : α, ∑ j : α, if i < j then (a i - a j)^2 else 0) := by
  classical
  -- Rewrite LHS with the filtered form, then compare termwise using nonnegativity.
  have := sum_indicator_squared_diff_extend_filtered (s := s) (a := a)
  -- Replace the LHS using the equality we just proved
  have hrewrite := this
  clear this
  -- Now compare summands pointwise
  have hterm :
    ∀ i j : α,
      (if (i ∈ s ∧ j ∈ s ∧ i < j) then (a i - a j)^2 else 0)
      ≤ (if i < j then (a i - a j)^2 else 0) := by
    intro i j
    by_cases hij : i < j
    · simp [hij] ; by_cases hmem : (i ∈ s ∧ j ∈ s)
      · simp [hmem]
      · simp [hmem]
        exact sq_nonneg _
    · simp [hij]
  -- Sum the pointwise inequality
  have hsum :
    (∑ i : α, ∑ j : α,
      (if (i ∈ s ∧ j ∈ s ∧ i < j) then (a i - a j)^2 else 0))
    ≤
    (∑ i : α, ∑ j : α,
      (if i < j then (a i - a j)^2 else 0)) := by
    apply Finset.sum_le_sum ; intro i _ ; apply Finset.sum_le_sum ; intro j _ ; exact hterm i j
  -- Conclude
  simpa [hrewrite] using hsum

/-- Swap average with a conditional double sum (linearity of expectation).
    The average of a (finite) sum equals the sum of the averages. -/
lemma avg_swap_conditional_double_sum
  {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  (f : α → β → γ → ℝ) (p : β → γ → Prop) [∀ i j, Decidable (p i j)] :
  avg (fun x : α => ∑ i : β, ∑ j : γ, if p i j then f x i j else 0)
  =
  ∑ i : β, ∑ j : γ, if p i j then avg (fun x : α => f x i j) else 0 := by
  classical
  -- Unfold `avg` as uniform average over `α`
  unfold avg
  -- Reorder the triple sum: `x,i,j` → `i,j,x`
  have hswap :
    (∑ x : α, ∑ i : β, ∑ j : γ, (if p i j then f x i j else 0))
    =
    (∑ i : β, ∑ j : γ, ∑ x : α, (if p i j then f x i j else 0)) := by
    -- swap the outer two sums
    have h1 :
      (∑ x : α, ∑ i : β, ∑ j : γ, (if p i j then f x i j else 0))
      =
      (∑ i : β, ∑ x : α, ∑ j : γ, (if p i j then f x i j else 0)) := by
      simpa using
        (Finset.sum_comm
          (s := (Finset.univ : Finset α))
          (t := (Finset.univ : Finset β))
          (f := fun x i => ∑ j : γ, (if p i j then f x i j else 0)))
    -- now swap inside: `x` with `j`
    have h2 :
      (∑ i : β, ∑ x : α, ∑ j : γ, (if p i j then f x i j else 0))
      =
      (∑ i : β, ∑ j : γ, ∑ x : α, (if p i j then f x i j else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simpa using
        (Finset.sum_comm
          (s := (Finset.univ : Finset α))
          (t := (Finset.univ : Finset γ))
          (f := fun x j => (if p i j then f x i j else 0)))
    simp [h1, h2]
  -- Pull the condition `p i j` out of the inner sum over `x`
  have hsplit :
    ∀ i j, (∑ x : α, (if p i j then f x i j else 0))
          = (if p i j then ∑ x : α, f x i j else 0) := by
    intro i j
    by_cases hp : p i j
    · simp [hp]
    · simp [hp]
  -- Put it all together and refold `avg`
  calc
    avg (fun x : α => ∑ i : β, ∑ j : γ, if p i j then f x i j else 0)
        = (Fintype.card α : ℝ)⁻¹ * (∑ x : α, ∑ i : β, ∑ j : γ, (if p i j then f x i j else 0)) := by
              unfold avg; rw [div_eq_inv_mul]
    _ = (Fintype.card α : ℝ)⁻¹ * (∑ i : β, ∑ j : γ, ∑ x : α, (if p i j then f x i j else 0)) := by
              rw [hswap]
    _ = (∑ i : β, ∑ j : γ, (Fintype.card α : ℝ)⁻¹ * (∑ x : α, (if p i j then f x i j else 0))) := by
              -- pull scalar through finite sums
              rw [Finset.mul_sum]; congr 1; ext i
              rw [Finset.mul_sum]
    _ = (∑ i : β, ∑ j : γ, (if p i j then (Fintype.card α : ℝ)⁻¹ * (∑ x : α, f x i j) else 0)) := by
              congr 1; ext i; congr 1; ext j
              by_cases hp : p i j
              · rw [hsplit i j]; simp [hp]
              · simp [hp]
    _ = (∑ i : β, ∑ j : γ, if p i j then avg (fun x : α => f x i j) else 0) := by
              congr 1; ext i; congr 1; ext j
              by_cases hp : p i j
              · simp only [hp, ↓reduceIte]
                unfold avg; rw [div_eq_inv_mul]
              · simp [hp]

/-- Jensen for squared differences (variance nonnegativity under the uniform average). -/
lemma jensen_squared_difference
  {α : Type*} [Fintype α] (f g : α → ℝ) :
  avg (fun x => (f x - g x)^2) ≥ (avg f - avg g)^2 := by
  classical
  -- Let h := f - g; we show avg(h^2) ≥ (avg h)^2 via the usual variance ≥ 0 expansion.
  let h : α → ℝ := fun x => f x - g x
  have hdiff : (avg f - avg g) = avg h := by
    unfold avg
    rw [Finset.sum_sub_distrib]
    field_simp
  -- Handle the degenerate empty case painlessly: `inv 0 = 0` in `ℝ`, sums over `univ` are 0.
  have hnonneg :
    0 ≤ ∑ x : α, (h x - avg h)^2 := by
    exact Finset.sum_nonneg (by intro x _; positivity)
  -- Expand the variance: ∑(h-μ)^2 = ∑ h^2 - (1/m)(∑ h)^2, where μ = avg h and m = |α|.
  have hexpand :
    (∑ x : α, (h x - avg h)^2)
      = (∑ x : α, (h x)^2) - (Fintype.card α : ℝ)⁻¹ * (∑ x : α, h x)^2 := by
    -- Use the standard variance expansion identity
    simp only [avg_def]
    conv_lhs => arg 2; ext x; rw [sub_sq]
    simp only [sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
               Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    -- Clear the denominators and use ring
    by_cases h0 : (Fintype.card α : ℝ) = 0
    · simp [h0]
    · -- Simplify nested sums by factoring out constants
      -- First, note that ∑ x, h x and ∑ y, h y are the same sum
      have sum_eq : ∑ x : α, h x = ∑ y : α, h y := rfl
      -- Prove h1: factor out constant terms from sum
      have h1 : ∑ x, (h x * (Fintype.card α : ℝ)⁻¹ * ∑ y, h y) * 2
                = 2 * (Fintype.card α : ℝ)⁻¹ * (∑ x, h x) * (∑ y, h y) := by
        calc ∑ x, (h x * (Fintype.card α : ℝ)⁻¹ * ∑ y, h y) * 2
            = ∑ x, (2 * (Fintype.card α : ℝ)⁻¹ * (∑ y, h y)) * h x := by
                apply Finset.sum_congr rfl; intro x _; ring
          _ = (2 * (Fintype.card α : ℝ)⁻¹ * (∑ y, h y)) * ∑ x, h x := by
                rw [← Finset.mul_sum]
          _ = 2 * (Fintype.card α : ℝ)⁻¹ * (∑ x, h x) * (∑ y, h y) := by ring
      -- Prove h2: nested sum simplification
      have h2 : ∑ x, ∑ x_1, (Fintype.card α : ℝ)⁻¹ * h x_1 * h x
                = (Fintype.card α : ℝ)⁻¹ * (∑ x, h x) * (∑ x_1, h x_1) := by
        simp only [Finset.mul_sum, mul_comm, mul_left_comm]
      -- Expand and simplify using algebraic identities
      -- Convert nested sums: ∑ x, (2 * h x * avg h) = 2 * avg h * ∑ x, h x
      -- and ∑ x, ∑ i, c⁻¹ * h i * h x = c⁻¹ * (∑ i, h i) * (∑ x, h x)
      have step1 : ∑ x, 2 * h x * ((∑ x, h x) / (Fintype.card α : ℝ))
                   = 2 * (∑ x, h x) * (∑ x, h x) / (Fintype.card α : ℝ) := by
        rw [← Finset.sum_mul]
        -- Factor out 2 from the sum: ∑ x, h x * 2 = 2 * ∑ x, h x
        rw [← Finset.mul_sum, mul_comm 2]
        ring
      have step2 : ∑ x, ∑ i, (Fintype.card α : ℝ)⁻¹ * (h i * h x)
                   = (Fintype.card α : ℝ)⁻¹ * (∑ i, h i) * (∑ x, h x) := by
        simp only [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
      rw [step1, step2, sum_eq, div_eq_mul_inv]
      field_simp [h0]
      ring
  -- Divide by |α| to pass from sums to averages.
  -- Since `avg h^2 = m⁻¹ * ∑ h^2` and `(avg h)^2 = m⁻² * (∑ h)^2`,
  -- the expanded nonnegativity gives the claimed inequality.
  have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Nat.zero_le _
  have : avg (fun x => (h x)^2) - (avg h)^2 ≥ 0 := by
    -- From hexpand: ∑ (h-μ)^2 = ∑ h^2 - m⁻¹ (∑ h)^2 ≥ 0 (by hnonneg)
    have hnonneg' : 0 ≤ (∑ x : α, (h x)^2) - (Fintype.card α : ℝ)⁻¹ * (∑ x : α, h x)^2 := by
      rw [← hexpand]
      exact hnonneg
    -- Turn it into the avg form: avg(h^2) - (avg h)^2 ≥ 0
    unfold avg
    -- Convert inv to div in `this`
    have h_inv_mul_eq_div : (Fintype.card α : ℝ)⁻¹ * (∑ x, h x)^2 = (∑ x, h x)^2 / (Fintype.card α : ℝ) := by
      field_simp
    have hsum_div : (∑ x, h x)^2 / (Fintype.card α : ℝ) ≤ ∑ x, h x ^ 2 := by
      have hnonneg'' : 0 ≤ (∑ x : α, (h x)^2) - (∑ x : α, h x)^2 / (Fintype.card α : ℝ) := by
        simpa [h_inv_mul_eq_div] using hnonneg'
      exact (sub_nonneg.mp hnonneg'')
    -- Now `this` says: (∑ h)^2 / card α ≤ ∑ h^2
    -- We want: (∑ h / card α)^2 ≤ (∑ h^2) / card α
    have havg_le :
        (Finset.univ.sum h / (Fintype.card α : ℝ))^2 ≤ (∑ x, h x ^ 2) / (Fintype.card α : ℝ) := by
      calc (Finset.univ.sum h / (Fintype.card α : ℝ))^2
          = (Finset.univ.sum h)^2 / (Fintype.card α : ℝ)^2 := by ring
        _ = (Finset.univ.sum h)^2 / (Fintype.card α : ℝ) / (Fintype.card α : ℝ) := by
            rw [sq]; ring
        _ ≤ (∑ x, h x ^ 2) / (Fintype.card α : ℝ) := by
            by_cases h0 : (Fintype.card α : ℝ) = 0
            · simp [h0]
            · apply div_le_div_of_nonneg_right hsum_div
              positivity
    exact sub_nonneg.mpr havg_le
  -- Conclude for `f,g` via `h = f - g`
  have : (avg h)^2 ≤ avg (fun x => (h x)^2) := sub_nonneg.mp this
  simp only [ge_iff_le]
  calc avg (fun x => (f x - g x)^2)
      = avg (fun x => (h x)^2) := rfl
    _ ≥ (avg h)^2 := this
    _ = (avg f - avg g)^2 := by rw [hdiff]

/-- **Mean as fiber-count average.**
For any family `U ⊆ Slice(n,r)`, if `N = n - r + 1`, then
  μ = (1/N) · 𝔼_F[ fiberCount(F) ].
Equivalently,
  mean(1_U) = (1 / (N : ℝ)) * avg (λ F, fiberCount hr U F : ℝ).
This needs no compression; it’s pure double-counting. -/
lemma mean_as_fiber_count_avg
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) :
  let N : ℕ := n - r + 1
  mean (indicator U)
    = (1 / (N : ℝ)) *
        avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) := by
  classical
  intro N
  /- Notation:
     Ω_r := Slice n r, Ω_{r-1} := Slice n (r-1).
     μ := |U| / |Ω_r|.
     fiberCount(F) = #{p ∈ [n]\F : F ∪ {p} ∈ U}.
     Claim: ∑_{F∈Ω_{r-1}} fiberCount(F) = r · |U|. -/

  -- Step 1: use the fiber-count identity proved earlier
  have sum_fiberCount_eq_r_cardU :
      (∑ F : Slice n (r - 1), fiberCount hr U F)
      = r * U.card :=
    sum_fiberCount_eq_r_cardU hr U

  -- Step 2: convert to reals and average
  have : avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ))
             = ((r : ℝ) * (U.card : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ) := by
    rw [avg_def]
    congr 1
    rw [← Nat.cast_sum]
    rw [sum_fiberCount_eq_r_cardU]
    rw [Nat.cast_mul]

  -- Step 3: write μ and massage ratios using the standard binomial identity
  -- |Ω_r| = ((N : ℕ) / r) * |Ω_{r-1}|  ⇔  r · |Ω_r| = N · |Ω_{r-1}|.
  have pair_count :
    (r : ℝ) * (Fintype.card (Slice n r) : ℝ)
      = (N : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ) := by
    /- This is the classic identity r·C(n,r) = (n-r+1)·C(n,r-1),
       proved by the same (S,i) ↔ (F,p) bijection with U = Ω_r. -/
    have h := slicePairs.slice_pair_count_identity_real hr hrn
    convert h using 2
    -- Show N = n - r + 1 as reals
    have hr_le : r ≤ n := Nat.le_of_lt hrn
    rw [show (N : ℝ) = ↑(n - r + 1) by rfl]
    rw [show n - r + 1 = (n - r) + 1 by rfl]
    rw [Nat.cast_add, Nat.cast_sub hr_le, Nat.cast_one]

  -- Put everything together:
  -- LHS μ = |U| / |Ω_r|.
  -- RHS = (1/N) * ( (r |U|) / |Ω_{r-1}| ).
  -- Using r · |Ω_r| = N · |Ω_{r-1}|, both sides are equal.
  have μ_def :
    mean (indicator U)
      = (U.card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
    rw [mean, avg_def]
    congr 1
    -- sum of indicator = sum over U of 1 = U.card
    have : ∑ x : Slice n r, indicator U x = U.card := by
      unfold indicator
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      simp
    exact this

  calc
    mean (indicator U)
        = (U.card : ℝ) / (Fintype.card (Slice n r) : ℝ) := μ_def
    _ = (1 / (N : ℝ)) * ( ((r : ℝ) * (U.card : ℝ)) / (Fintype.card (Slice n (r - 1)) : ℝ) ) := by
          -- divide numerator and denominator by the pair-count identity
          -- pair_count says: r * card(Slice n r) = N * card(Slice n (r-1))
          -- So: card(Slice n r) = (N / r) * card(Slice n (r-1))
          -- Thus: U.card / card(Slice n r) = U.card / ((N/r) * card(Slice n (r-1)))
          --                                 = (r * U.card) / (N * card(Slice n (r-1)))
          --                                 = (1/N) * (r * U.card / card(Slice n (r-1)))
          have hNpos : (N : ℝ) ≠ 0 := by
            norm_cast
          have hSliceRpos : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
            have : 0 < Fintype.card (Slice n r) := card_slice_pos (Nat.le_of_lt hrn)
            positivity
          have hSliceR1pos : (Fintype.card (Slice n (r - 1)) : ℝ) ≠ 0 := by
            have : 0 < Fintype.card (Slice n (r - 1)) := by
              -- Slice n (r-1) has cardinality n.choose (r-1) > 0 when r-1 ≤ n
              have hr1_le_n : r - 1 ≤ n := by
                have : r ≤ n := Nat.le_of_lt hrn
                omega
              simp only [Slice.card]
              exact Nat.choose_pos hr1_le_n
            positivity
          have hrpos : (r : ℝ) ≠ 0 := by
            norm_cast
            omega
          field_simp [hNpos, hSliceRpos, hSliceR1pos, hrpos]
          -- Goal: ↑U.card * ↑N * ↑(Fintype.card (Slice n (r - 1))) = ↑U.card * ↑(Fintype.card (Slice n r)) * ↑r
          -- pair_count: ↑r * ↑(Fintype.card (Slice n r)) = ↑N * ↑(Fintype.card (Slice n (r - 1)))
          calc (↑U.card * ↑N * ↑(Fintype.card (Slice n (r - 1))) : ℝ)
              = (↑U.card : ℝ) * ((↑N : ℝ) * (↑(Fintype.card (Slice n (r - 1))) : ℝ)) := by ring
            _ = (↑U.card : ℝ) * ((↑r : ℝ) * (↑(Fintype.card (Slice n r)) : ℝ)) := by rw [pair_count.symm]
            _ = (↑U.card : ℝ) * (↑(Fintype.card (Slice n r)) : ℝ) * (↑r : ℝ) := by ring
    _ = (1 / (N : ℝ)) * avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) := by
          rw [← this]

/-- **Mean as fiber-threshold average (compressed case).**
If `U` is left-compressed and `N = n - r + 1`, then
  mean(1_U) = (1/N) · 𝔼_F[ T(F) ],
where `T(F) = fiberCount F` is the threshold level on the `(r-1)`-fiber. -/
lemma mean_as_fiber_threshold_avg
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r)) :
  let N : ℕ := n - r + 1
  mean (indicator U)
    = (1 / (N : ℝ)) *
        avg (fun F : Slice n (r - 1) =>
          (fiberCount hr U F : ℝ)) := by
  classical
  intro N
  -- Reduce to the count version and rewrite
  calc
    mean (indicator U)
        = (1 / (N : ℝ)) *
            avg (fun F : Slice n (r - 1) =>
              (fiberCount hr U F : ℝ)) := by
              show mean (indicator U) = (1 / ↑N) * avg fun F => ↑(fiberCount hr U F)
              exact mean_as_fiber_count_avg hr hrn U
    _ = (1 / (N : ℝ)) *
            avg (fun F : Slice n (r - 1) =>
              (fiberCount hr U F : ℝ)) := by
              simp only [one_div, Slice, avg_def, Fintype.card_finset_len, Fintype.card_fin]

/-- Always-true upper bound: via `T(F)` variance. -/
lemma energy_upper_bound_by_mu
  {n r : ℕ} (hr : 0 < r) (hrn : r < n)
  (U : Finset (Slice n r))
  (μ : ℝ) (hμ : μ = mean (indicator U)) :
  let N : ℕ := n - r + 1
  energy (indicator U)
    ≤ (N : ℝ) / ((N - 1 : ℕ) : ℝ) * μ * (1 - μ) := by
  classical
  intro N
  -- Energy identity: E = E_F[T(N-T)] / (N(N-1))
  have hE := energy_threshold_identity (N:=N) (hN:=rfl)
  -- Let X := T(F). Then E[X] = μN and E[X(N-X)] = N E[X] - E[X^2] ≤ N E[X] - (E[X])^2.
  have : avg (fun F : Slice n (r - 1) =>
              ((fiberCount hr U F : ℝ)
               * ((N : ℝ) - (fiberCount hr U F : ℝ))))
        ≤ (N : ℝ) * (μ * (N : ℝ)) - (μ * (N : ℝ))^2 := by
    -- Jensen on convex x ↦ -x^2 or just algebra of variance: E[X(N-X)] = N E[X] - E[X^2] ≤ N E[X] - (E[X])^2
    have EX : avg (fun F : Slice n (r - 1) =>
                    (fiberCount hr U F : ℝ)) = μ * (N : ℝ) := by
      -- Because on each fiber proportion = T/N, so μ = E[T/N] ⇒ E[T] = μN
      have hμ' := mean_as_fiber_threshold_avg hr hrn U
      -- hμ' says: mean = (1/N) * avg,  so avg = N * mean = N * μ
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
      calc avg (fun F => (fiberCount hr U F : ℝ))
          _ = (N : ℝ) * mean (indicator U) := by
              show avg (fun F => ↑(fiberCount hr U F)) = ↑N * mean (indicator U)
              have h := mean_as_fiber_threshold_avg hr hrn U
              field_simp [hN_pos.ne'] at h
              rw [mul_comm]
              exact h.symm
          _ = (N : ℝ) * μ := by rw [hμ]
          _ = μ * (N : ℝ) := mul_comm _ _
    have EX2_ge : avg (fun F : Slice n (r - 1) =>
                        ((fiberCount hr U F : ℝ)^2))
                    ≥ (μ * (N : ℝ))^2 := by
      -- E[X^2] ≥ (E[X])^2
      -- Need to show Slice n (r - 1) is nonempty
      have : Nonempty (Slice n (r - 1)) := by
        -- Since r < n and 0 < r, we have r - 1 ≤ n, so slices of size r - 1 exist
        have hr_1_le_n : r - 1 ≤ n := by omega
        -- Fintype.card (Slice n (r - 1)) = n.choose (r - 1) > 0
        have : 0 < Fintype.card (Slice n (r - 1)) := by
          rw [Slice.card]
          exact Nat.choose_pos hr_1_le_n
        exact Fintype.card_pos_iff.mp this
      have := avg_sq_ge_sq_avg (fun F => (fiberCount hr U F : ℝ))
      calc avg (fun F => ((fiberCount hr U F : ℝ)^2))
          _ ≥ (avg (fun F => (fiberCount hr U F : ℝ)))^2 := this
          _ = (μ * (N : ℝ))^2 := by rw [EX]
    -- Now E[X(N-X)] = N E[X] - E[X^2] ≤ N E[X] - (E[X])^2
    calc
      avg (fun F =>
              (fiberCount hr U F : ℝ)
              * ((N : ℝ) - (fiberCount hr U F : ℝ)))
          = (N : ℝ) * avg (fun F => (fiberCount hr U F : ℝ))
            - avg (fun F => (fiberCount hr U F : ℝ)^2) := by
              -- linearity of avg: avg(T*N - T²) = N*avg(T) - avg(T²)
              simp only [avg, div_eq_mul_inv, mul_sub]
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
              ring_nf
      _ ≤ (N : ℝ) * (μ * (N : ℝ)) - (μ * (N : ℝ))^2 := by
            refine sub_le_sub ?_ EX2_ge
            rw [EX]
  -- Divide by N(N-1)
  have hNN1pos : 0 < (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    have h1 : 1 < N := by
      have : 1 ≤ n - r := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hrn)
      omega
    have h2 : 0 < N - 1 := Nat.sub_pos_of_lt h1
    have h3 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega : N ≠ 0)
    have h4 : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast h2
    exact mul_pos h3 h4
  -- Put it together
  have hN1 : 1 < N := by
    have : 1 ≤ n - r := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hrn)
    omega
  calc energy (indicator U)
      ≤ 1 / (↑N * ↑(N - 1)) * (↑N * (μ * ↑N) - (μ * ↑N) ^ 2) := by
        have h_nonneg : (0 : ℝ) ≤ 1 / (↑N * ↑(N - 1)) := by
          apply div_nonneg
          · norm_num
          · exact le_of_lt hNN1pos
        rw [hE hr hrn U, Nat.cast_sub (Nat.one_le_of_lt hN1), Nat.cast_one]
        have h_nonneg' : (0 : ℝ) ≤ 1 / (↑N * (↑N - 1)) := by
          simpa [Nat.cast_sub (Nat.one_le_of_lt hN1)] using h_nonneg
        exact mul_le_mul_of_nonneg_left this h_nonneg'
    _ = ↑N / ↑(N - 1) * μ * (1 - μ) := by field_simp

end SliceInvariance
end Slice.UniqueTester
