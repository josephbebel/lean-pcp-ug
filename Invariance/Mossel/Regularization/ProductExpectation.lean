import Invariance.Mossel.Averaging.RWiseIndependence

/-!
# Product expectation bounds for regularization

This file formalizes the elementary finite-probability estimates used in the
regularization argument for Mossel's Proposition 1.16: for `[0,1]`-valued functions, the
expectation of their pointwise product is at most the expectation of each factor and at least
one minus the sum of the individual expectation deficits. It also shows that lower and upper
bounds of the form `∏ E[F j] ± ε` on `E[∏ F j]` transfer between families `F ≤ G` with
`0 ≤ F`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {J Ω : Type*} [Fintype J] [Fintype Ω]

omit [Fintype J] [Fintype Ω] in
theorem finset_one_sub_sum_one_sub_le_prod_of_mem_Icc
    {s : Finset J} (u : J → ℝ)
    (hu : ∀ j : J, j ∈ s → 0 ≤ u j ∧ u j ≤ 1) :
    1 - ∑ j ∈ s, (1 - u j) ≤ ∏ j ∈ s, u j := by
  classical
  revert hu
  refine Finset.induction_on s ?base ?step
  · intro _hu
    simp
  · intro a s ha ih hu
    have hua : 0 ≤ u a ∧ u a ≤ 1 := hu a (by simp [ha])
    have hus : ∀ j : J, j ∈ s → 0 ≤ u j ∧ u j ≤ 1 := by
      intro j hj
      exact hu j (by simp [hj])
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, (1 - u j) := by
      refine Finset.sum_nonneg ?_
      intro j hj
      have hjIcc := hus j hj
      linarith
    have hstep :
        u a - ∑ j ∈ s, (1 - u j)
          ≤ u a * (1 - ∑ j ∈ s, (1 - u j)) := by
      nlinarith [hua.2, hsum_nonneg]
    have hmul :
        u a * (1 - ∑ j ∈ s, (1 - u j))
          ≤ u a * (∏ j ∈ s, u j) := by
      exact mul_le_mul_of_nonneg_left (ih hus) hua.1
    calc
      1 - ∑ j ∈ insert a s, (1 - u j)
          = u a - ∑ j ∈ s, (1 - u j) := by
          simp [ha]
          ring
      _ ≤ u a * (1 - ∑ j ∈ s, (1 - u j)) := hstep
      _ ≤ u a * (∏ j ∈ s, u j) := hmul
      _ = ∏ j ∈ insert a s, u j := by
          simp [ha]

omit [Fintype Ω] in
theorem one_sub_sum_one_sub_le_indexedPointwiseProduct_of_mem_Icc
    (F : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1)
    (ω : Ω) :
    1 - ∑ j : J, (1 - F j ω) ≤ indexedPointwiseProduct F ω := by
  simpa [indexedPointwiseProduct] using
    finset_one_sub_sum_one_sub_le_prod_of_mem_Icc
      (s := (Finset.univ : Finset J))
      (u := fun j : J => F j ω)
      (fun j _hj => hF j ω)

omit [Fintype Ω] in
theorem indexedPointwiseProduct_le_factor_of_mem_Icc
    [DecidableEq J] (F : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1)
    (j : J) (ω : Ω) :
    indexedPointwiseProduct F ω ≤ F j ω := by
  unfold indexedPointwiseProduct
  rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ j)]
  have hprod_le_one :
      (∏ i ∈ (Finset.univ : Finset J) \ {j}, F i ω) ≤ 1 := by
    exact Finset.prod_le_one₀
      (fun i _hi => (hF i ω).1)
      (fun i _hi => (hF i ω).2)
  exact (mul_le_mul_of_nonneg_right hprod_le_one (hF j ω).1).trans_eq (by ring)

/-- For `[0,1]`-valued functions `F j`, `E[∏ F] ≤ E[F j]` for each `j`. -/
theorem avg_indexedPointwiseProduct_le_factor_avg_of_mem_Icc
    [DecidableEq J] (P : FiniteProbabilityMass Ω) (F : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1)
    (j : J) :
    P.avg (indexedPointwiseProduct F) ≤ P.avg (F j) := by
  exact P.avg_le_of_pointwise
    (indexedPointwiseProduct_le_factor_of_mem_Icc F hF j)

omit [Fintype Ω] in
theorem indexedPointwiseProduct_mono_of_nonneg_of_le
    (F G : J → Ω → ℝ)
    (hF_nonneg : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω)
    (hFG : ∀ j : J, ∀ ω : Ω, F j ω ≤ G j ω)
    (ω : Ω) :
    indexedPointwiseProduct F ω ≤ indexedPointwiseProduct G ω := by
  unfold indexedPointwiseProduct
  exact Finset.prod_le_prod₀
    (fun j _hj => hF_nonneg j ω)
    (fun j _hj => hFG j ω)

theorem avg_indexedPointwiseProduct_mono_of_nonneg_of_le
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ)
    (hF_nonneg : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω)
    (hFG : ∀ j : J, ∀ ω : Ω, F j ω ≤ G j ω) :
    P.avg (indexedPointwiseProduct F) ≤ P.avg (indexedPointwiseProduct G) := by
  exact P.avg_le_of_pointwise
    (indexedPointwiseProduct_mono_of_nonneg_of_le F G hF_nonneg hFG)

theorem product_avg_mono_of_nonneg_of_pointwise_le
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ)
    (hF_nonneg : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω)
    (hFG : ∀ j : J, ∀ ω : Ω, F j ω ≤ G j ω) :
    (∏ j : J, P.avg (F j)) ≤ ∏ j : J, P.avg (G j) := by
  exact Finset.prod_le_prod₀
    (fun j _hj => P.avg_nonneg (hF_nonneg j))
    (fun j _hj => P.avg_le_of_pointwise (hFG j))

theorem lower_product_mean_bound_transfers_of_pointwise_le
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ) {ε : ℝ}
    (hF_nonneg : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω)
    (hFG : ∀ j : J, ∀ ω : Ω, F j ω ≤ G j ω)
    (hG :
      (∏ j : J, P.avg (G j)) - ε ≤
        P.avg (indexedPointwiseProduct G)) :
    (∏ j : J, P.avg (F j)) - ε ≤
      P.avg (indexedPointwiseProduct G) := by
  have hprod := product_avg_mono_of_nonneg_of_pointwise_le P F G hF_nonneg hFG
  linarith

theorem upper_product_mean_bound_transfers_of_pointwise_le
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ) {ε : ℝ}
    (hF_nonneg : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω)
    (hFG : ∀ j : J, ∀ ω : Ω, F j ω ≤ G j ω)
    (hF :
      P.avg (indexedPointwiseProduct F) ≤
        (∏ j : J, P.avg (F j)) + ε) :
    P.avg (indexedPointwiseProduct F) ≤
      (∏ j : J, P.avg (G j)) + ε := by
  have hprod := product_avg_mono_of_nonneg_of_pointwise_le P F G hF_nonneg hFG
  linarith

/-- For `[0,1]`-valued functions `F j`, `1 - ∑ j (1 - E[F j]) ≤ E[∏ j F j]`. -/
theorem one_sub_sum_one_sub_avg_le_avg_indexedPointwiseProduct_of_mem_Icc
    (P : FiniteProbabilityMass Ω) (F : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1) :
    1 - ∑ j : J, (1 - P.avg (F j))
      ≤ P.avg (indexedPointwiseProduct F) := by
  have hpoint :
      ∀ ω : Ω,
        1 - ∑ j : J, (1 - F j ω) ≤ indexedPointwiseProduct F ω := by
    exact one_sub_sum_one_sub_le_indexedPointwiseProduct_of_mem_Icc F hF
  have havg :
      P.avg (fun ω : Ω => 1 - ∑ j : J, (1 - F j ω))
        ≤ P.avg (indexedPointwiseProduct F) := by
    exact P.avg_le_of_pointwise hpoint
  have hleft :
      P.avg (fun ω : Ω => 1 - ∑ j : J, (1 - F j ω))
        = 1 - ∑ j : J, (1 - P.avg (F j)) := by
    calc
      P.avg (fun ω : Ω => 1 - ∑ j : J, (1 - F j ω))
          = 1 - P.avg (fun ω : Ω => ∑ j : J, (1 - F j ω)) := by
          exact avg_const_sub P 1 (fun ω : Ω => ∑ j : J, (1 - F j ω))
      _ = 1 - ∑ j : J, P.avg (fun ω : Ω => 1 - F j ω) := by
          rw [avg_finset_sum]
      _ = 1 - ∑ j : J, (1 - P.avg (F j)) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j _hj
          exact avg_const_sub P 1 (F j)
  rw [hleft] at havg
  exact havg

end FiniteProbabilityMass

end

end Invariance.Mossel
