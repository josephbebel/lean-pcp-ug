import Gaussian.RobustBorell.PaperMoment.CloseTRLower

/-!
# Monotonicity of `Eclose` and `closeTR` in `δ'`

The error quantities `section6_paperMomentEclose`, `section6_paperMomentCloseTR` and
`section6_paperMomentCloseTR_paper` are monotone in the deficit parameter `δ'`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

lemma section6_paperMomentEclose_le_of_deltaPrime_le
    {η ρ t r δPrime δPrime' : ℝ}
    (hδ : δPrime ≤ δPrime') :
    section6_paperMomentEclose η ρ t r δPrime ≤
      section6_paperMomentEclose η ρ t r δPrime' := by
  have hcoeff_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    exact inv_nonneg.2 (Real.sqrt_nonneg _)
  have hleft_nonneg : 0 ≤ Real.sqrt (1 / (4 * (1 - ρ))) := Real.sqrt_nonneg _
  have hmul_nonneg : 0 ≤ (((2 * k_t t) ^ 2) ^ (1 - r) : ℝ) := by
    exact Real.rpow_nonneg (by positivity) _
  have hsqrt_term :
      Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime) ≤
        Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime') := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_left hδ hmul_nonneg
  have hmul_term :
      Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime) ≤
        Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime') := by
    exact mul_le_mul_of_nonneg_left hsqrt_term hleft_nonneg
  have hright :
      (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t) ^ 2) ^ (1 - r)) * δPrime')) := by
    exact mul_le_mul_of_nonneg_left hmul_term hcoeff_nonneg
  unfold section6_paperMomentEclose
  simpa using add_le_add_left hright (Real.sqrt η)

lemma add_sqrt_le_add_sqrt_of_le
    {x y : ℝ}
    (hxy : x ≤ y) :
    x + Real.sqrt x ≤ y + Real.sqrt y := by
  have hsqrt : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  linarith

lemma rpow_add_sqrt_le_rpow_add_sqrt_of_le
    {α x y : ℝ}
    (hα : 0 < α)
    (hx_nonneg : 0 ≤ x)
    (hxy : x ≤ y) :
    (x + Real.sqrt x) ^ (1 / (1 + α)) ≤
      (y + Real.sqrt y) ^ (1 / (1 + α)) := by
  have hbase_le : x + Real.sqrt x ≤ y + Real.sqrt y :=
    add_sqrt_le_add_sqrt_of_le hxy
  have hbase_nonneg : 0 ≤ x + Real.sqrt x := by
    exact add_nonneg hx_nonneg (Real.sqrt_nonneg _)
  have hexp_nonneg : 0 ≤ (1 / (1 + α) : ℝ) := by
    have hden : 0 < 1 + α := by linarith
    exact (one_div_pos.2 hden).le
  exact Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg

lemma section6_paperMomentCloseTR_le_of_deltaPrime_le
    {η ρ t r δPrime δPrime' α : ℝ}
    (hα : 0 < α)
    (hδ : δPrime ≤ δPrime') :
    section6_paperMomentCloseTR η ρ t r δPrime α ≤
      section6_paperMomentCloseTR η ρ t r δPrime' α := by
  unfold section6_paperMomentCloseTR
  have hE :
      section6_paperMomentEclose η ρ t r δPrime ≤
        section6_paperMomentEclose η ρ t r δPrime' :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδ
  have hEnonneg : 0 ≤ section6_paperMomentEclose η ρ t r δPrime := by
    unfold section6_paperMomentEclose
    refine add_nonneg (Real.sqrt_nonneg _) ?_
    refine mul_nonneg ?_ ?_
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · refine mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact rpow_add_sqrt_le_rpow_add_sqrt_of_le hα hEnonneg hE

lemma section6_paperMomentCloseTR_paper_le_of_deltaPrime_le
    {η ρ t r δPrime δPrime' α : ℝ}
    (hα : 0 < α)
    (hδ : δPrime ≤ δPrime') :
    section6_paperMomentCloseTR_paper η ρ t r δPrime α ≤
      section6_paperMomentCloseTR_paper η ρ t r δPrime' α := by
  unfold section6_paperMomentCloseTR_paper
  have hE :
      section6_paperMomentEclose η ρ t r δPrime ≤
        section6_paperMomentEclose η ρ t r δPrime' :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδ
  have hEnonneg : 0 ≤ section6_paperMomentEclose η ρ t r δPrime := by
    unfold section6_paperMomentEclose
    refine add_nonneg (Real.sqrt_nonneg _) ?_
    refine mul_nonneg ?_ ?_
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · refine mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hexp_nonneg : 0 ≤ (1 / (1 + α) : ℝ) := by
    have hden : 0 < (1 + α : ℝ) := by linarith
    exact (one_div_pos.2 hden).le
  exact Real.rpow_le_rpow hEnonneg hE hexp_nonneg

end

end Gaussian.RobustBorell
