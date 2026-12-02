import Invariance.FKMW.Regime.Constants
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Helpers.ExponentArith
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Elementary inequalities for the parameter choice

Elementary real inequalities used when the parameters of the invariance theorem are chosen:
positivity of `σ/32`, `p(1-p) ≤ 1/4` and `1 ≤ 10/(p(1-p))`, the bound `2 ≤ Ip^(1/60)` from
`2 · replaceOnK p ^ (1/5) ≤ Ip^(1/60)`, and comparisons of `K/60`, `K/30` and `23K/240` with `1`
for `K ≥ 60`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian

lemma sigma_div_32_pos {σ : ℝ} (hσ_pos : 0 < σ) : 0 < (σ / 32 : ℝ) := by
  positivity

lemma sigma_div_32_nonneg {σ : ℝ} (hσ_pos : 0 < σ) : 0 ≤ (σ / 32 : ℝ) := by
  exact le_of_lt (sigma_div_32_pos hσ_pos)

lemma p_mul_one_sub_p_le_quarter {p : ℝ} : p * (1 - p) ≤ (1 / 4 : ℝ) := by
  calc
    p * (1 - p) = (1 / 4 : ℝ) - (p - (1 : ℝ) / 2) ^ (2 : ℕ) := by ring
    _ ≤ (1 / 4 : ℝ) := sub_le_self _ (sq_nonneg _)

lemma one_le_ten_div_p_mul_one_sub_p
    {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    (1 : ℝ) ≤ 10 / (p * (1 - p)) := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hp1p_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) :=
    p_mul_one_sub_p_le_quarter
  have hmul : (40 : ℝ) * (p * (1 - p)) ≤ 10 := by
    calc
      (40 : ℝ) * (p * (1 - p)) ≤ (40 : ℝ) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hp1p_le_quarter (by positivity)
      _ = 10 := by norm_num
  have h40_le : (40 : ℝ) ≤ 10 / (p * (1 - p)) := by
    exact (le_div_iff₀ hp1p_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  exact le_trans (by norm_num : (1 : ℝ) ≤ 40) h40_le

lemma two_le_two_mul_of_one_le {x : ℝ} (hx : 1 ≤ x) : (2 : ℝ) ≤ 2 * x := by
  simpa using (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2 : ℝ)))

lemma two_le_Ip_rpow_one_sixtieth_of_hIp_big
    {p Ip : ℝ}
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) := by
  have hρ_ge_one : (1 : ℝ) ≤ (replaceOnK p) ^ ((1 : ℝ) / 5) := by
    have hρ : (1 : ℝ) ≤ replaceOnK p := one_le_replaceOnK (p0 := p)
    simpa using (Real.one_le_rpow hρ (by positivity : (0 : ℝ) ≤ (1 / 5 : ℝ)))
  exact le_trans (two_le_two_mul_of_one_le hρ_ge_one) hIp_big

lemma one_le_K_div_sixty {K : ℝ} (hK_ge : (60 : ℝ) ≤ K) : (1 : ℝ) ≤ K / 60 := by
  have hdiv := div_le_div_of_nonneg_right hK_ge (by positivity : 0 ≤ (60 : ℝ))
  simpa using hdiv

lemma one_le_K_div_thirty {K : ℝ} (hK_ge : (60 : ℝ) ≤ K) : (1 : ℝ) ≤ K / 30 := by
  have hdiv : (60 : ℝ) / 30 ≤ K / 30 :=
    div_le_div_of_nonneg_right hK_ge (by positivity : 0 ≤ (30 : ℝ))
  have htwo : (2 : ℝ) ≤ K / 30 := by
    norm_num at hdiv ⊢
    exact hdiv
  exact le_trans (by norm_num : (1 : ℝ) ≤ 2) htwo

lemma K_div_sixty_le_K_div_thirty {K : ℝ} (hK_nonneg : 0 ≤ K) : K / 60 ≤ K / 30 := by
  have hfrac : (1 / 60 : ℝ) ≤ 1 / 30 := by norm_num
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_of_nonneg_left hfrac hK_nonneg)

lemma K_mul_twenty_three_div_two_forty_ge_one {K : ℝ} (hK_ge : (60 : ℝ) ≤ K) :
    (1 : ℝ) ≤ K * ((23 : ℝ) / 240) := by
  have hmul := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ ((23 : ℝ) / 240))
  have hbase : (1 : ℝ) ≤ (60 : ℝ) * ((23 : ℝ) / 240) := by norm_num
  exact le_trans hbase (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)

lemma neg_div_thirty_le_neg_div_sixty {d : ℝ} (hd_nonneg : 0 ≤ d) :
    -(d / 30) ≤ -(d / 60) := by
  have hdiv : d / 60 ≤ d / 30 := by
    simpa using K_div_sixty_le_K_div_thirty hd_nonneg
  exact neg_le_neg hdiv

lemma sum_four_le_sum_four
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄) :
    a₁ + a₂ + a₃ + a₄ ≤ b₁ + b₂ + b₃ + b₄ := by
  simpa [add_assoc] using add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)

end
end

end

end Invariance.FKMW
