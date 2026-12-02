import Invariance.FKMW.Sigma.Algebra
import Invariance.FKMW.Sigma.Variance
import Invariance.FKMW.L2Invariance.PLike
import Invariance.FKMW.SimilarSlices.StepC

/-!
# Numerical bounds on `plikeVarianceFactor` and `plikeScalarFactor`

For `0 < p < 1` and `n ≥ d²/(p(1-p))`: `1 + 4d²/(p(1-p)n) ≤ 5`, so
`plikeVarianceFactor n p d = 2(1 + 4d²/(p(1-p)n)) ≤ 10`, and `plikeScalarFactor n p d ≤ 2e`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean

open CubeGaussian

lemma one_add_four_mul_d_sq_div_mul_le_five
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp : BernoulliPData p)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ (5 : ℝ) := by
  have hpq_pos : 0 < p * (1 - p) := hp.prod_pos
  have hdn : (d ^ 2 : ℝ) ≤ p * (1 - p) * (n : ℝ) :=
    sq_le_mul_p1p_n_of_hn_large (n := n) (d := d) hpq_pos hn_large
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  set den : ℝ := p * (1 - p) * (n : ℝ)
  have hden_pos : 0 < den := by
    simpa [den, mul_assoc] using (mul_pos hpq_pos hn_posR)
  have hmul : (4 : ℝ) * (d ^ 2 : ℝ) ≤ (4 : ℝ) * den :=
    mul_le_mul_of_nonneg_left (by simpa [den] using hdn) (by norm_num : (0 : ℝ) ≤ 4)
  have hfrac : (4 : ℝ) * (d ^ 2 : ℝ) / den ≤ (4 : ℝ) :=
    (div_le_iff₀ hden_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  have hfrac' : 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ (4 : ℝ) := by
    simpa [den, mul_assoc, mul_left_comm, mul_comm] using hfrac
  calc
    1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ 1 + 4 := by
      gcongr
    _ = 5 := by norm_num

lemma plikeVarianceFactor_raw_le_ten
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp : BernoulliPData p)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 ≤ (10 : ℝ) := by
  have h5 : 1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ (5 : ℝ) :=
    one_add_four_mul_d_sq_div_mul_le_five (n := n) (d := d) (p := p) hn_pos hp hn_large
  calc
    (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 ≤ (5 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2)
    _ = 10 := by norm_num

lemma plikeVarianceFactor_le_ten
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp : BernoulliPData p)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    plikeVarianceFactor n p d ≤ (10 : ℝ) := by
  simpa [plikeVarianceFactor, plikeVarianceBracket] using
    (plikeVarianceFactor_raw_le_ten (n := n) (d := d) (p := p) hn_pos hp hn_large)

lemma plikeScalarFactor_le_two_mul_exp_one
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp : BernoulliPData p)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    plikeScalarFactor n p d ≤ (2 : ℝ) * Real.exp 1 := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hp1p_pos : 0 < p * (1 - p) := hp.prod_pos
  have hfirst :
      (1 + 4 * (d : ℝ) ^ 2 / n) ≤ (2 : ℝ) := by
    have hn_ge : (4 : ℝ) * (d ^ 2 : ℝ) ≤ (n : ℝ) :=
      n_ge_four_mul_d2_of_hn_large (n := n) (d := d) (p := p) hp.pos hp.lt_one hn_large
    have hfrac : 4 * (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
      have : 4 * (d : ℝ) ^ 2 ≤ (n : ℝ) := by
        simpa [pow_two, Nat.cast_pow] using hn_ge
      exact (div_le_one (show 0 < (n : ℝ) from hn_posR)).2 this
    calc
      1 + 4 * (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 + 1 := by
        gcongr
      _ = 2 := by norm_num
  have hdx :
      (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1 :=
    hdx_of_hn_large (n := n) (d := d) (p := p) hn_posR hp.pos hp.lt_one hn_large
  have hsecond :
      (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1))
        ≤ Real.exp 1 := by
    have hexp_nonneg : 0 ≤ Real.exp 1 - 1 := by
      exact sub_nonneg.mpr (by simp : (1 : ℝ) ≤ Real.exp 1)
    have hmul :
      ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)
        ≤ (Real.exp 1 - 1) := by
      simpa [one_mul] using (mul_le_mul_of_nonneg_right hdx hexp_nonneg)
    have hsum :
        1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) ≤
          1 + (Real.exp 1 - 1) := by
      simpa [add_comm] using add_le_add_left hmul (1 : ℝ)
    simpa using hsum
  have hnonneg2 :
      0 ≤ 1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) := by
    have hexp_nonneg : 0 ≤ Real.exp 1 - 1 := by
      exact sub_nonneg.mpr (by simp : (1 : ℝ) ≤ Real.exp 1)
    have hδ_nonneg : 0 ≤ (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hp1p_pos))
    have hterm : 0 ≤ ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) :=
      mul_nonneg hδ_nonneg hexp_nonneg
    exact add_nonneg (by positivity) hterm
  calc
    plikeScalarFactor n p d
        = (1 + 4 * (d : ℝ) ^ 2 / n) *
            (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := rfl
    _ ≤ (2 : ℝ) * (Real.exp 1) := by
          have h1 : (1 + 4 * (d : ℝ) ^ 2 / n) *
                (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1))
              ≤ (2 : ℝ) * (Real.exp 1) := by
                have := mul_le_mul hfirst hsecond hnonneg2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
                simpa [mul_assoc, mul_left_comm, mul_comm] using this
          simpa using h1

end

end

end

end Invariance.FKMW
