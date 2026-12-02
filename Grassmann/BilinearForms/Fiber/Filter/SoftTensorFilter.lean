import Probability.Average.Basic
import Probability.Average.IndicatorHolder
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Gauge.TensorGaugeOperator

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical
open scoped BigOperators

/-- The exact five-root cutoff polynomial from Section 5 of the new plan. -/
def rankCutoffPolynomial (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range 5, (1 - (2 : ℝ) ^ j * t)

/-- A low matrix rank hits an exact root, without an approximation error. -/
theorem rankCutoffPolynomial_low (n : ℕ) (hn : n ≤ 4) :
    rankCutoffPolynomial (((2 : ℝ) ^ n)⁻¹) = 0 := by
  unfold rankCutoffPolynomial
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega) : n ∈ Finset.range 5)
  simp

/-- At every retained rank the polynomial lies between one quarter and one. -/
theorem rankCutoffPolynomial_high (n : ℕ) (hn : 5 ≤ n) :
    1 / 4 ≤ rankCutoffPolynomial (((2 : ℝ) ^ n)⁻¹) ∧
      rankCutoffPolynomial (((2 : ℝ) ^ n)⁻¹) ≤ 1 := by
  have ht : 0 ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hu : ((2 : ℝ) ^ n)⁻¹ ≤ (1 / 32 : ℝ) := by
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2 ^ 5) hp
    norm_num at h
    exact h
  have hfactor (j : ℕ) (hj : j ∈ Finset.range 5) :
      0 ≤ 1 - (2 : ℝ) ^ j * (1 / 32) := by
    have hj4 : j ≤ 4 := by simp only [Finset.mem_range] at hj; omega
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj4
    norm_num at h
    linarith
  constructor
  · have hprod := Finset.prod_le_prod₀ hfactor
      (fun j (_ : j ∈ Finset.range 5) =>
        sub_le_sub_left (mul_le_mul_of_nonneg_left hu (by positivity)) 1)
    have hval : (∏ j ∈ Finset.range 5, (1 - (2 : ℝ) ^ j * (1 / 32))) =
        9765 / 32768 := by norm_num [Finset.prod_range_succ]
    rw [hval] at hprod
    unfold rankCutoffPolynomial
    linarith
  · unfold rankCutoffPolynomial
    calc
      (∏ j ∈ Finset.range 5, (1 - (2 : ℝ) ^ j * ((2 : ℝ) ^ n)⁻¹)) ≤
          ∏ j ∈ Finset.range 5, (1 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun j hj => ?_) ?_
        · exact (hfactor j hj).trans
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (by positivity)) 1)
        · intro j _
          exact sub_le_self _ (mul_nonneg (by positivity) ht)
      _ = 1 := by simp

/-- The three-cut multiplier retains signs through a positive spectral weight. -/
def tensorSoftMultiplier {p q r : ℕ} (A : TensorSpace p q r) : ℝ :=
  rankCutoffPolynomial (((2 : ℝ) ^ (tensorFlattenU p q r A).rank)⁻¹) *
  rankCutoffPolynomial (((2 : ℝ) ^ (tensorFlattenV p q r A).rank)⁻¹) *
  rankCutoffPolynomial (((2 : ℝ) ^ (tensorFlattenUV p q r A).rank)⁻¹)

theorem tensorSoftMultiplier_low {p q r : ℕ} (A : TensorSpace p q r)
    (h : (tensorFlattenU p q r A).rank ≤ 4 ∨
      (tensorFlattenV p q r A).rank ≤ 4 ∨ (tensorFlattenUV p q r A).rank ≤ 4) :
    tensorSoftMultiplier A = 0 := by
  rcases h with h | h | h <;>
    simp [tensorSoftMultiplier, rankCutoffPolynomial_low _ h]

theorem tensorSoftMultiplier_high {p q r : ℕ} (A : TensorSpace p q r)
    (hU : 4 < (tensorFlattenU p q r A).rank)
    (hV : 4 < (tensorFlattenV p q r A).rank)
    (hR : 4 < (tensorFlattenUV p q r A).rank) :
    1 / 64 ≤ tensorSoftMultiplier A ∧ tensorSoftMultiplier A ≤ 1 := by
  have hu := rankCutoffPolynomial_high _ hU
  have hv := rankCutoffPolynomial_high _ hV
  have hr := rankCutoffPolynomial_high _ hR
  have huv := mul_le_mul hu.1 hv.1 (by norm_num) (by linarith)
  have huv' := mul_le_mul hu.2 hv.2 (by linarith) zero_le_one
  have hall := mul_le_mul huv hr.1 (by norm_num) (by nlinarith)
  have hall' := mul_le_mul huv' hr.2 (by linarith) (by norm_num)
  unfold tensorSoftMultiplier
  constructor <;> nlinarith

/-- The literal weighted Fourier projection; no fourth-norm monotonicity is used. -/
def softTensorProjection {p q r : ℕ} (Gamma : Finset (TensorSpace p q r))
    (f : TensorSpace p q r → ℝ) (x : TensorSpace p q r) : ℝ :=
  ∑ A ∈ Gamma, tensorSoftMultiplier A * tensorFourierCoeff f A * tensorCharacter A x

theorem softTensorProjection_correlation {p q r : ℕ}
    (Gamma : Finset (TensorSpace p q r)) (f : TensorSpace p q r → ℝ) :
    Probability.avg (fun x => f x * softTensorProjection Gamma f x) =
      ∑ A ∈ Gamma, tensorSoftMultiplier A * tensorFourierCoeff f A ^ 2 := by
  unfold softTensorProjection
  simp_rw [Finset.mul_sum]
  have hsum (v : TensorSpace p q r → TensorSpace p q r → ℝ) :
      Probability.avg (fun x => ∑ A ∈ Gamma, v x A) = ∑ A ∈ Gamma, Probability.avg (fun x => v x A) := by
    unfold Probability.avg
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro A _
  calc
    _ = tensorSoftMultiplier A * tensorFourierCoeff f A *
        Probability.avg (fun x => f x * tensorCharacter A x) := by
      rw [← Probability.avg_mul_left]
      apply Probability.avg_eq_of_const
      intro x
      ring
    _ = _ := by rw [← tensorFourierCoeff_eq_avg_mul_character]; ring

/-- Positive spectral correlation survives the exact polynomial cutoff. -/
theorem softTensorProjection_correlation_ge {p q r : ℕ}
    (Gamma : Finset (TensorSpace p q r)) (f : TensorSpace p q r → ℝ)
    (hGamma : ∀ A ∈ Gamma, 4 < (tensorFlattenU p q r A).rank ∧
      4 < (tensorFlattenV p q r A).rank ∧ 4 < (tensorFlattenUV p q r A).rank) :
    (1 / 64 : ℝ) * (∑ A ∈ Gamma, tensorFourierCoeff f A ^ 2) ≤
      Probability.avg (fun x => f x * softTensorProjection Gamma f x) := by
  rw [softTensorProjection_correlation, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  obtain ⟨hu, hv, hr⟩ := hGamma A hA
  exact mul_le_mul_of_nonneg_right (tensorSoftMultiplier_high A hu hv hr).1 (sq_nonneg _)

/-- Section 5, Corollary 5.4: the original indicator's energy forces a fourth
moment of the softened projection, without comparing sharp and soft moments. -/
theorem softTensorProjection_fourth_moment_ge {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (Gamma : Finset (TensorSpace p q r))
    (hGamma : ∀ A ∈ Gamma, 4 < (tensorFlattenU p q r A).rank ∧
      4 < (tensorFlattenV p q r A).rank ∧ 4 < (tensorFlattenUV p q r A).rank)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) (hmu : 0 < Probability.avg (Probability.boolIndicator S))
    (henergy : kappa * Probability.avg (Probability.boolIndicator S) ≤
      ∑ A ∈ Gamma, tensorFourierCoeff (Probability.boolIndicator S) A ^ 2) :
    kappa ^ 4 / 64 ^ 4 * Probability.avg (Probability.boolIndicator S) ≤
      Probability.avg (fun x => softTensorProjection Gamma (Probability.boolIndicator S) x ^ 4) := by
  have hc := softTensorProjection_correlation_ge Gamma (Probability.boolIndicator S) hGamma
  have hscaled := mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 1 / 64)
  have hret : (kappa / 64) * Probability.avg (Probability.boolIndicator S) ≤
      Probability.avg (fun x => Probability.boolIndicator S x *
        softTensorProjection Gamma (Probability.boolIndicator S) x) := by linarith
  have h := Probability.kappa_pow_four_mul_density_le_avg_pow_four S
    (softTensorProjection Gamma (Probability.boolIndicator S)) (kappa / 64)
    (by positivity) hmu hret
  rw [div_pow] at h
  exact h

end Grassmann.BilinearForms
