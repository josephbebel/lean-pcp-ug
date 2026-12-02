import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
import Gaussian.Borell.J.Range
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Gaussian.Borell.RtPath.CoeffAlgebra

/-!
# Norm and constant bounds along the `R_t` path

Coordinate norm bounds by `Σⱼ (‖xⱼ‖ + ‖yⱼ‖)`, the inequalities
`1 + x^k ≤ (1 + x)^k ≤ 2^k (1 + x^k)`, and uniform bounds on the Ornstein–Uhlenbeck
derivative constants.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- `‖x‖ ≤ Σᵢ (‖xᵢ‖ + ‖yᵢ‖)` for the vector `x` of first coordinates of `xy`. -/
lemma x_coords_norm_le_sum (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).1‖ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  have h_sum_nonneg : 0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
    apply Finset.sum_nonneg; intro i _; linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]
  refine (pi_norm_le_iff_of_nonneg h_sum_nonneg).2 ?_
  intro i
  have h_term : ‖(xy i).1‖ ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := by linarith [norm_nonneg (xy i).2]
  have h_sum : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖(xy j).1‖ + ‖(xy j).2‖)
      (fun j _ => by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2]) (Finset.mem_univ i)
  exact h_term.trans h_sum

/-- `‖y‖ ≤ Σᵢ (‖xᵢ‖ + ‖yᵢ‖)` for the vector `y` of second coordinates of `xy`. -/
lemma y_coords_norm_le_sum (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).2‖ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  have h_sum_nonneg : 0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
    apply Finset.sum_nonneg; intro i _; linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]
  refine (pi_norm_le_iff_of_nonneg h_sum_nonneg).2 ?_
  intro i
  have h_term : ‖(xy i).2‖ ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := by linarith [norm_nonneg (xy i).1]
  have h_sum : ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖(xy j).1‖ + ‖(xy j).2‖)
      (fun j _ => by linarith [norm_nonneg (xy j).1, norm_nonneg (xy j).2]) (Finset.mem_univ i)
  exact h_term.trans h_sum

/-- `0 ≤ Σᵢ (‖xᵢ‖ + ‖yᵢ‖)`. -/
lemma sum_norms_nonneg (xy : Fin n → ℝ × ℝ) :
    0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  apply Finset.sum_nonneg; intro i _; linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]

/-- `1 ≤ 1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖)`. -/
lemma one_add_sum_norms_ge_one (xy : Fin n → ℝ × ℝ) :
    1 ≤ 1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  linarith [sum_norms_nonneg xy]

/-- `0 ≤ 1 + Σᵢ (‖xᵢ‖ + ‖yᵢ‖)`. -/
lemma one_add_sum_norms_nonneg (xy : Fin n → ℝ × ℝ) :
    0 ≤ 1 + ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  linarith [sum_norms_nonneg xy]

/-- `1 + x^k ≤ (1 + x)^k` for `x ≥ 0` and real `k ≥ 1`. -/
lemma one_add_rpow_le (x : ℝ) (hx : 0 ≤ x) (k : ℝ) (hk : 1 ≤ k) :
    1 + x^k ≤ (1 + x)^k := by
  have h := Real.add_rpow_le_rpow_add (by linarith : 0 ≤ (1 : ℝ)) hx hk
  simpa [Real.one_rpow] using h

/-- For `0 ≤ mf ≤ m` and `|ρ_s| ≤ 1`: `1 + 2^mf + 2^mf |ρ_s|^mf ≤ 1 + 2·2^m`, bounding the
constant `C0f` of the Ornstein–Uhlenbeck derivative bound uniformly in `s`. -/
lemma C0_le_C0_max (m mf : ℝ) (hmf_nonneg : 0 ≤ mf) (hmf_le : mf ≤ m) (ρ_s : ℝ)
    (hρ_s_le_one : |ρ_s| ≤ 1) :
    1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf ≤ 1 + 2 * (2 : ℝ)^m := by
  have hpow_le : (2 : ℝ)^mf ≤ (2 : ℝ)^m := by
    have h_base : 1 ≤ (2 : ℝ) := by norm_num
    exact Real.rpow_le_rpow_of_exponent_le h_base hmf_le
  have hρpow_le : |ρ_s|^mf ≤ 1 := Real.rpow_le_one (abs_nonneg _) hρ_s_le_one hmf_nonneg
  have h1 : 1 + (2 : ℝ)^mf + (2 : ℝ)^mf * |ρ_s|^mf ≤ 1 + (2 : ℝ)^mf + (2 : ℝ)^mf := by
    have hmul : (2 : ℝ)^mf * |ρ_s|^mf ≤ (2 : ℝ)^mf := by
      have h0 : 0 ≤ (2 : ℝ)^mf := Real.rpow_nonneg (by linarith : 0 ≤ (2 : ℝ)) mf
      simpa using (mul_le_mul_of_nonneg_left hρpow_le h0)
    linarith [hmul]
  linarith [hpow_le]

/-- For `0 ≤ mf ≤ m`: `E[1 + ‖Z‖^(mf+1)] ≤ 2 E[1 + ‖Z‖^(m+1)]` for a standard Gaussian vector
`Z` in `ℝⁿ`, via the pointwise bound `1 + r^(mf+1) ≤ 2 (1 + r^(m+1))`. -/
lemma Cz_le_two_Cz_max (m mf : ℝ) (hmf_nonneg : 0 ≤ mf) (hmf_le : mf ≤ m)
    (hm_nonneg' : 0 ≤ m + 1) :
    let γn' := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Czf := ∫ z, (1 + ‖z‖ ^ (mf + 1)) ∂γn'
    let Cz_max := ∫ z, (1 + ‖z‖^(m + 1)) ∂γn'
    Czf ≤ 2 * Cz_max := by
  intro γn' Czf Cz_max
  have h_point : ∀ z : Fin n → ℝ, 1 + ‖z‖^(mf + 1) ≤ 2 * (1 + ‖z‖^(m + 1)) := by
    intro z
    have hmf_le' : mf + 1 ≤ m + 1 := by linarith
    have hmf_nonneg' : 0 ≤ mf + 1 := by linarith
    have hpow_le : ‖z‖^(mf + 1) ≤ 1 + ‖z‖^(m + 1) := by
      by_cases hz : ‖z‖ ≤ 1
      · have hpow_le_one : ‖z‖^(mf + 1) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz hmf_nonneg'
        have h2 : (1 : ℝ) ≤ 1 + ‖z‖^(m + 1) := by
          have hpow_nonneg : 0 ≤ ‖z‖^(m + 1) := Real.rpow_nonneg (norm_nonneg _) _
          linarith [hpow_nonneg]
        exact le_trans hpow_le_one h2
      · have hz1 : 1 ≤ ‖z‖ := le_of_not_ge hz
        have hpow_le' : ‖z‖^(mf + 1) ≤ ‖z‖^(m + 1) := Real.rpow_le_rpow_of_exponent_le hz1 hmf_le'
        have h2 : ‖z‖^(m + 1) ≤ 1 + ‖z‖^(m + 1) := by
          have hpow_nonneg : 0 ≤ ‖z‖^(m + 1) := Real.rpow_nonneg (norm_nonneg _) _
          linarith [hpow_nonneg]
        exact le_trans hpow_le' h2
    have hpow_nonneg : 0 ≤ ‖z‖^(m + 1) := Real.rpow_nonneg (norm_nonneg _) _
    linarith [hpow_le, hpow_nonneg]
  have h_nonneg : 0 ≤ᵐ[γn'] fun z => (1 + ‖z‖^(mf + 1)) := ae_of_all _ (fun z => by
    have : 0 ≤ ‖z‖^(mf + 1) := Real.rpow_nonneg (norm_nonneg _) _
    exact add_nonneg (by linarith : 0 ≤ (1 : ℝ)) this)
  have h_le : (fun z => 1 + ‖z‖^(mf + 1)) ≤ᵐ[γn'] fun z => 2 * (1 + ‖z‖^(m + 1)) := ae_of_all _ h_point
  have h_int : Integrable (fun z => 2 * (1 + ‖z‖^(m + 1))) γn' := by
    simpa [γn'] using polynomial_times_gaussian_integrable (n := n) (C := 2) (m := m + 1) hm_nonneg'
  have h_int_le := MeasureTheory.integral_mono_of_nonneg h_nonneg h_int h_le
  calc Czf ≤ ∫ z, 2 * (1 + ‖z‖^(m + 1)) ∂γn' := h_int_le
    _ = 2 * Cz_max := by
      simpa [Cz_max] using
        (MeasureTheory.integral_const_mul (μ := γn') (r := (2 : ℝ))
          (f := fun z => 1 + ‖z‖^(m + 1)))

/-- `E[1 + ‖Z‖^(m+1)] ≥ 0` for a standard Gaussian vector `Z` in `ℝⁿ`. -/
lemma Cz_max_nonneg (m : ℝ) :
    let γn_unif := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    0 ≤ ∫ z, (1 + ‖z‖^(m + 1)) ∂γn_unif := by
  intro γn_unif
  apply MeasureTheory.integral_nonneg
  intro z
  have : 0 ≤ ‖z‖^(m + 1) := Real.rpow_nonneg (norm_nonneg _) _
  exact add_nonneg (by linarith : 0 ≤ (1 : ℝ)) this

/-- `(1 + x)^k ≤ 2^k (1 + x^k)` for `x ≥ 0` and real `k ≥ 0`. -/
lemma one_add_rpow_le_two_pow_mul (x : ℝ) (hx : 0 ≤ x) (k : ℝ) (hk : 0 ≤ k) :
    (1 + x)^k ≤ (2 : ℝ)^k * (1 + x^k) := by
  by_cases hx1 : x ≤ 1
  · -- Case x ≤ 1: (1 + x)^k ≤ 2^k and 1 ≤ 1 + x^k
    have h1 : (1 + x)^k ≤ (2 : ℝ)^k := by
      have h1x : 1 + x ≤ 2 := by linarith
      exact Real.rpow_le_rpow (by linarith) h1x hk
    have h2 : (2 : ℝ)^k ≤ (2 : ℝ)^k * (1 + x^k) := by
      have h_rpow_nn : 0 ≤ x^k := Real.rpow_nonneg hx _
      have h_one_le : (1 : ℝ) ≤ 1 + x^k := by linarith
      have h_2pow_nn : 0 ≤ (2 : ℝ)^k := Real.rpow_nonneg (by norm_num) _
      nlinarith
    exact h1.trans h2
  · -- Case x > 1: (1 + x)^k ≤ (2x)^k = 2^k * x^k ≤ 2^k * (1 + x^k)
    have hx1' : 1 < x := lt_of_not_ge hx1
    have h1 : 1 + x ≤ 2 * x := by linarith
    have h2 : (1 + x)^k ≤ (2 * x)^k := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + x) h1 hk
    have h3 : (2 * x)^k = (2 : ℝ)^k * x^k := Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hx
    have h4 : (2 : ℝ)^k * x^k ≤ (2 : ℝ)^k * (1 + x^k) := by
      have h_2pow_nn : 0 ≤ (2 : ℝ)^k := Real.rpow_nonneg (by norm_num) _
      have h_rpow_nn : 0 ≤ x^k := Real.rpow_nonneg hx _
      nlinarith
    calc (1 + x)^k ≤ (2 * x)^k := h2
      _ = (2 : ℝ)^k * x^k := h3
      _ ≤ (2 : ℝ)^k * (1 + x^k) := h4


end Gaussian
