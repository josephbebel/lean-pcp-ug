import Gaussian.Hermite.Expansion.CoefficientBound
import Gaussian.NoiseStability.BorellDefs

/-!
# Smoothed half-spaces are CDFs of affine functions

For a normalized half-space `B = {x | ⟨a,x⟩ ≥ b}` with `∑ i (a i)^2 = 1`, the
Ornstein–Uhlenbeck smoothing `P_t 1_B` is `x ↦ Φ(k_t(t) * ⟨a,x⟩ - b / √(1 - e^{-2t}))`.
Choosing `b := -c * √(1 - e^{-2t})` gives `P_t 1_B(x) = Φ(k_t(t) * ⟨a,x⟩ + c)` for any `c : ℝ`
(`ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine_of_normalized`).

This identifies affine-CDF functions with slope `k_t(t)` as smoothed half-spaces, as used in
Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

lemma sqrt_one_sub_exp_neg_two_eq_exp_neg_mul_sqrt_exp_two_sub_one (t : ℝ) :
    Real.sqrt (1 - Real.exp (-(2 * t))) = Real.exp (-t) * Real.sqrt (Real.exp (2 * t) - 1) := by
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  rw [← Real.sqrt_sq (le_of_lt hρ_pos)]
  rw [← Real.sqrt_mul (sq_nonneg (Real.exp (-t))) (Real.exp (2 * t) - 1)]
  congr 1
  have h1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [h1]
  have h2 : Real.exp (-2 * t) * (Real.exp (2 * t) - 1) = 1 - Real.exp (-2 * t) := by
    rw [mul_sub, ← Real.exp_add]
    ring_nf
    simp [Real.exp_zero]
  simpa [mul_assoc] using h2.symm

lemma exp_neg_div_sqrt_one_sub_exp_neg_two_eq_k_t (t : ℝ) (ht : 0 < t) :
    Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) = k_t t := by
  -- `k_t t = 1 / √(e^{2t}-1)` and `√(1-e^{-2t}) = e^{-t} * √(e^{2t}-1)`
  have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have h_sqrt_eq :
      Real.sqrt (1 - Real.exp (-2 * t)) = Real.exp (-t) * Real.sqrt (Real.exp (2 * t) - 1) := by
    simpa [mul_assoc] using (sqrt_one_sub_exp_neg_two_eq_exp_neg_mul_sqrt_exp_two_sub_one t)
  have hneg : (-2 : ℝ) * t = -(2 * t) := by
    simp
  have h_sqrt_eq' :
      Real.sqrt (1 - Real.exp (-(2 * t))) = Real.exp (-t) * Real.sqrt (Real.exp (2 * t) - 1) := by
    simpa [hneg] using h_sqrt_eq
  have hk : k_t t = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    simp [k_t, k_t', (not_le.mpr ht)]
  calc
    Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t))
        = Real.exp (-t) / Real.sqrt (1 - Real.exp (-(2 * t))) := by
            simp [hneg]
    _ = Real.exp (-t) / (Real.exp (-t) * Real.sqrt (Real.exp (2 * t) - 1)) := by
            simp [h_sqrt_eq']
    _ = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
            field_simp [ne_of_gt hρ_pos]
    _ = k_t t := by simp [hk]

/-- For a unit vector `a`, `t > 0` and `c : ℝ`, the half-space
`B = {y | ⟨a,y⟩ ≥ -c √(1 - e^{-2t})}` satisfies `P_t 1_B(x) = Φ(k_t(t) * ⟨a,x⟩ + c)`. -/
lemma ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine_of_normalized
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (c : ℝ) (x : Fin n → ℝ) :
    let b : ℝ := -c * Real.sqrt (1 - Real.exp (-2 * t))
    let B : Set (Fin n → ℝ) := {y | ∑ i : Fin n, a i * y i ≥ b}
    ornsteinUhlenbeck' n t (gaussianIndicator B) x =
      stdNormalCDF (k_t t * (∑ i : Fin n, a i * x i) + c) := by
  intro b B
  have hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2 := by
    have : (0 : ℝ) < 1 := by norm_num
    simp [ha_norm]
  have hσ_sqrt : Real.sqrt (∑ i : Fin n, (a i) ^ 2) = 1 := by
    simp [ha_norm]

  -- the general half-space formula `ornsteinUhlenbeck_general_halfspace`
  have h_formula :=
    ornsteinUhlenbeck_general_halfspace (n := n) (t := t) (ht := ht)
      (a := a) (b := b) (hσ_pos := hσ_pos) (x := x)

  -- With `‖a‖ = 1` the CDF argument is
  --   (exp(-t) * ⟨a,x⟩ - b) / sqrt(1-exp(-2t))
  -- = (e^{-t}/√(1-e^{-2t})) * ⟨a,x⟩ + c = k_t(t) * ⟨a,x⟩ + c
  have hk : Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t)) = k_t t :=
    exp_neg_div_sqrt_one_sub_exp_neg_two_eq_k_t t ht

  have harg :
      ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
          (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-2 * t)))) =
        k_t t * (∑ i : Fin n, a i * x i) + c := by
    have hs : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 := by
      have : 0 < Real.sqrt (1 - Real.exp (-2 * t)) := by
        exact sqrt_one_sub_exp_neg_two_t_pos t ht
      exact ne_of_gt this
    have hsum :
        (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
          Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
      classical
      calc
        (∑ i : Fin n, a i * (Real.exp (-t) * x i)) =
            ∑ i : Fin n, Real.exp (-t) * (a i * x i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring_nf
        _ = Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
              simp [Finset.mul_sum]
    calc
      ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
          (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-2 * t))))
          = ((Real.exp (-t) * (∑ i : Fin n, a i * x i) + c * Real.sqrt (1 - Real.exp (-2 * t))) /
              Real.sqrt (1 - Real.exp (-2 * t))) := by
              simp [b, hσ_sqrt, hsum, sub_eq_add_neg, add_comm]
    _ = (Real.exp (-t) / Real.sqrt (1 - Real.exp (-2 * t))) * (∑ i : Fin n, a i * x i) + c := by
          field_simp [hs]
          ring_nf
          have hs2 : Real.sqrt (1 - Real.exp (-(t * 2))) ≠ 0 := by
            have ht2 : t * 2 = 2 * t := by
              simp [mul_two, two_mul]
            have hneg2 : -(t * 2) = -2 * t := by
              calc
                -(t * 2) = -(2 * t) := by simp [ht2]
                _ = (-2 : ℝ) * t := by simp
                _ = -2 * t := rfl
            simpa [hneg2] using hs
          simp [hs2]
    _ = k_t t * (∑ i : Fin n, a i * x i) + c := by
          rw [hk]

  have h_formula' :
      ornsteinUhlenbeck' n t (gaussianIndicator B) x =
        stdNormalCDF
          ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
            (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-2 * t)))) := by
    simpa [gaussianIndicator, setIndicator', B] using h_formula
  have hExp' : Real.exp (-2 * t) = Real.exp (-(2 * t)) := by
    simp
  have harg' :
      ((∑ i : Fin n, a i * (Real.exp (-t) * x i) - b) /
          (Real.sqrt (∑ i : Fin n, (a i) ^ 2) * Real.sqrt (1 - Real.exp (-(2 * t))))) =
        k_t t * (∑ i : Fin n, a i * x i) + c := by
    simpa [hExp'] using harg
  simpa [harg'] using h_formula'

end
end Gaussian.RobustBorell
