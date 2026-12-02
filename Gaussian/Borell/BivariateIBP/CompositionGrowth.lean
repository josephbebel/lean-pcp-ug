import Gaussian.Borell.BivariateIBP.ArithmeticHelpers
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Differentiability and growth of `F(x, ρx + σz)`

For a jointly differentiable `F` of polynomial growth, the composition
`G(x, z) = F(x, ρx + σz)` is differentiable in `x` and has polynomial growth in `x` for each
fixed `z`. These are the hypotheses of Gaussian integration by parts in `x` used in the
bivariate step of the proof of Borell's inequality.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- G(x, z) = F(x, ρx + σz) is differentiable in x for each fixed z,
    provided F is jointly differentiable. -/
lemma G_differentiable {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {ρ σ : ℝ}
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (z : Fin n → ℝ) :
    Differentiable ℝ (fun x => F x (fun j => ρ * x j + σ * z j)) := by
  let uncurry_F := fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2
  let ψ : (Fin n → ℝ) → ((Fin n → ℝ) × (Fin n → ℝ)) := fun x => (x, fun j => ρ * x j + σ * z j)
  have h_eq : (fun x => F x (fun j => ρ * x j + σ * z j)) = fun x => uncurry_F (ψ x) := by
    ext x; rfl
  rw [h_eq]
  apply Differentiable.comp hF_joint
  apply Differentiable.prodMk
  · exact differentiable_id
  · apply Differentiable.add
    · exact differentiable_id.const_smul ρ
    · exact differentiable_const _

/-- If `‖F x y‖ ≤ C_F (1 + ‖x‖^{m_F} + ‖y‖^{m_F})` with `C_F > 0` and `m_F ≥ 0`, then for each
fixed `z` there are `C' > 0` and `m' ≥ 0` with `‖F(x, ρx + σz)‖ ≤ C' (1 + ‖x‖^{m'})` for all `x`.
-/
lemma G_growth_bound {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {ρ σ : ℝ}
    {C_F m_F : ℝ} (hC_F_pos : 0 < C_F) (hm_F_nn : 0 ≤ m_F)
    (hF_bound : ∀ x y, ‖F x y‖ ≤ C_F * (1 + ‖x‖^m_F + ‖y‖^m_F))
    (z : Fin n → ℝ) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖F x (fun j => ρ * x j + σ * z j)‖ ≤ C' * (1 + ‖x‖^m') := by
  let K := |ρ| + |σ| * ‖z‖ + 1
  use C_F * (1 + K^m_F) * 3, m_F
  constructor
  · have hK_pos : 0 < K := by simp only [K]; positivity
    positivity
  constructor
  · exact hm_F_nn
  · intro x
    have h1 := hF_bound x (fun j => ρ * x j + σ * z j)
    have h_y_norm : ‖fun j => ρ * x j + σ * z j‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ :=
      y_pointwise_norm_bound ρ σ x z
    have hK_ge : K ≥ 1 := le_add_of_nonneg_left (by positivity : 0 ≤ |ρ| + |σ| * ‖z‖)
    have hK_pos : 0 < K := K_pos ρ σ z
    have h_y_pow : ‖fun j => ρ * x j + σ * z j‖^m_F ≤ K^m_F * (1 + ‖x‖^m_F) := by
      have h_ab : |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ K * max 1 ‖x‖ := by
        by_cases hx : ‖x‖ ≤ 1
        · have h1' : |ρ| * ‖x‖ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg ρ)
          have h2 : |ρ| * 1 + |σ| * ‖z‖ ≤ K := by simp only [K]; linarith [abs_nonneg ρ]
          have h3 : K ≤ K * max 1 ‖x‖ := by
            have : max 1 ‖x‖ = 1 := max_eq_left hx
            rw [this, mul_one]
          linarith
        · push Not at hx
          have h1' : |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * ‖x‖ := by
            have hx1 : 1 ≤ ‖x‖ := le_of_lt hx
            have hσz : |σ| * ‖z‖ ≤ |σ| * ‖z‖ * ‖x‖ := le_mul_of_one_le_right (by positivity) hx1
            linarith [abs_nonneg ρ, hσz]
          have h2 : K * ‖x‖ ≤ K * max 1 ‖x‖ := by
            apply mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (le_of_lt hK_pos)
          linarith
      have h_y_le : ‖fun j => ρ * x j + σ * z j‖ ≤ K * max 1 ‖x‖ := le_trans h_y_norm h_ab
      have h_max_pos : 0 ≤ max 1 ‖x‖ := le_max_of_le_left (by norm_num : (0:ℝ) ≤ 1)
      calc ‖fun j => ρ * x j + σ * z j‖^m_F
          ≤ (K * max 1 ‖x‖)^m_F := by
            apply Real.rpow_le_rpow (norm_nonneg _) h_y_le hm_F_nn
        _ = K^m_F * (max 1 ‖x‖)^m_F := by
            rw [Real.mul_rpow (le_of_lt hK_pos) h_max_pos]
        _ ≤ K^m_F * (1 + ‖x‖^m_F) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hK_pos) m_F)
            by_cases hx : ‖x‖ ≤ 1
            · calc (max 1 ‖x‖)^m_F = 1^m_F := by rw [max_eq_left hx]
                _ = 1 := Real.one_rpow m_F
                _ ≤ 1 + ‖x‖^m_F := by linarith [Real.rpow_nonneg (norm_nonneg x) m_F]
            · push Not at hx
              calc (max 1 ‖x‖)^m_F = ‖x‖^m_F := by rw [max_eq_right (le_of_lt hx)]
                _ ≤ 1 + ‖x‖^m_F := by linarith
    have h_K_rpow_nn : 0 ≤ K^m_F := Real.rpow_nonneg (le_of_lt hK_pos) m_F
    have h_x_rpow_nn : 0 ≤ ‖x‖^m_F := Real.rpow_nonneg (norm_nonneg x) m_F
    have h_algebra : 1 + ‖x‖^m_F + K^m_F * (1 + ‖x‖^m_F) = (1 + K^m_F) * (1 + ‖x‖^m_F) := by ring
    calc ‖F x (fun j => ρ * x j + σ * z j)‖
        ≤ C_F * (1 + ‖x‖^m_F + ‖fun j => ρ * x j + σ * z j‖^m_F) := h1
      _ ≤ C_F * (1 + ‖x‖^m_F + K^m_F * (1 + ‖x‖^m_F)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_F_pos)
          linarith
      _ = C_F * ((1 + K^m_F) * (1 + ‖x‖^m_F)) := by rw [h_algebra]
      _ = C_F * (1 + K^m_F) * (1 + ‖x‖^m_F) := by ring
      _ ≤ C_F * (1 + K^m_F) * 3 * (1 + ‖x‖^m_F) := by
          have hprod : 0 ≤ C_F * (1 + K^m_F) * (1 + ‖x‖^m_F) := by positivity
          calc C_F * (1 + K^m_F) * (1 + ‖x‖^m_F)
              ≤ 3 * (C_F * (1 + K^m_F) * (1 + ‖x‖^m_F)) :=
                le_mul_of_one_le_of_nonneg' 3 _ (by norm_num) hprod
            _ = C_F * (1 + K^m_F) * 3 * (1 + ‖x‖^m_F) := by ring

end Gaussian
