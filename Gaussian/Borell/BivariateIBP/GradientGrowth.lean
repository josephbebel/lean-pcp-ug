import Gaussian.Borell.BivariateIBP.ArithmeticHelpers
import Gaussian.Borell.BivariateIBP.CompositionGrowth
import Gaussian.Borell.BivariateIBP.GradientAffine

/-!
# Gradient growth of `F(x, ρx + σz)`

If the partial gradients of `F` have polynomial growth, then for each fixed `z` the derivative
in `x` of `G(x, z) = F(x, ρx + σz)` has polynomial growth in `x`.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- Gradient growth for `G(x, z) = F(x, ρx + σz)`: if the two partial gradients of `F` are
    bounded by `C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad)`, then for fixed `z` there exist
    `C' > 0` and `m' ≥ 0` with `‖fderiv G(·, z) x‖ ≤ C' * (1 + ‖x‖^m')` for all `x`. -/
lemma G_gradient_growth_bound {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {ρ σ : ℝ}
    (hF_diff_x : ∀ y, Differentiable ℝ (fun x => F x y))
    (hF_diff_y : ∀ x, Differentiable ℝ (fun y => F x y))
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    {C_grad m_grad : ℝ} (hC_grad_pos : 0 < C_grad) (hm_grad_nn : 0 ≤ m_grad)
    (hF_grad_bound : ∀ x y i, ‖gradient' (fun x' => F x' y) x i‖ +
        ‖gradient' (fun y' => F x y') y i‖ ≤ C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad))
    (z : Fin n → ℝ) :
    let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => F x (fun j => ρ * x j + σ * z j)
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖fderiv ℝ (fun x' => G x' z) x‖ ≤ C' * (1 + ‖x‖^m') := by
  intro G
  let K := |ρ| + |σ| * ‖z‖ + 1
  use C_grad * (1 + |ρ|) * (1 + K^m_grad) * 4 * (Nat.card (Fin n) + 1), m_grad
  refine ⟨?_, hm_grad_nn, ?_⟩
  · have hK_pos : 0 < K := K_pos ρ σ z
    positivity
  · intro x
    have hK_pos' : 0 < K := K_pos ρ σ z
    let y := fun j => ρ * x j + σ * z j
    have h_y_norm : ‖y‖ ≤ K * max 1 ‖x‖ := by
      have h_basic : ‖y‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
        simp only [y]; exact y_pointwise_norm_bound ρ σ x z
      by_cases hx : ‖x‖ ≤ 1
      · have h1 : |ρ| * ‖x‖ ≤ |ρ| := abs_mul_le ρ x hx
        simp only [max_eq_left hx, mul_one]; linarith [abs_nonneg ρ]
      · push Not at hx
        have h_x_ge_1 : 1 ≤ ‖x‖ := le_of_lt hx
        have h_σz_bound : |σ| * ‖z‖ ≤ |σ| * ‖z‖ * ‖x‖ :=
          le_mul_of_one_le_right (by positivity) h_x_ge_1
        have h1 : |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ K * ‖x‖ := by
          calc |ρ| * ‖x‖ + |σ| * ‖z‖
              ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ * ‖x‖ := by linarith
            _ = (|ρ| + |σ| * ‖z‖) * ‖x‖ := by ring
            _ ≤ (|ρ| + |σ| * ‖z‖ + 1) * ‖x‖ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg x); linarith
            _ = K * ‖x‖ := by rfl
        have h2 : K * ‖x‖ ≤ K * max 1 ‖x‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hK_pos')
        linarith
    have h_grad_bound : ∀ j, |gradient' (fun x' => G x' z) x j| ≤
        (1 + |ρ|) * C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad) := fun j => by
      have h := hF_grad_bound x y j
      have h_grad_eq := gradient_affine_composition F ρ σ x z j hF_diff_x hF_diff_y hF_joint
      rw [h_grad_eq]
      have h_tri : |gradient' (fun x' => F x' y) x j + ρ * gradient' (fun y' => F x y') y j| ≤
          |gradient' (fun x' => F x' y) x j| + |ρ| * |gradient' (fun y' => F x y') y j| := by
        calc |gradient' (fun x' => F x' y) x j + ρ * gradient' (fun y' => F x y') y j|
            ≤ |gradient' (fun x' => F x' y) x j| + |ρ * gradient' (fun y' => F x y') y j| := abs_add_le _ _
          _ = |gradient' (fun x' => F x' y) x j| + |ρ| * |gradient' (fun y' => F x y') y j| := by rw [abs_mul]
      calc |gradient' (fun x' => F x' y) x j + ρ * gradient' (fun y' => F x y') y j|
          ≤ |gradient' (fun x' => F x' y) x j| + |ρ| * |gradient' (fun y' => F x y') y j| := h_tri
        _ ≤ ‖gradient' (fun x' => F x' y) x j‖ + |ρ| * ‖gradient' (fun y' => F x y') y j‖ := by
            simp only [Real.norm_eq_abs]; exact le_refl _
        _ ≤ (1 + |ρ|) * (‖gradient' (fun x' => F x' y) x j‖ + ‖gradient' (fun y' => F x y') y j‖) :=
            add_abs_mul_bound ρ _ _ (norm_nonneg _) (norm_nonneg _)
        _ ≤ (1 + |ρ|) * (C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad)) := by
            apply mul_le_mul_of_nonneg_left _ (one_add_abs_nonneg ρ)
            exact h
        _ = (1 + |ρ|) * C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad) := by ring
    have h_y_pow : ‖y‖^m_grad ≤ K^m_grad * (1 + ‖x‖^m_grad) := by
      have h_max_pos : 0 ≤ max 1 ‖x‖ := le_max_of_le_left (by norm_num : (0:ℝ) ≤ 1)
      calc ‖y‖^m_grad
          ≤ (K * max 1 ‖x‖)^m_grad := by
            apply Real.rpow_le_rpow (norm_nonneg _) h_y_norm hm_grad_nn
        _ = K^m_grad * (max 1 ‖x‖)^m_grad := by
            rw [Real.mul_rpow (le_of_lt hK_pos') h_max_pos]
        _ ≤ K^m_grad * (1 + ‖x‖^m_grad) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hK_pos') _)
            by_cases hx : ‖x‖ ≤ 1
            · calc (max 1 ‖x‖)^m_grad = 1^m_grad := by rw [max_eq_left hx]
                _ = 1 := Real.one_rpow _
                _ ≤ 1 + ‖x‖^m_grad := by linarith [Real.rpow_nonneg (norm_nonneg x) m_grad]
            · push Not at hx
              calc (max 1 ‖x‖)^m_grad = ‖x‖^m_grad := by rw [max_eq_right (le_of_lt hx)]
                _ ≤ 1 + ‖x‖^m_grad := by linarith
    have h_algebra : 1 + ‖x‖^m_grad + K^m_grad * (1 + ‖x‖^m_grad) = (1 + K^m_grad) * (1 + ‖x‖^m_grad) := by ring
    have h_grad_simplified : ∀ j, |gradient' (fun x' => G x' z) x j| ≤
        (1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad) := fun j => by
      calc |gradient' (fun x' => G x' z) x j|
          ≤ (1 + |ρ|) * C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad) := h_grad_bound j
        _ ≤ (1 + |ρ|) * C_grad * (1 + ‖x‖^m_grad + K^m_grad * (1 + ‖x‖^m_grad)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = (1 + |ρ|) * C_grad * ((1 + K^m_grad) * (1 + ‖x‖^m_grad)) := by rw [h_algebra]
        _ = (1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad) := by ring
    have hG_diff := G_differentiable (ρ := ρ) (σ := σ) hF_joint z
    have h_fderiv_bound : ‖fderiv ℝ (fun x' => G x' z) x‖ ≤
        (Nat.card (Fin n) + 1) * ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) := by
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro v
      have h_diff_at := hG_diff.differentiableAt (x := x)
      have h_grad_fderiv : ∀ j, gradient' (fun x' => G x' z) x j =
          fderiv ℝ (fun x' => G x' z) x (Pi.single j (1 : ℝ)) := fun j => by
        simp only [gradient']
        have h_upd : Function.update x j (x j) = x := Function.update_eq_self j x
        have h_diff_upd : DifferentiableAt ℝ (fun t => Function.update x j t) (x j) :=
          (hasFDerivAt_update x (x j)).differentiableAt
        have h_diff_at' : DifferentiableAt ℝ (fun x' => G x' z) x := h_diff_at
        rw [fderiv_comp (x j) (by rwa [h_upd]) h_diff_upd, h_upd, fderiv_update x (x j)]
        simp only [ContinuousLinearMap.comp_apply]
        congr 1
        ext k
        simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
        split_ifs <;> rfl
      have h_eq : fderiv ℝ (fun x' => G x' z) x v = ∑ j, gradient' (fun x' => G x' z) x j * v j := by
        have hv_decomp : v = ∑ j : Fin n, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
          ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp only [ite_eq_right (hjk.symm : k ≠ j), mul_zero]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        conv_lhs => rw [hv_decomp]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [ContinuousLinearMap.map_smul]
        simp only [smul_eq_mul]
        rw [← h_grad_fderiv j, mul_comm]
      rw [h_eq]
      calc |∑ j, gradient' (fun x' => G x' z) x j * v j|
          ≤ ∑ j, |gradient' (fun x' => G x' z) x j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |gradient' (fun x' => G x' z) x j| * |v j| := by
            congr 1; ext j; exact abs_mul _ _
        _ ≤ ∑ j, ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) * |v j| := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_right (h_grad_simplified j) (abs_nonneg _)
        _ = ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) * ∑ j, |v j| := by
            rw [Finset.mul_sum]
        _ ≤ ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) * (Nat.card (Fin n) * ‖v‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc ∑ j, |v j| ≤ ∑ j, ‖v‖ := by
                  apply Finset.sum_le_sum; intro j _; exact norm_le_pi_norm v j
              _ = Nat.card (Fin n) * ‖v‖ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul, Nat.card_eq_fintype_card]
        _ = (Nat.card (Fin n)) * ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) * ‖v‖ := by ring
        _ ≤ (Nat.card (Fin n) + 1) * ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) * ‖v‖ := by
            have h1 : (0:ℝ) ≤ (1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad) := by positivity
            have h2 : 0 ≤ ‖v‖ := norm_nonneg _
            nlinarith
    calc ‖fderiv ℝ (fun x' => G x' z) x‖
        ≤ (Nat.card (Fin n) + 1) * ((1 + |ρ|) * C_grad * (1 + K^m_grad) * (1 + ‖x‖^m_grad)) := h_fderiv_bound
      _ = C_grad * (1 + |ρ|) * (1 + K^m_grad) * (Nat.card (Fin n) + 1) * (1 + ‖x‖^m_grad) := by ring
      _ ≤ C_grad * (1 + |ρ|) * (1 + K^m_grad) * 4 * (Nat.card (Fin n) + 1) * (1 + ‖x‖^m_grad) := by
          have hprod : 0 ≤ C_grad * (1 + |ρ|) * (1 + K^m_grad) * (↑(Nat.card (Fin n)) + 1) * (1 + ‖x‖^m_grad) := by positivity
          calc C_grad * (1 + |ρ|) * (1 + K^m_grad) * (↑(Nat.card (Fin n)) + 1) * (1 + ‖x‖^m_grad)
              ≤ 4 * (C_grad * (1 + |ρ|) * (1 + K^m_grad) * (↑(Nat.card (Fin n)) + 1) * (1 + ‖x‖^m_grad)) :=
                le_mul_of_one_le_of_nonneg' 4 _ (by norm_num) hprod
            _ = C_grad * (1 + |ρ|) * (1 + K^m_grad) * 4 * (↑(Nat.card (Fin n)) + 1) * (1 + ‖x‖^m_grad) := by ring

end Gaussian
