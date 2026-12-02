import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Borell.BivariateIBP.Arithmetic

/-!
# Polynomial growth of the derivative of `f · ∂_i g`

If `f`, `∇f`, `∇g` and `∇²g` have polynomial growth, so does the derivative of
`x ↦ f x * gradient' g x i`, by the product rule.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-- Polynomial growth of the derivative of `x ↦ f x * gradient' g x i`.

If `f` is `C¹`, `g` is `C²`, and `f`, `fderiv f`, `fderiv g` and `iteratedFDeriv ℝ 2 g` are bounded
by `C (1 + ‖z‖^m)` (with their own constants and exponents), then so is
`fderiv (fun x => f x * gradient' g x i)`, with constant `16 (Cf' Cg_grad + Cf Cg')` and exponent
`max (mf' + mg_grad) (mf + mg')`.

The proof uses the product rule
  `fderiv (f * g_i) = f • fderiv g_i + g_i • fderiv f`
and bounds each term. -/
lemma fderiv_mul_gradient'_polynomial_growth
    {f g : (Fin n → ℝ) → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hg_diff : ContDiff ℝ 2 g)
    {Cf mf Cf' mf' Cg_grad mg_grad Cg' mg' : ℝ}
    (hCf_pos : 0 < Cf) (hmf_nn : 0 ≤ mf)
    (hCf'_pos : 0 < Cf') (hmf'_nn : 0 ≤ mf')
    (hCg_grad_pos : 0 < Cg_grad) (hmg_grad_nn : 0 ≤ mg_grad)
    (hCg'_pos : 0 < Cg') (hmg'_nn : 0 ≤ mg')
    (hf_bound : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖^mf))
    (hf'_bound : ∀ z, ‖fderiv ℝ f z‖ ≤ Cf' * (1 + ‖z‖^mf'))
    (hg_grad_bound : ∀ z, ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad))
    (hg'_bound : ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ Cg' * (1 + ‖z‖^mg'))
    (i : Fin n) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖fderiv ℝ (fun x => f x * gradient' g x i) z‖ ≤ C * (1 + ‖z‖^m) := by
  use 16 * (Cf' * Cg_grad + Cf * Cg')
  use max (mf' + mg_grad) (mf + mg')
  refine ⟨by positivity, le_max_iff.mpr (Or.inl (by positivity)), fun z => ?_⟩

  have hf_diff_at : DifferentiableAt ℝ f z := hf_diff.differentiable (by norm_num) z
  have hg_grad_diff : Differentiable ℝ (fun x => gradient' g x i) := differentiable_gradient' g hg_diff i
  have hg_grad_diff_at : DifferentiableAt ℝ (fun x => gradient' g x i) z := hg_grad_diff z
  have h_fg_diff_at : DifferentiableAt ℝ (fun x => f x * gradient' g x i) z :=
    hf_diff_at.mul hg_grad_diff_at

  -- |∂_i g| ≤ ‖fderiv g‖
  have h_grad_bound : ∀ y, ‖gradient' g y i‖ ≤ ‖fderiv ℝ g y‖ := fun y => by
    have h_diff_g : DifferentiableAt ℝ g y :=
      (hg_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
    exact norm_gradient'_le_norm_fderiv g y h_diff_g i

  -- Product rule: fderiv (f * g') z = f z • fderiv g' z + g'(z) • fderiv f z
  have h_fderiv_prod : fderiv ℝ (fun x => f x * gradient' g x i) z =
      f z • fderiv ℝ (fun x => gradient' g x i) z +
      gradient' g z i • fderiv ℝ f z :=
    fderiv_mul hf_diff_at hg_grad_diff_at
  rw [h_fderiv_prod]

  calc ‖f z • fderiv ℝ (fun x => gradient' g x i) z + gradient' g z i • fderiv ℝ f z‖
      ≤ ‖f z • fderiv ℝ (fun x => gradient' g x i) z‖ +
        ‖gradient' g z i • fderiv ℝ f z‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖fderiv ℝ (fun x => gradient' g x i) z‖ +
        ‖gradient' g z i‖ * ‖fderiv ℝ f z‖ := by
        apply add_le_add <;> simp only [norm_smul, le_refl]
    _ ≤ (Cf * (1 + ‖z‖^mf)) * (Cg' * (1 + ‖z‖^mg')) +
        (Cg_grad * (1 + ‖z‖^mg_grad)) * (Cf' * (1 + ‖z‖^mf')) := by
        apply add_le_add
        -- First term: ‖f z‖ ‖fderiv (∂_i g) z‖ ≤ Cf (1 + ‖z‖^mf) · Cg' (1 + ‖z‖^mg')
        · apply mul_le_mul (hf_bound z)
          calc ‖fderiv ℝ (fun x => gradient' g x i) z‖
              ≤ ‖iteratedFDeriv ℝ 2 g z‖ := norm_fderiv_gradient'_le_iteratedFDeriv g hg_diff z i
            _ ≤ Cg' * (1 + ‖z‖^mg') := hg'_bound z
          apply norm_nonneg
          positivity
        -- Second term: ‖∂_i g z‖ ‖fderiv f z‖ ≤ Cg_grad (1 + ‖z‖^mg_grad) · Cf' (1 + ‖z‖^mf')
        · apply mul_le_mul
          calc ‖gradient' g z i‖ ≤ ‖fderiv ℝ g z‖ := h_grad_bound z
            _ ≤ Cg_grad * (1 + ‖z‖^mg_grad) := hg_grad_bound z
          exact hf'_bound z
          apply norm_nonneg
          positivity
    _ ≤ 16 * (Cf' * Cg_grad + Cf * Cg') * (1 + ‖z‖^max (mf' + mg_grad) (mf + mg')) := by
        -- (1 + ‖z‖^a)(1 + ‖z‖^b) ≤ 4 (1 + ‖z‖^(a+b)) (`polyGrowthProductExponentSumBoundNorm`)
        have h1 : Cf * Cg' * ((1 + ‖z‖^mf) * (1 + ‖z‖^mg')) ≤
            4 * Cf * Cg' * (1 + ‖z‖^(mf + mg')) := by
          calc Cf * Cg' * ((1 + ‖z‖^mf) * (1 + ‖z‖^mg'))
              ≤ Cf * Cg' * (4 * (1 + ‖z‖^(mf + mg'))) := by
                apply mul_le_mul_of_nonneg_left
                  (polyGrowthProductExponentSumBoundNorm hmf_nn hmg'_nn z)
                  (by positivity)
            _ = 4 * Cf * Cg' * (1 + ‖z‖^(mf + mg')) := by ring
        have h2 : Cg_grad * Cf' * ((1 + ‖z‖^mg_grad) * (1 + ‖z‖^mf')) ≤
            4 * Cg_grad * Cf' * (1 + ‖z‖^(mg_grad + mf')) := by
          calc Cg_grad * Cf' * ((1 + ‖z‖^mg_grad) * (1 + ‖z‖^mf'))
              ≤ Cg_grad * Cf' * (4 * (1 + ‖z‖^(mg_grad + mf'))) := by
                apply mul_le_mul_of_nonneg_left
                  (polyGrowthProductExponentSumBoundNorm hmg_grad_nn hmf'_nn z)
                  (by positivity)
            _ = 4 * Cg_grad * Cf' * (1 + ‖z‖^(mg_grad + mf')) := by ring
        let m_final := max (mf + mg') (mf' + mg_grad)
        have hm_final_nn : 0 ≤ m_final := le_max_of_le_left (by positivity)
        have h_poly_bound : 1 + ‖z‖^(mf + mg') + (1 + ‖z‖^(mf' + mg_grad)) ≤
            4 * (1 + ‖z‖^m_final) := by
          simp only [m_final]
          exact poly_sum_le_max (by positivity) (by positivity) (norm_nonneg z)
        calc (Cf * (1 + ‖z‖^mf)) * (Cg' * (1 + ‖z‖^mg')) +
              (Cg_grad * (1 + ‖z‖^mg_grad)) * (Cf' * (1 + ‖z‖^mf'))
            = Cf * Cg' * ((1 + ‖z‖^mf) * (1 + ‖z‖^mg')) +
              Cg_grad * Cf' * ((1 + ‖z‖^mg_grad) * (1 + ‖z‖^mf')) := by ring
          _ ≤ 4 * Cf * Cg' * (1 + ‖z‖^(mf + mg')) +
              4 * Cg_grad * Cf' * (1 + ‖z‖^(mg_grad + mf')) := add_le_add h1 h2
          _ = 4 * Cf * Cg' * (1 + ‖z‖^(mf + mg')) +
              4 * Cg_grad * Cf' * (1 + ‖z‖^(mf' + mg_grad)) := by ring_nf
          _ ≤ 4 * max (Cf * Cg') (Cg_grad * Cf') * (1 + ‖z‖^(mf + mg')) +
              4 * max (Cf * Cg') (Cg_grad * Cf') * (1 + ‖z‖^(mf' + mg_grad)) := by
              apply add_le_add
              · have h_coef : Cf * Cg' ≤ max (Cf * Cg') (Cg_grad * Cf') := le_max_left _ _
                calc 4 * Cf * Cg' * (1 + ‖z‖^(mf + mg'))
                    = 4 * (Cf * Cg') * (1 + ‖z‖^(mf + mg')) := by ring
                  _ ≤ 4 * max (Cf * Cg') (Cg_grad * Cf') * (1 + ‖z‖^(mf + mg')) := by
                      apply mul_le_mul_of_nonneg_right
                      · apply mul_le_mul_of_nonneg_left h_coef (by norm_num : (0 : ℝ) ≤ 4)
                      · positivity
              · have h_coef : Cg_grad * Cf' ≤ max (Cf * Cg') (Cg_grad * Cf') := le_max_right _ _
                calc 4 * Cg_grad * Cf' * (1 + ‖z‖^(mf' + mg_grad))
                    = 4 * (Cg_grad * Cf') * (1 + ‖z‖^(mf' + mg_grad)) := by ring
                  _ ≤ 4 * max (Cf * Cg') (Cg_grad * Cf') * (1 + ‖z‖^(mf' + mg_grad)) := by
                      apply mul_le_mul_of_nonneg_right
                      · apply mul_le_mul_of_nonneg_left h_coef (by norm_num : (0 : ℝ) ≤ 4)
                      · positivity
          _ = 4 * max (Cf * Cg') (Cg_grad * Cf') *
              ((1 + ‖z‖^(mf + mg')) + (1 + ‖z‖^(mf' + mg_grad))) := by ring
          _ ≤ 4 * max (Cf * Cg') (Cg_grad * Cf') * (4 * (1 + ‖z‖^m_final)) := by
              apply mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
          _ = 16 * max (Cf * Cg') (Cg_grad * Cf') * (1 + ‖z‖^m_final) := by ring
          _ ≤ 16 * (Cf * Cg' + Cf' * Cg_grad) * (1 + ‖z‖^m_final) := by
              have h_coef_nn : 0 ≤ Cf * Cg' + Cf' * Cg_grad := by
                apply add_nonneg <;> apply mul_nonneg <;> exact le_of_lt (by assumption)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16)
              have h1 : Cf * Cg' ≤ Cf * Cg' + Cf' * Cg_grad :=
                le_add_of_nonneg_right (mul_nonneg (le_of_lt hCf'_pos) (le_of_lt hCg_grad_pos))
              have h2 : Cg_grad * Cf' ≤ Cf * Cg' + Cf' * Cg_grad := by
                rw [mul_comm Cg_grad Cf']
                exact le_add_of_nonneg_left (mul_nonneg (le_of_lt hCf_pos) (le_of_lt hCg'_pos))
              exact max_le h1 h2
          _ = 16 * (Cf' * Cg_grad + Cf * Cg') * (1 + ‖z‖^max (mf' + mg_grad) (mf + mg')) := by
              have hm : m_final = max (mf' + mg_grad) (mf + mg') := max_comm _ _
              simp only [add_comm (Cf * Cg'), hm]

end Gaussian
