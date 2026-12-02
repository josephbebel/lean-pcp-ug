import Gaussian.Borell.RtPath.FormulaHelpers
import Gaussian.RobustBorell.FirstMoment.HalfspaceGradient
open Finset

namespace Gaussian.RobustBorell

open Classical
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Coordinate-wise gradient bounds for `v_t`

The coordinate-wise estimate `|∂ᵢ (v_t t f)(x)| ≤ k_t(t)` for `v_t t f = Φ⁻¹ ∘ P_t f`
(`abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth`), and the resulting uniform bounds
`∑ᵢ (∂ᵢ v(x) - ∂ᵢ v(y))² ≤ n (2K)²` on gradient-difference energies, and on their powers, when
`|∂ᵢ v| ≤ K`. These give the `MemLp` hypotheses of the robust Borell argument
(`Gaussian.RobustBorell.Vt.MemLp`).
-/

/--
For `t > 0` and a `C²` function `f : ℝⁿ → [0,1]` whose gradient has polynomial growth and with
`P_t f` valued in `(0,1)`, the coordinate-wise bound

`|∂ᵢ (v_t t f)(x)| ≤ k_t(t)`

holds, where `v_t t f = Φ⁻¹ ∘ P_t f` and `k_t(t) = 1/√(e^{2t} - 1)`. It follows from the
halfspace extremality bound `|∂ᵢ(P_t f)(x)| ≤ k_t(t) I(P_t f(x))`
(`HalfspaceFirstMoment.gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth`) and
`(Φ⁻¹)'(p) = 1/I(p)`. -/
lemma abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth
    {n : ℕ} (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    ∀ x i, |gradient' (v_t t f) x i| ≤ k_t t := by
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨(hf_bound x).1, (hf_bound x).2⟩
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, one_pos, le_refl 0, fun y => ?_⟩
    simp only [Real.rpow_zero]
    have h := hf y
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

  intro x i
  have hPt_mem : ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1 := hf_interior x
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := hPt_mem.1
  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := hPt_mem.2

  -- `|∂ᵢ(P_t f)(x)| ≤ k_t(t) · I(P_t f(x))`
  have h_L4 :=
    HalfspaceFirstMoment.gradient_ornsteinUhlenbeck_le_k_t_mul_gaussianIsoProfile_smooth
      f t ht hf_smooth hf_bound hf_grad_growth x i

  -- `I(P_t f x) = φ(Φ⁻¹(P_t f x))`.
  have hI_eq :
      gaussianIsoProfile (ornsteinUhlenbeck' n t f x) =
        stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) := by
    rw [gaussianIsoProfile_of_mem_Ioo hPt_mem]

  -- Differentiability of `P_t f` at `x`.
  have hPt_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t f) x :=
    ornsteinUhlenbeck'_differentiable f t x ht hf_smooth hf_growth hf_grad_growth

  -- Differentiability of `Φ⁻¹` at `P_t f x`.
  have hq_diff : DifferentiableAt ℝ stdNormalQuantile (ornsteinUhlenbeck' n t f x) :=
    (stdNormalQuantile_hasDerivAt hPt_pos hPt_lt1).differentiableAt

  -- Chain rule: `∂ᵢ(Φ⁻¹ ∘ P_t f) = (Φ⁻¹)'(P_t f) * ∂ᵢ(P_t f)`.
  have h_v_eq : v_t t f = stdNormalQuantile ∘ (ornsteinUhlenbeck' n t f) := by
    ext y
    simp only [v_t, v_t', Function.comp_apply]
  rw [h_v_eq]
  have h_chain := gradient_comp stdNormalQuantile (ornsteinUhlenbeck' n t f) x i hq_diff hPt_diff
  rw [h_chain]

  -- `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))` for `p ∈ (0,1)`.
  have h_deriv_eq :
      deriv stdNormalQuantile (ornsteinUhlenbeck' n t f x) =
        (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ := by
    rw [stdNormalQuantile_deriv_eq hPt_pos hPt_lt1]
    simp only [stdNormalPDF]
    rw [mul_inv, inv_inv]
    congr 1
    rw [← Real.exp_neg]
    congr 1
    ring

  have hφ_pos : 0 < stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) :=
    stdNormalPDF_pos _
  have hφ_ne : stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)) ≠ 0 :=
    ne_of_gt hφ_pos

  rw [h_deriv_eq]
  rw [abs_mul]
  have h_abs_inv :
      |(stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹| =
        (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ := by
    rw [abs_eq_self]
    exact le_of_lt (inv_pos_of_pos hφ_pos)
  rw [h_abs_inv]

  -- Apply this bound and cancel the Gaussian isoperimetric profile factor.
  rw [hI_eq] at h_L4
  calc
      (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ *
          |gradient' (ornsteinUhlenbeck' n t f) x i|
        ≤
          (stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x)))⁻¹ *
            (k_t t * stdNormalPDF (stdNormalQuantile (ornsteinUhlenbeck' n t f x))) := by
          apply mul_le_mul_of_nonneg_left h_L4
          exact le_of_lt (inv_pos_of_pos hφ_pos)
    _ = k_t t := by
          field_simp [hφ_ne]

/-- If `|∂ᵢ v| ≤ K` everywhere (with `K ≥ 0`), then
`∑ᵢ (∂ᵢ v(x) - ∂ᵢ v(y))² ≤ n (2K)²` for all `x, y`. -/
lemma sum_sq_gradient_sub_le_of_abs_gradient_le
    {n : ℕ} {v : (Fin n → ℝ) → ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x i, |gradient' v x i| ≤ K) :
    ∀ x y, (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ≤ (n : ℝ) * (2 * K) ^ 2 := by
  intro x y
  have hcoord :
      ∀ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2 ≤ (2 * K) ^ 2 := by
    intro i
    have habs :
        |gradient' v x i - gradient' v y i| ≤ 2 * K := by
      have h0 :
          |gradient' v x i - gradient' v y i| ≤ |gradient' v x i| + |gradient' v y i| := by
        calc
            |gradient' v x i - gradient' v y i|
                ≤ |gradient' v x i - 0| + |0 - gradient' v y i| := by
                      simpa using abs_sub_le (gradient' v x i) 0 (gradient' v y i)
          _ = |gradient' v x i| + |gradient' v y i| := by simp
      have h1 : |gradient' v x i| + |gradient' v y i| ≤ K + K :=
        add_le_add (hK x i) (hK y i)
      have h2 : |gradient' v x i - gradient' v y i| ≤ K + K := le_trans h0 h1
      simpa [two_mul] using h2
    have h2K0 : 0 ≤ 2 * K := by nlinarith
    -- `a^2 ≤ b^2` follows from `|a| ≤ b` and `b ≥ 0`.
    have habs' : |gradient' v x i - gradient' v y i| ≤ |2 * K| := by
      exact habs.trans (le_abs_self (2 * K))
    have : (gradient' v x i - gradient' v y i) ^ 2 ≤ (2 * K) ^ 2 := by
      refine (sq_le_sq).2 ?_
      simpa [abs_of_nonneg h2K0] using habs'
    simpa using this
  calc
      (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)
          ≤ ∑ _i : Fin n, (2 * K) ^ 2 := by
                exact Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (n : ℝ) * (2 * K) ^ 2 := by
          simp [Finset.card_univ]

end

section

open scoped BigOperators

variable {n : ℕ} {ρ r : ℝ} {v : (Fin n → ℝ) → ℝ} {K : ℝ}

/-- For `|ρ| < 1`, `exp(-Q(a, b; ρ)) ≤ 1`, since the quadratic form `quadraticFormQ` is
nonnegative. -/
lemma exp_neg_quadraticFormQ_le_one (a b : ℝ) (hρ : |ρ| < 1) :
    Real.exp (-quadraticFormQ a b ρ) ≤ 1 := by
  have hQ : 0 ≤ quadraticFormQ a b ρ := quadraticFormQ_nonneg a b ρ hρ
  have : -quadraticFormQ a b ρ ≤ 0 := by linarith
  simpa using Real.exp_le_one_iff.mpr this

/-- The `r`-th power (`r ≥ 0`) of the gradient-difference energy is at most `(n (2K)²)^r` when
`|∂ᵢ v| ≤ K`. -/
lemma gradEnergy_rpow_le_const_of_abs_gradient_le
    (hr : 0 ≤ r)
    (hK0 : 0 ≤ K) (hK : ∀ x i, |gradient' v x i| ≤ K) :
    ∀ x y,
      (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r ≤
        ((n : ℝ) * (2 * K) ^ 2) ^ r := by
  intro x y
  have hle :=
    sum_sq_gradient_sub_le_of_abs_gradient_le (n := n) (v := v) (K := K) hK0 hK x y
  exact Real.rpow_le_rpow (by
      have : 0 ≤ ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact this) hle hr

end

end Gaussian.RobustBorell
