import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.Borell.BivariateIBP.Identity
import Gaussian.Borell.BivariateIBP.Conditional
import Gaussian.Borell.RtDeriv.IntegrabilityHelpers
import Gaussian.Borell.RtDeriv.SharedHelpers
import Gaussian.Borell.CommonAdvanced
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # The first integration-by-parts term of `dR_t/dt`

`borell_IBP_term1` integrates by parts the term `E_ρ[Φ((w_t - ρv_t)/σ) · ∂_t(P_t f)(X)]` of
`dR_t/dt`, giving `(ρ/σ) E_ρ[φ((w_t - ρv_t)/σ) φ(v_t) ⟨∇v_t, ∇v_t - ∇w_t⟩]`. Here `P_t` is the
Ornstein–Uhlenbeck semigroup, `v_t = Φ⁻¹ ∘ P_t f` evaluated at `X`, `w_t = Φ⁻¹ ∘ P_t g` evaluated
at `Y`, `σ = √(1 - ρ²)`, and `E_ρ` is the expectation over `n` independent `ρ`-correlated
Gaussian pairs `(Xᵢ, Yᵢ)`. This is the computation (2.3)–(2.4) in the proof of Lemma 2.2 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*. The second term is in
`Gaussian.Borell.RtDeriv.Term2`.
-/

set_option maxHeartbeats 1900000
/-- Integration by parts for the first term of `dR_t/dt` (equations (2.3)–(2.4) of
Mossel–Neeman). Let `μ_ρ` be the law of `n` independent `ρ`-correlated Gaussian pairs `(x, y)`,
`σ = √(1 - ρ²)`, `v = v_t t f x` and `w = v_t t g y`. For `0 < ρ < 1`, `t > 0` and `f, g` of
class `C³` with values in `(0, 1)` and polynomially growing derivatives,

  `∫ Φ((w - ρv)/σ) · ∂_t(P_t f)(x) dμ_ρ = (ρ/σ) ∫ φ((w - ρv)/σ) φ(v) ⟨∇v_t, ∇v_t - ∇w_t⟩ dμ_ρ`.

The growth, continuity and integrability facts about `P_t f` and the functions `F_i` are taken
as hypotheses.

The proof uses the Ornstein–Uhlenbeck equation `∂_t P_t f = Δ(P_t f) - ⟨x, ∇(P_t f)⟩`
(`ornsteinUhlenbeck_deriv`), the bivariate Gaussian integration by parts
`E[x_i F] = E[∂F/∂x_i + ρ ∂F/∂y_i]` (`gaussianIBP_conditional_bivariate`), and the chain rule
`∇(P_t f) = φ(v_t) ∇v_t` for `v_t = Φ⁻¹ ∘ P_t f` (`gradient_v_t`).
-/
lemma borell_IBP_term1 {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    -- Hessian growth (used by `ornsteinUhlenbeck_deriv` and to differentiate `∇(P_t f)`)
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    -- Third derivative growth (needed for differentiating under the integral)
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t)
    -- Polynomial growth of `∇(P_t f)` (a consequence of `gradient_ornsteinUhlenbeck_poly`)
    (hPt_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C * (1 + ‖x‖^m))
    -- Polynomial growth of the Hessian of `P_t f`
    (hPt_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i j, ‖gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x j‖ ≤ C * (1 + ‖x‖^m))
    -- Continuity of the diagonal second derivatives of `P_t f`
    (hPt_hess_cont : ∀ i, Continuous (fun x => gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i))
    -- Continuity of `∇(P_t f)`
    (hPt_grad_cont : ∀ i, Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i))
    -- Integrability of the drift and Laplacian integrands
    (h_drift_int : let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
                   let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
                   let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
                   let σ := Real.sqrt (1 - ρ^2)
                   let v := fun xy => v_t t f (x_coords xy)
                   let w := fun xy => v_t t g (y_coords xy)
                   MeasureTheory.Integrable (fun xy => -∑ i, (x_coords xy) i *
                     stdNormalCDF ((w xy - ρ * v xy) / σ) *
                     gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i) μn)
    (h_laplacian_int : let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
                       let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
                       let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
                       let σ := Real.sqrt (1 - ρ^2)
                       let v := fun xy => v_t t f (x_coords xy)
                       let w := fun xy => v_t t g (y_coords xy)
                       MeasureTheory.Integrable (fun xy => ∑ i, stdNormalCDF ((w xy - ρ * v xy) / σ) *
                         gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i) μn)
    -- Polynomial growth of the gradients of `F_i(x, y) = Φ((w_t(y) - ρ v_t(x))/σ) ∂_i(P_t f)(x)`
    (hF_grad_bound : let σ := Real.sqrt (1 - ρ^2)
                     let F_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
                       stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) *
                       gradient' (ornsteinUhlenbeck' n t f) x i
                     ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
                       ∀ i x y j, ‖gradient' (fun x' => F_i i x' y) x j‖ +
                                  ‖gradient' (fun y' => F_i i x y') y j‖ ≤
                                  C * (1 + ‖x‖ ^ m + ‖y‖ ^ m))
    -- Continuity of the gradients of `F_i`
    (hF_grad_cont : let σ := Real.sqrt (1 - ρ^2)
                    let F_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
                      stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) *
                      gradient' (ornsteinUhlenbeck' n t f) x i
                    ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                             gradient' (fun x' => F_i i x' p.2) p.1 j) ∧
                           Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                             gradient' (fun y' => F_i i p.1 y') p.2 j)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    -- LHS: ∫ Φ((w-ρv)/σ) · deriv P_t f dμ
    ∫ xy, stdNormalCDF ((w xy - ρ * v xy) / σ) *
          deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn =
    -- RHS: (ρ/σ) ∫ φ((w-ρv)/σ) · φ(v) · ⟨∇v, ∇v - ∇w⟩ dμ
    -- The second density factor is `φ(v)`, as in `bivariate_density_identity`
    (ρ / σ) * ∫ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) *
                    (∑ i, gradient' (v_t t f) (x_coords xy) i *
                          (gradient' (v_t t f) (x_coords xy) i -
                           gradient' (v_t t g) (y_coords xy) i)) ∂μn := by
  /-
  Proof outline. First, `∇(P_t f) = φ(v_t) ∇v_t` by the chain rule. Expanding `∂_t P_t f` by
  the Ornstein–Uhlenbeck equation splits the integral into a drift part `-∑ᵢ ∫ xᵢ Φ ∂ᵢ(P_t f)`
  and a Laplacian part `∑ᵢ ∫ Φ ∂ᵢᵢ(P_t f)` (Steps 1–3). Gaussian integration by parts turns
  each drift summand into `∫ (∂_{xᵢ} + ρ ∂_{yᵢ})(Φ ∂ᵢ(P_t f))` (Step 4). By the product rule
  this contains `Φ ∂ᵢᵢ(P_t f)`, which cancels the Laplacian part (Steps 5–7). With
  `∂_{xᵢ}Φ = -(ρ/σ) φ ∂ᵢv`, `∂_{yᵢ}Φ = (1/σ) φ ∂ᵢw` and the chain rule, the remaining terms
  combine to the right-hand side (Step 8).
  -/
  intro μn x_coords y_coords σ v w

  have hρ_pos := hρ.1
  have hρ_lt_1 := hρ.2
  have hρ_abs : |ρ| < 1 := abs_lt_one_of_pos_lt_one hρ
  have hσ_pos : 0 < σ := by
    simp only [σ]
    exact Real.sqrt_pos_of_pos (one_sub_sq_pos_of_abs_lt_one hρ_abs)
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos

  let grad_v := fun xy => gradient' (v_t t f) (x_coords xy)
  let grad_w := fun xy => gradient' (v_t t g) (y_coords xy)

  -- Chain rule for `v_t = Φ⁻¹ ∘ P_t f` (`gradient_v_t`):
  -- ∇(P_t f) = φ(v_t) · ∇v_t
  have h_chain_rule : ∀ xy i,
      gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i =
      stdNormalPDF (v xy) * gradient' (v_t t f) (x_coords xy) i := by
    intro xy i
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    have h_grad := gradient_v_t f t (x_coords xy) hf hf_interior ht
                    hf_smooth2 hf_grad_growth hf_meas
    simp only [v, v_t] at h_grad ⊢
    have h_eq := congr_fun h_grad i
    have hPt_pos : 0 < ornsteinUhlenbeck' n t f (x_coords xy) :=
      ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t f (x_coords xy) < 1 :=
      ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
    have hφ_pos : 0 < stdNormalPDF (v_t t f (x_coords xy)) :=
      stdNormalPDF_pos (v_t t f (x_coords xy))
    have hφ_ne : stdNormalPDF (v_t t f (x_coords xy)) ≠ 0 := ne_of_gt hφ_pos
    rw [h_eq]
    field_simp [hφ_ne]

  have h_combine : ∫ xy, stdNormalCDF ((w xy - ρ * v xy) / σ) *
        deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn =
      (ρ / σ) * ∫ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) *
        (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by

    -- Step 1: Apply O-U derivative formula (ornsteinUhlenbeck_deriv)
    -- deriv P_t f = -∑_i x_i · ∂_i(P_t f) + Δ(P_t f)
    have h_OU_deriv : ∀ x, deriv (fun s => ornsteinUhlenbeck' n s f x) t =
        -∑ i, x i * gradient' (ornsteinUhlenbeck' n t f) x i +
        ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
      intro x
      exact ornsteinUhlenbeck_deriv f t x hf ht hf_smooth hf_grad_growth
            hf_hess_growth hf_third_growth

    -- Step 2: Rewrite using the O-U formula
    -- ∫ Φ((w-ρv)/σ) · deriv P_t f dμ = ∫ Φ((w-ρv)/σ) · (-drift + laplacian) dμ
    have h_expand_deriv : ∫ xy, stdNormalCDF ((w xy - ρ * v xy) / σ) *
          deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn =
        ∫ xy, stdNormalCDF ((w xy - ρ * v xy) / σ) *
          (-∑ i, (x_coords xy) i * gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i +
           ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i) ∂μn := by
      congr 1
      ext xy
      rw [h_OU_deriv (x_coords xy)]

    -- Step 3: Split the integral into drift and Laplacian terms
    -- Define the drift integrand: -∑_i x_i · Φ((w-ρv)/σ) · ∂_i P_t f
    -- Define the Laplacian integrand: ∑_i Φ((w-ρv)/σ) · ∂_ii P_t f
    let Φ_arg := fun xy => (w xy - ρ * v xy) / σ
    let Φ_val := fun xy => stdNormalCDF (Φ_arg xy)
    let φ_val := fun xy => stdNormalPDF (Φ_arg xy)
    let P_t_grad := fun xy i => gradient' (ornsteinUhlenbeck' n t f) (x_coords xy) i
    let P_t_hess := fun xy i => gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i
    let drift_integrand := fun xy => -∑ i, (x_coords xy) i * Φ_val xy * P_t_grad xy i
    let laplacian_integrand := fun xy => ∑ i, Φ_val xy * P_t_hess xy i

    have h_split : ∫ xy, Φ_val xy * (-∑ i, (x_coords xy) i * P_t_grad xy i +
           ∑ i, P_t_hess xy i) ∂μn =
        ∫ xy, drift_integrand xy ∂μn + ∫ xy, laplacian_integrand xy ∂μn := by
      rw [← MeasureTheory.integral_add]
      · congr 1
        ext xy
        simp only [drift_integrand, laplacian_integrand, Φ_val, P_t_grad, P_t_hess]
        -- Expand: Φ * (-∑ x_i * ∂_i + ∑ ∂_ii) = (-∑ x_i * Φ * ∂_i) + (∑ Φ * ∂_ii)
        rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
        congr 1
        all_goals (congr 1; apply Finset.sum_congr rfl; intro i _; ring)
      · -- Integrability of drift_integrand
        exact h_drift_int
      · -- Integrability of laplacian_integrand
        exact h_laplacian_int

    -- Step 4: Apply bivariate Gaussian IBP to drift term
    -- For each i: ∫ x_i · F_i(x,y) dμ = ∫ (∂F_i/∂x_i + ρ · ∂F_i/∂y_i) dμ
    -- where F_i = Φ((w-ρv)/σ) · ∂_i P_t f
    -- Summed over `i`, the drift integral becomes
    --   -∑_i ∫ (∂_i[Φ · ∂_i P_t f] + ρ · ∂_yi[Φ · ∂_i P_t f]) dμ

    -- Pairs `x` and `y` into a point of `(ℝ × ℝ)ⁿ`
    let mkXY : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ × ℝ) := fun x y j => (x j, y j)

    -- F_i(x, y) = Φ((w(y) - ρv(x))/σ) · ∂_i P_t f(x)
    let F_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) x i

    have h_IBP_drift : ∀ i : Fin n, ∫ xy, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn =
        ∫ xy, (gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i +
               ρ * gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
      intro i
      have h_rewrite : ∀ xy, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) =
          (x_coords xy) i * F_i i (x_coords xy) (y_coords xy) := by
        intro xy
        simp only [Φ_val, Φ_arg, P_t_grad, F_i, v, w]
      simp_rw [h_rewrite]
      -- `gaussianIBP_conditional_bivariate` with `F = F_i i`:
      -- `∫ x_i F(x,y) dμ = ∫ (∂F/∂x_i + ρ ∂F/∂y_i) dμ`
      have hdiff_x : ∀ y, Differentiable ℝ (fun x => F_i i x y) := by
        intro y
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have hv_diff : Differentiable ℝ (v_t t f) :=
          differentiable_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth
        have hPt_grad_diff : Differentiable ℝ (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) :=
          differentiable_gradient_ornsteinUhlenbeck' f t i hf ht hf_smooth hf_grad_growth hf_hess_growth
        have h_cdf_diff : Differentiable ℝ (fun x =>
            stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ)) := by
          intro x
          exact @differentiable_cdf_of_v_t_x n f g t ρ y x hf hf_interior ht hf_smooth2 hf_grad_growth hρ_abs
        exact h_cdf_diff.mul hPt_grad_diff
      have hdiff_y : ∀ x, Differentiable ℝ (fun y => F_i i x y) := by
        intro x
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        have h_cdf_diff : Differentiable ℝ (fun y =>
            stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ)) := by
          intro y
          exact @differentiable_cdf_of_v_t_y n g t ρ (v_t t f x) y hg hg_interior ht hg_smooth2 hg_grad_growth hρ_abs
        have h_const : Differentiable ℝ (fun _ : Fin n → ℝ => gradient' (ornsteinUhlenbeck' n t f) x i) :=
          differentiable_const _
        exact h_cdf_diff.mul h_const
      have hdiff_joint : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => F_i i xy.1 xy.2) := by
        -- Joint differentiability on the product
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        have hv_diff : Differentiable ℝ (v_t t f) :=
          differentiable_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth
        have hw_diff : Differentiable ℝ (v_t t g) :=
          differentiable_v_t g t hg hg_interior ht hg_smooth2 hg_grad_growth
        have h_std_diff : Differentiable ℝ stdNormalCDF := by
          intro u; exact (stdNormalCDF_hasDerivAt u).differentiableAt
        have h_inner_diff :
            Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              (v_t t g xy.2 - ρ * v_t t f xy.1) / σ) := by
          have hfst : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => v_t t f xy.1) :=
            hv_diff.comp differentiable_fst
          have hsnd : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => v_t t g xy.2) :=
            hw_diff.comp differentiable_snd
          have h_sub : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              v_t t g xy.2 - ρ * v_t t f xy.1) := hsnd.sub (hfst.const_mul ρ)
          have h_as_smul : (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              (v_t t g xy.2 - ρ * v_t t f xy.1) / σ) =
              fun xy => σ⁻¹ * (v_t t g xy.2 - ρ * v_t t f xy.1) := by ext xy; ring
          rw [h_as_smul]
          exact h_sub.const_mul σ⁻¹
        have h_cdf_diff : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            stdNormalCDF ((v_t t g xy.2 - ρ * v_t t f xy.1) / σ)) :=
          h_std_diff.comp h_inner_diff
        have hPt_grad_diff : Differentiable ℝ (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) :=
          differentiable_gradient_ornsteinUhlenbeck' f t i hf ht hf_smooth hf_grad_growth hf_hess_growth
        have hPt_grad_diff_prod : Differentiable ℝ (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            gradient' (ornsteinUhlenbeck' n t f) xy.1 i) :=
          hPt_grad_diff.comp differentiable_fst
        exact h_cdf_diff.mul hPt_grad_diff_prod
      -- Polynomial growth of `F_i`
      have hgrowth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x y, ‖F_i i x y‖ ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
        -- `|Φ| ≤ 1`, and `∇(P_t f)` grows polynomially (`hPt_grad_bound`)
        obtain ⟨C_grad, m_grad, hC_pos, hm_nn, hbound⟩ := hPt_grad_bound
        refine ⟨C_grad, m_grad, hC_pos, hm_nn, fun x y => ?_⟩
        simp only [F_i]
        have hcdf_le : ‖stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
          exact stdNormalCDF_le_one _
        have hgrad_le : ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C_grad * (1 + ‖x‖ ^ m_grad) :=
          hbound x i
        calc ‖stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) * gradient' (ornsteinUhlenbeck' n t f) x i‖
            ≤ ‖stdNormalCDF _‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ := norm_mul_le _ _
          _ ≤ 1 * (C_grad * (1 + ‖x‖ ^ m_grad)) := by
              apply mul_le_mul hcdf_le hgrad_le (norm_nonneg _) zero_le_one'
          _ ≤ C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by
              simp only [one_mul]
              apply mul_le_mul_of_nonneg_left (le_add_norm_rpow y m_grad) (nonneg_of_pos hC_pos)
      have hgrad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ x y j, ‖gradient' (fun x' => F_i i x' y) x j‖ + ‖gradient' (fun y' => F_i i x y') y j‖ ≤
                   C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
        obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hF_grad_bound
        exact ⟨C, m, hC_pos, hm_nn, fun x y j => hbound i x y j⟩
      exact gaussianIBP_conditional_bivariate (F_i i) ρ hρ_abs hdiff_x hdiff_y hdiff_joint hgrowth hgrad_growth i

    -- Step 5: product rule, and the derivatives of `Φ((w - ρv)/σ)`
    -- ∂/∂x_i[Φ · ∂_i P_t f] = (∂Φ/∂x_i)(∂_i P_t f) + Φ(∂_ii P_t f)
    -- (`gradient_conditionalCDF_x_formula`): `∂Φ/∂x_i = -(ρ/σ) · φ((w-ρv)/σ) · ∂_i v_t`
    have h_grad_Φ_x : ∀ xy i,
        gradient' (fun x' => stdNormalCDF ((w xy - ρ * v_t t f x') / σ)) (x_coords xy) i =
          -(ρ / σ) * φ_val xy * gradient' (v_t t f) (x_coords xy) i := by
      intro xy i
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      have h := gradient_conditionalCDF_x_formula f t (x_coords xy) (y_coords xy) ρ (w xy)
                  hρ_abs hf hf_interior ht hf_smooth2 hf_grad_growth
      simp only [φ_val, Φ_arg, v, σ] at h ⊢
      exact congr_fun h i

    -- Similarly for y-gradient:
    -- ∂/∂y_i[Φ((w-ρv)/σ)] = (1/σ) · φ((w-ρv)/σ) · ∂_i w_t
    -- (since w depends on y and v is constant in y)
    have h_grad_Φ_y : ∀ xy i,
        gradient' (fun y' => stdNormalCDF ((v_t t g y' - ρ * v xy) / σ)) (y_coords xy) i =
          (1 / σ) * φ_val xy * gradient' (v_t t g) (y_coords xy) i := by
      intro xy i
      have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
      have h := gradient_conditionalCDF_y_formula g t (x_coords xy) (y_coords xy) ρ (v xy)
                  hρ_abs hg hg_interior ht hg_smooth2 hg_grad_growth
      simp only [φ_val, Φ_arg, v, w, σ] at h ⊢
      exact congr_fun h i

    -- Step 6: Apply chain rule: ∂_i P_t f = φ(v) · ∂_i v_t
    have h_Pt_to_vt : ∀ xy i, P_t_grad xy i = stdNormalPDF (v xy) * grad_v xy i := by
      intro xy i
      exact h_chain_rule xy i

    -- Step 6.5: `Φ_val · P_t_hess` is integrable, since `|Φ| ≤ 1` and the Hessian of `P_t f` grows
    -- polynomially.
    have h_int_phi_hess : ∀ i, MeasureTheory.Integrable (fun xy => Φ_val xy * P_t_hess xy i) μn := by
      intro i
      exact integrable_cdf_times_hessian_x ρ hρ t f g f hf hg hf_interior hg_interior
        hf_smooth.continuous hg_smooth.continuous hPt_hess_bound hPt_hess_cont i

    -- Step 7: Cancellation of Laplacian terms
    -- The terms Φ · ∂_ii P_t f from the product rule (Step 5) appear with
    -- opposite sign from the Laplacian in the O-U generator (Step 2).
    -- After summing over i, these cancel completely.
    have h_laplacian_cancel :
        ∫ xy, laplacian_integrand xy ∂μn +
        (-∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn) = 0 := by
      simp only [laplacian_integrand, P_t_hess, Φ_val]
      rw [MeasureTheory.integral_finsetSum]
      · ring_nf
      · intro i _
        -- |Φ_val · P_t_hess| ≤ C(1 + ‖x‖^m), since |Φ| ≤ 1
        obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hPt_hess_bound
        -- The Hessian is integrable against Gaussian by polynomial growth
        have h_poly : MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
            C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m)) μn :=
          integrable_polynomial_bivariateGaussian ρ hρ C m hm_nn
        apply MeasureTheory.Integrable.mono' h_poly
        · -- measurability from integrability of the summand
          exact (h_int_phi_hess i).aestronglyMeasurable
        · filter_upwards with xy
          have hcdf_le : ‖stdNormalCDF (Φ_arg xy)‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
            exact stdNormalCDF_le_one _
          have hhess_le : ‖gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i‖ ≤
              C * (1 + ‖x_coords xy‖^m) := hbound (x_coords xy) i i
          have h_x_norm_le : ‖x_coords xy‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
            x_coords_norm_le_sum xy
          calc ‖stdNormalCDF (Φ_arg xy) *
                  gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i‖
              ≤ ‖stdNormalCDF (Φ_arg xy)‖ *
                  ‖gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) (x_coords xy) i‖ :=
                norm_mul_le _ _
            _ ≤ 1 * (C * (1 + ‖x_coords xy‖^m)) := by
                apply mul_le_mul hcdf_le hhess_le (norm_nonneg _) zero_le_one'
            _ ≤ C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := by
                simp only [one_mul]
                gcongr

    -- Step 8: Combine remaining terms
    -- After cancellation, only the gradient' terms from IBP remain:
    --   -∑_i ∫ [(∂Φ/∂x_i)(∂_i P_t f) + ρ(∂Φ/∂y_i)(∂_i P_t f)] dμ
    -- = -∑_i ∫ [-(ρ/σ)φ(arg)(∂_i v)(φ(v)∂_i v) + ρ(1/σ)φ(arg)(∂_i w)(φ(v)∂_i v)] dμ
    -- = (ρ/σ) ∑_i ∫ φ(arg)φ(v)[|∂_i v|² - ∂_i w · ∂_i v] dμ
    -- = (ρ/σ) ∫ φ(arg)φ(v) ⟨∇v, ∇v - ∇w⟩ dμ
    have h_final_form :
        ∫ xy, Φ_val xy * deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn =
        (ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (v xy) *
          (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
      classical
      have h_drift_term_int :
          ∀ i, MeasureTheory.Integrable
            (fun xy => (x_coords xy) i * (Φ_val xy * P_t_grad xy i)) μn := by
        intro i
        exact integrable_drift_term_x ρ hρ t f g f hf hg hf_interior hg_interior
          hf_smooth.continuous hg_smooth.continuous hPt_grad_bound hPt_grad_cont i

      rw [h_expand_deriv, h_split]

      -- Rewrite drift integral via IBP
      have h_drift_eq :
          ∫ xy, drift_integrand xy ∂μn =
            -∑ i, ∫ xy, (gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i +
                   ρ * gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
        have h_sum :
            ∫ xy, ∑ i, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn =
              ∑ i, ∫ xy, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn :=
          MeasureTheory.integral_finsetSum _ (fun i _ => h_drift_term_int i)
        calc
          ∫ xy, drift_integrand xy ∂μn
              = ∫ xy, -∑ i, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  congr 1; ext xy; simp [drift_integrand, mul_comm, mul_left_comm]
          _ = -∫ xy, ∑ i, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  rw [MeasureTheory.integral_neg]
          _ = -∑ i, ∫ xy, (x_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  rw [h_sum]
          _ = -∑ i, ∫ xy, (gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i +
                     ρ * gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro i _
                  exact h_IBP_drift i

      -- Product rule expansions for the gradients of F_i
      have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)

      have h_grad_Fi_x : ∀ xy i,
          gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i =
            gradient' (fun x => stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f x) / σ))
              (x_coords xy) i * P_t_grad xy i +
            Φ_val xy * P_t_hess xy i := by
        intro xy i
        have h := gradient'_cdf_mul_ouGrad f g t ρ σ (x_coords xy) (y_coords xy) i
          hρ_abs ht rfl hf hf_interior hf_smooth hf_grad_growth hf_hess_growth
        simp only [F_i, Φ_val, Φ_arg, P_t_grad, P_t_hess, v, w] at h ⊢
        exact h

      have h_grad_Fi_y : ∀ xy i,
          gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i =
            gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
              (y_coords xy) i * P_t_grad xy i := by
        intro xy i
        let A : (Fin n → ℝ) → ℝ := fun y =>
          stdNormalCDF ((v_t t g y - ρ * v xy) / σ)
        have hA_diff : DifferentiableAt ℝ A (y_coords xy) := by
          have h := @differentiable_cdf_of_v_t_y n g t ρ (v xy) (y_coords xy)
            hg hg_interior ht hg_smooth2 hg_grad_growth hρ_abs
          simpa [A] using h
        have h_grad_mul_const :=
          gradient_mul_const (c := P_t_grad xy i) (f := A) (y := y_coords xy) hA_diff
        have h_gradA : gradient' A (y_coords xy) i =
            gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ)) (y_coords xy) i := rfl
        have h_comp := congrArg (fun v => v i) h_grad_mul_const
        simp only [Pi.smul_apply, smul_eq_mul] at h_comp
        have h_Fi_eq : ∀ y, F_i i (x_coords xy) y = A y * P_t_grad xy i := by
          intro y
          simp only [F_i, A, P_t_grad, v]
        have h_fun_eq : (fun y => F_i i (x_coords xy) y) = (fun y => A y * P_t_grad xy i) := by
          ext y; exact h_Fi_eq y
        rw [h_fun_eq, h_comp, mul_comm, h_gradA]

      have h_int_phi_hess : ∀ i, Integrable (fun xy => Φ_val xy * P_t_hess xy i) μn := by
        intro i
        exact integrable_cdf_times_hessian_x ρ hρ t f g f hf hg hf_interior hg_interior
          hf_smooth.continuous hg_smooth.continuous hPt_hess_bound hPt_hess_cont i

      have h_int_each : ∀ i, Integrable (fun xy =>
          gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ)) (x_coords xy) i * P_t_grad xy i +
          ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ)) (y_coords xy) i * P_t_grad xy i)) μn := by
        intro i
        -- gradient(CDF_x) * P_t_grad = gradient(F_i)(x) - Φ_val * P_t_hess
        -- gradient(CDF_y) * P_t_grad = gradient(F_i)(y)
        -- So the sum = gradient(F_i)(x) + ρ * gradient(F_i)(y) - Φ_val * P_t_hess
        have h_rewrite : ∀ xy, gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ)) (x_coords xy) i * P_t_grad xy i +
            ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ)) (y_coords xy) i * P_t_grad xy i) =
            (gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i + ρ * gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) - Φ_val xy * P_t_hess xy i := by
          intro xy
          have h1 := h_grad_Fi_x xy i
          have h2 := h_grad_Fi_y xy i
          have h1' : gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ)) (x_coords xy) i * P_t_grad xy i =
              gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i - Φ_val xy * P_t_hess xy i :=
            eq_sub_of_add_eq h1
          rw [h1', h2]
          ring
        simp_rw [h_rewrite]
        apply Integrable.sub
        · -- integrability of the `F_i` gradient terms
          apply Integrable.add
          · -- gradient(F_i)(x) is integrable from polynomial bound
            exact integrable_Fi_gradient_fst ρ hρ F_i hF_grad_bound
              (fun i j => (hF_grad_cont i j).1) i
          · -- ρ * gradient(F_i)(y) is integrable
            apply Integrable.const_mul
            exact integrable_Fi_gradient_snd ρ hρ F_i hF_grad_bound
              (fun i j => (hF_grad_cont i j).2) i
        · -- Φ_val * P_t_hess is integrable
          exact h_int_phi_hess i

      rw [h_drift_eq]
      have h_drift_expand :
          -∑ i, ∫ xy, (gradient' (fun x => F_i i x (y_coords xy)) (x_coords xy) i +
                 ρ * gradient' (fun y => F_i i (x_coords xy) y) (y_coords xy) i) ∂μn =
            -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                               (x_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i +
                     ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                               (y_coords xy) i * P_t_grad xy i)) ∂μn := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        congr 1
        ext xy
        rw [h_grad_Fi_x xy i, h_grad_Fi_y xy i]
      rw [h_drift_expand]

      -- Cancel Laplacian terms
      have h_lap_cancel' :
          ∫ xy, laplacian_integrand xy ∂μn =
            ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn := by
        have h := eq_neg_of_add_eq_zero_left h_laplacian_cancel
        simpa using h
      rw [h_lap_cancel']
      -- Cancel the `Φ_val * P_t_hess` terms
      have h_cancel :
          -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                               (x_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i +
                     ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                               (y_coords xy) i * P_t_grad xy i)) ∂μn
            + ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn =
          -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                               (x_coords xy) i * P_t_grad xy i +
                     ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                               (y_coords xy) i * P_t_grad xy i)) ∂μn := by
        have h_sum_split : ∀ i,
            ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                           (x_coords xy) i * P_t_grad xy i +
                 Φ_val xy * P_t_hess xy i +
                 ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                           (y_coords xy) i * P_t_grad xy i)) ∂μn =
              ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                           (x_coords xy) i * P_t_grad xy i +
                 ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                           (y_coords xy) i * P_t_grad xy i)) ∂μn +
              ∫ xy, Φ_val xy * P_t_hess xy i ∂μn := by
          intro i
          rw [← MeasureTheory.integral_add]
          · congr 1
            ext xy
            ring
          · exact h_int_each i
          · exact h_int_phi_hess i
        simp_rw [h_sum_split, Finset.sum_add_distrib]
        -- `-(∑ A + ∑ B) + ∑ B = -∑ A`
        simp only [neg_add, add_assoc, neg_add_cancel, add_zero]
      calc
        -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                               (x_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i +
                     ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                               (y_coords xy) i * P_t_grad xy i)) ∂μn
            + ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn
            = -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                               (x_coords xy) i * P_t_grad xy i +
                     ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                               (y_coords xy) i * P_t_grad xy i)) ∂μn := h_cancel
        _ = (ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (v xy) *
            (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
          -- Substitute the gradient formulas and the chain rule for `P_t_grad`:
          -- h_grad_Φ_x: grad_Φ_x = -(ρ/σ) * φ * grad_v
          -- h_grad_Φ_y: grad_Φ_y = (1/σ) * φ * grad_w
          -- h_Pt_to_vt: P_t_grad = stdNormalPDF(v) * grad_v
          have h_integrand_eq : ∀ xy,
              -∑ i, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) =
              (ρ / σ) * φ_val xy * stdNormalPDF (v xy) *
                (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) := by
            intro xy
            simp_rw [h_grad_Φ_x xy, h_grad_Φ_y xy, h_Pt_to_vt xy]
            simp only [grad_v, grad_w]
            rw [← Finset.sum_neg_distrib]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          have h_int_eq : (∫ xy, -∑ i, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) ∂μn) =
              (ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (v xy) *
                (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
            have h_eq : (fun xy => -∑ i, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i))) =
                (fun xy => (ρ / σ) * (φ_val xy * stdNormalPDF (v xy) *
                  (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)))) := by
              ext xy
              rw [h_integrand_eq xy]
              ring
            rw [h_eq, ← integral_const_mul]
          have h_sum_int : -∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) ∂μn =
              ∫ xy, -∑ i, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) ∂μn := by
            have h1 : ∑ i, ∫ xy, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) ∂μn =
                ∫ xy, ∑ i, (gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ))
                        (x_coords xy) i * P_t_grad xy i +
                   ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ))
                            (y_coords xy) i * P_t_grad xy i)) ∂μn := by
              have h_int_each' : ∀ i ∈ Finset.univ, Integrable (fun xy =>
                  gradient' (fun x => stdNormalCDF ((w xy - ρ * v_t t f x) / σ)) (x_coords xy) i * P_t_grad xy i +
                  ρ * (gradient' (fun y => stdNormalCDF ((v_t t g y - ρ * v xy) / σ)) (y_coords xy) i * P_t_grad xy i)) μn := by
                intro i _
                exact h_int_each i
              exact (MeasureTheory.integral_finsetSum _ h_int_each').symm
            rw [h1, ← integral_neg]
          rw [h_sum_int, h_int_eq]

    convert h_final_form using 2

  exact h_combine

end Gaussian
