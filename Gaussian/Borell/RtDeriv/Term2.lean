import Gaussian.Borell.RtDeriv.Differentiability
import Gaussian.Borell.RtDeriv.SwapBase
import Gaussian.Borell.RtDeriv.IntegrabilityHelpers
import Gaussian.Borell.RtDeriv.SharedHelpers
import Gaussian.Borell.BivariateIBP.Identity
import Gaussian.Borell.CommonAdvanced
import Gaussian.CDF.ContDiff
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! # The second integration-by-parts term of `dR_t/dt`

`borell_IBP_term2` integrates by parts the term `E_ρ[Φ((v_t - ρw_t)/σ) · ∂_t(P_t g)(Y)]` of
`dR_t/dt`, giving `-(ρ/σ) E_ρ[φ((v_t - ρw_t)/σ) φ(w_t) ⟨∇w_t, ∇v_t - ∇w_t⟩]`; this is
equation (2.5) of Mossel–Neeman, *Robust optimality of Gaussian noise stability*. Here `P_t` is
the Ornstein–Uhlenbeck semigroup, `v_t = Φ⁻¹ ∘ P_t f` at `X`, `w_t = Φ⁻¹ ∘ P_t g` at `Y` and
`σ = √(1 - ρ²)`.

The proof mirrors `Gaussian.Borell.RtDeriv.Term1` with `f ↔ g`, `X ↔ Y` and `v ↔ w` exchanged.
The coefficient changes sign because `∂_{y}Φ((v - ρw)/σ) = -(ρ/σ) φ ∇w`.
-/

/-- Integration by parts for the second term of `dR_t/dt` (equation (2.5) of Mossel–Neeman).
With `μ_ρ`, `σ`, `v`, `w` as in `borell_IBP_term1`, for `0 < ρ < 1`, `t > 0` and `f, g` of class
`C³` with values in `(0, 1)` and the stated growth, continuity and integrability hypotheses,

  `∫ Φ((v - ρw)/σ) · ∂_t(P_t g)(y) dμ_ρ = -(ρ/σ) ∫ φ((v - ρw)/σ) φ(w) ⟨∇w_t, ∇v_t - ∇w_t⟩ dμ_ρ`.

This is `borell_IBP_term1` with the roles of `f` and `g` exchanged; the integration by parts is
`gaussianIBP_conditional_bivariate_y`.
-/
lemma borell_IBP_term2 {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t)
    -- Polynomial growth of `∇(P_t g)` (a consequence of `gradient_ornsteinUhlenbeck_poly`)
    (hPtg_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C * (1 + ‖y‖^m))
    -- Polynomial growth of the Hessian of `P_t g`
    (hPtg_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i j, ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j‖ ≤ C * (1 + ‖y‖^m))
    -- Continuity of the diagonal second derivatives of `P_t g`
    (hPtg_hess_cont : ∀ i, Continuous (fun y => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y i))
    -- Continuity of `∇(P_t g)`
    (hPtg_grad_cont : ∀ i, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i))
    -- Integrability of the drift integrand (in the `y` coordinates)
    (h_drift_int : let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
                   let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
                   let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
                   let σ := Real.sqrt (1 - ρ^2)
                   let v := fun xy => v_t t f (x_coords xy)
                   let w := fun xy => v_t t g (y_coords xy)
                   MeasureTheory.Integrable (fun xy => -∑ i, (y_coords xy) i *
                     stdNormalCDF ((v xy - ρ * w xy) / σ) *
                     gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i) μn)
    -- Integrability of the Laplacian integrand for `g`
    (h_laplacian_int : let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
                       let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
                       let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
                       let σ := Real.sqrt (1 - ρ^2)
                       let v := fun xy => v_t t f (x_coords xy)
                       let w := fun xy => v_t t g (y_coords xy)
                       MeasureTheory.Integrable (fun xy => ∑ i, stdNormalCDF ((v xy - ρ * w xy) / σ) *
                         gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i) μn)
    -- Polynomial growth of the gradients of `G_i(x, y) = Φ((v_t(x) - ρ w_t(y))/σ) ∂_i(P_t g)(y)`
    (hG_grad_bound : let σ := Real.sqrt (1 - ρ^2)
                     let G_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
                       stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) *
                       gradient' (ornsteinUhlenbeck' n t g) y i
                     ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
                       ∀ i x y j, ‖gradient' (fun x' => G_i i x' y) x j‖ +
                                  ‖gradient' (fun y' => G_i i x y') y j‖ ≤
                                  C * (1 + ‖x‖ ^ m + ‖y‖ ^ m))
    -- Continuity of the gradients of `G_i`
    (hG_grad_cont : let σ := Real.sqrt (1 - ρ^2)
                    let G_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
                      stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) *
                      gradient' (ornsteinUhlenbeck' n t g) y i
                    ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                             gradient' (fun x' => G_i i x' p.2) p.1 j) ∧
                           Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
                             gradient' (fun y' => G_i i p.1 y') p.2 j)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let σ := Real.sqrt (1 - ρ^2)
    let v := fun xy => v_t t f (x_coords xy)
    let w := fun xy => v_t t g (y_coords xy)
    -- LHS: ∫ Φ((v-ρw)/σ) · deriv P_t g dμ
    ∫ xy, stdNormalCDF ((v xy - ρ * w xy) / σ) *
          deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn =
    -- RHS: -(ρ/σ) ∫ φ((v-ρw)/σ) · φ(w) · ⟨∇w, ∇v - ∇w⟩ dμ
    -- The second density factor is `φ(w)`, as in `bivariate_density_identity_symm`
    -- The minus sign comes from ∂Φ((v-ρw)/σ)/∂y = -(ρ/σ)φ·∇w
    -(ρ / σ) * ∫ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) *
                    (∑ i, gradient' (v_t t g) (y_coords xy) i *
                          (gradient' (v_t t f) (x_coords xy) i -
                           gradient' (v_t t g) (y_coords xy) i)) ∂μn := by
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

  -- The proof is that of `borell_IBP_term1` with:
  -- - f ↔ g swapped
  -- - x_coords ↔ y_coords swapped
  -- - v ↔ w swapped
  -- - integration by parts in the `y` coordinates

  -- Chain rule for `w_t = Φ⁻¹ ∘ P_t g` (`gradient_v_t`): `∇(P_t g) = φ(w) · ∇w_t`
  have h_chain_rule : ∀ xy i,
      gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i =
      stdNormalPDF (w xy) * gradient' (v_t t g) (y_coords xy) i := by
    intro xy i
    have hg_meas : Measurable g := hg_smooth.continuous.measurable
    have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
    have h_grad := gradient_v_t g t (y_coords xy) hg hg_interior ht
                    hg_smooth2 hg_grad_growth hg_meas
    simp only [w, v_t] at h_grad ⊢
    have h_eq := congr_fun h_grad i
    have hPt_pos : 0 < ornsteinUhlenbeck' n t g (y_coords xy) :=
      ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas
    have hPt_lt1 : ornsteinUhlenbeck' n t g (y_coords xy) < 1 :=
      ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas
    have hφ_pos : 0 < stdNormalPDF (v_t t g (y_coords xy)) :=
      stdNormalPDF_pos (v_t t g (y_coords xy))
    have hφ_ne : stdNormalPDF (v_t t g (y_coords xy)) ≠ 0 := ne_of_gt hφ_pos
    rw [h_eq]
    field_simp [hφ_ne]

  -- After integrating by parts in the `y` coordinates,
  -- the coefficient is `-(ρ/σ)` because
  --   ∂Φ((v-ρw)/σ)/∂y = -(ρ/σ) · φ · ∇w  (negative coefficient from the -ρw term)
  -- so term2 has the opposite sign from term1, as in equation (2.5) of Mossel–Neeman
  have h_combine : ∫ xy, stdNormalCDF ((v xy - ρ * w xy) / σ) *
        deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn =
      -(ρ / σ) * ∫ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) *
        (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    /-
    Proof outline, as in `borell_IBP_term1`:
    1. `ornsteinUhlenbeck_deriv`: `∂_t P_t g = -∑_i y_i ∂_i(P_t g) + Δ(P_t g)`.
    2–3. Substitute and split into drift and Laplacian integrals.
    4. `gaussianIBP_conditional_bivariate_y`: `E[y_i G] = E[ρ ∂G/∂x_i + ∂G/∂y_i]` with
       `G = Φ((v-ρw)/σ) · ∂_i(P_t g)`.
    5. `∂/∂y_i[Φ((v-ρw)/σ)] = -(ρ/σ) φ((v-ρw)/σ) ∂_i w_t` and
       `∂/∂x_i[Φ((v-ρw)/σ)] = (1/σ) φ((v-ρw)/σ) ∂_i v_t`.
    6. Chain rule `∂_i(P_t g) = φ(w_t) ∂_i w_t`.
    7. The `Φ ∂_ii(P_t g)` terms from the product rule cancel the Laplacian integral.
    8. The remaining terms combine to `-(ρ/σ) ∫ φ((v-ρw)/σ) φ(w) ⟨∇w, ∇v-∇w⟩ dμ`.
    -/

    -- Step 1: Apply O-U derivative formula (ornsteinUhlenbeck_deriv)
    -- deriv P_t g = -∑_i y_i · ∂_i(P_t g) + Δ(P_t g)
    have h_OU_deriv : ∀ y, deriv (fun s => ornsteinUhlenbeck' n s g y) t =
        -∑ i, y i * gradient' (ornsteinUhlenbeck' n t g) y i +
        ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y i := by
      intro y
      exact ornsteinUhlenbeck_deriv g t y hg ht hg_smooth hg_grad_growth
            hg_hess_growth hg_third_growth

    -- Step 2: Rewrite using the O-U formula
    have h_expand_deriv : ∫ xy, stdNormalCDF ((v xy - ρ * w xy) / σ) *
          deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn =
        ∫ xy, stdNormalCDF ((v xy - ρ * w xy) / σ) *
          (-∑ i, (y_coords xy) i * gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i +
           ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i) ∂μn := by
      congr 1
      ext xy
      rw [h_OU_deriv (y_coords xy)]

    -- Step 3: Split the integral into drift and Laplacian terms
    let Φ_arg := fun xy => (v xy - ρ * w xy) / σ
    let Φ_val := fun xy => stdNormalCDF (Φ_arg xy)
    let φ_val := fun xy => stdNormalPDF (Φ_arg xy)
    let P_t_grad := fun xy i => gradient' (ornsteinUhlenbeck' n t g) (y_coords xy) i
    let P_t_hess := fun xy i => gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i
    let drift_integrand := fun xy => -∑ i, (y_coords xy) i * Φ_val xy * P_t_grad xy i
    let laplacian_integrand := fun xy => ∑ i, Φ_val xy * P_t_hess xy i

    have h_split : ∫ xy, Φ_val xy * (-∑ i, (y_coords xy) i * P_t_grad xy i +
           ∑ i, P_t_hess xy i) ∂μn =
        ∫ xy, drift_integrand xy ∂μn + ∫ xy, laplacian_integrand xy ∂μn := by
      rw [← MeasureTheory.integral_add]
      · congr 1
        ext xy
        simp only [drift_integrand, laplacian_integrand, Φ_val, P_t_grad, P_t_hess]
        rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
        congr 1
        all_goals (congr 1; apply Finset.sum_congr rfl; intro i _; ring)
      · exact h_drift_int
      · exact h_laplacian_int

    -- Step 4: Apply bivariate Gaussian IBP to drift term
    -- For each i: ∫ y_i · G_i(x,y) dμ = ∫ (ρ · ∂G_i/∂x_i + ∂G_i/∂y_i) dμ
    -- where G_i = Φ((v-ρw)/σ) · ∂_i P_t g
    -- Pairs `x` and `y` into a point of `(ℝ × ℝ)ⁿ`
    let mkXY : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ × ℝ) := fun x y j => (x j, y j)

    -- `G_i(x, y) = Φ((v_t(x) - ρ w_t(y))/σ) · ∂_i(P_t g)(y)`
    let G_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) y i

    have h_IBP_drift : ∀ i : Fin n, ∫ xy, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn =
        ∫ xy, (ρ * gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i +
               gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
      intro i
      have h_rewrite : ∀ xy, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) =
          (y_coords xy) i * G_i i (x_coords xy) (y_coords xy) := by
        intro xy
        simp only [Φ_val, Φ_arg, P_t_grad, G_i, v, w]
      simp_rw [h_rewrite]
      have hdiff_x : ∀ y, Differentiable ℝ (fun x => G_i i x y) := by
        intro y
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have hv_diff : Differentiable ℝ (v_t t f) :=
          differentiable_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth
        have h_cdf_diff : Differentiable ℝ (fun x =>
            stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ)) := by
          intro x
          exact @differentiable_cdf_of_v_t_x' n f g t ρ y x hf hf_interior ht hf_smooth2 hf_grad_growth hρ_abs
        have h_const : Differentiable ℝ (fun _ : Fin n → ℝ => gradient' (ornsteinUhlenbeck' n t g) y i) :=
          differentiable_const _
        exact h_cdf_diff.mul h_const
      have hdiff_y : ∀ x, Differentiable ℝ (fun y => G_i i x y) := by
        intro x
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        have h_cdf_diff : Differentiable ℝ (fun y =>
            stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ)) := by
          intro y
          exact @differentiable_cdf_of_v_t_y' n g t ρ (v_t t f x) y hg hg_interior ht hg_smooth2 hg_grad_growth hρ_abs
        have hPt_grad_diff : Differentiable ℝ (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) :=
          differentiable_gradient_ornsteinUhlenbeck' g t i hg ht hg_smooth hg_grad_growth hg_hess_growth
        exact h_cdf_diff.mul hPt_grad_diff
      have hc1_joint : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => G_i i xy.1 xy.2) := by
        -- Both factors of `G_i` are `C¹` when `f, g` are `C³`
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        -- `v_t` is `C¹` when `f` is `C²` (`contDiff_v_t`)
        have hv_c1 : ContDiff ℝ 1 (v_t t f) :=
          contDiff_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth
        have hw_c1 : ContDiff ℝ 1 (v_t t g) :=
          contDiff_v_t g t hg hg_interior ht hg_smooth2 hg_grad_growth
        have h_inner_c1 : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            (v_t t f xy.1 - ρ * v_t t g xy.2) / σ) := by
          have hfst : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => v_t t f xy.1) :=
            hv_c1.comp contDiff_fst
          have hsnd : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => v_t t g xy.2) :=
            hw_c1.comp contDiff_snd
          have h_sub : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
              v_t t f xy.1 - ρ * v_t t g xy.2) := hfst.sub (hsnd.const_smul ρ)
          exact h_sub.div_const σ
        have h_std_smooth : ContDiff ℝ 1 stdNormalCDF := contDiff_stdNormalCDF 1
        have h_cdf_c1 : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            stdNormalCDF ((v_t t f xy.1 - ρ * v_t t g xy.2) / σ)) :=
          h_std_smooth.comp h_inner_c1
        -- `∇(P_t g)` is `C¹` when `g` is `C³`
        have hPt_grad_c1 : ContDiff ℝ 1 (fun y => gradient' (ornsteinUhlenbeck' n t g) y i) :=
          contDiff_gradient_ornsteinUhlenbeck' g t i hg hg_smooth hg_grad_growth hg_hess_growth
        have hPt_grad_c1_prod : ContDiff ℝ 1 (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
            gradient' (ornsteinUhlenbeck' n t g) xy.2 i) :=
          hPt_grad_c1.comp contDiff_snd
        exact h_cdf_c1.mul hPt_grad_c1_prod
      have hgrowth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x y, ‖G_i i x y‖ ≤ C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
        obtain ⟨C_grad, m_grad, hC_pos, hm_nn, hbound⟩ := hPtg_grad_bound
        refine ⟨C_grad, m_grad, hC_pos, hm_nn, fun x y => ?_⟩
        simp only [G_i]
        have hcdf_le : ‖stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
          exact stdNormalCDF_le_one _
        have hgrad_le : ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C_grad * (1 + ‖y‖ ^ m_grad) :=
          hbound y i
        calc ‖stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) * gradient' (ornsteinUhlenbeck' n t g) y i‖
            ≤ ‖stdNormalCDF _‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ := norm_mul_le _ _
          _ ≤ 1 * (C_grad * (1 + ‖y‖ ^ m_grad)) := by
              apply mul_le_mul hcdf_le hgrad_le (norm_nonneg _) zero_le_one'
          _ ≤ C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by
              simp only [one_mul]
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
              have h_nonneg : 0 ≤ ‖x‖ ^ m_grad := Real.rpow_nonneg (norm_nonneg x) m_grad
              linarith
      have hgrad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ x y j, ‖gradient' (fun x' => G_i i x' y) x j‖ + ‖gradient' (fun y' => G_i i x y') y j‖ ≤
                   C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
        obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hG_grad_bound
        exact ⟨C, m, hC_pos, hm_nn, fun x y j => hbound i x y j⟩
      exact gaussianIBP_conditional_bivariate_y (G_i i) ρ hρ_abs hdiff_x hdiff_y hc1_joint hgrowth hgrad_growth i

    -- Step 5: derivatives of `Φ((v - ρw)/σ)`
    have h_grad_Φ_y : ∀ xy i,
        gradient' (fun y' => stdNormalCDF ((v xy - ρ * v_t t g y') / σ)) (y_coords xy) i =
          -(ρ / σ) * φ_val xy * gradient' (v_t t g) (y_coords xy) i := by
      intro xy i
      have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
      have h := gradient_conditionalCDF_y_formula' g t (x_coords xy) (y_coords xy) ρ (v xy)
                  hρ_abs hg hg_interior ht hg_smooth2 hg_grad_growth
      simp only [φ_val, Φ_arg, v, w, σ] at h ⊢
      exact congr_fun h i

    have h_grad_Φ_x : ∀ xy i,
        gradient' (fun x' => stdNormalCDF ((v_t t f x' - ρ * w xy) / σ)) (x_coords xy) i =
          (1 / σ) * φ_val xy * gradient' (v_t t f) (x_coords xy) i := by
      intro xy i
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      have h := gradient_conditionalCDF_x_formula' f t (x_coords xy) (y_coords xy) ρ (w xy)
                  hρ_abs hf hf_interior ht hf_smooth2 hf_grad_growth
      simp only [φ_val, Φ_arg, v, w, σ] at h ⊢
      exact congr_fun h i

    -- Step 6: Apply chain rule: ∂_i P_t g = φ(w) · ∂_i w_t
    have h_Pt_to_wt : ∀ xy i, P_t_grad xy i = stdNormalPDF (w xy) * grad_w xy i := by
      intro xy i
      exact h_chain_rule xy i

    -- Step 6.5: Integrability of Φ_val * P_t_hess
    have h_int_phi_hess : ∀ i, MeasureTheory.Integrable (fun xy => Φ_val xy * P_t_hess xy i) μn := by
      intro i
      exact integrable_cdf_times_hessian_y ρ hρ t f g g hf hg hf_interior hg_interior
        hf_smooth.continuous hg_smooth.continuous hPtg_hess_bound hPtg_hess_cont i

    -- Step 7: Cancellation of Laplacian terms
    have h_laplacian_cancel :
        ∫ xy, laplacian_integrand xy ∂μn +
        (-∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn) = 0 := by
      simp only [laplacian_integrand, P_t_hess, Φ_val]
      rw [MeasureTheory.integral_finsetSum]
      · ring_nf
      · intro i _
        obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hPtg_hess_bound
        have h_poly : MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
            C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m)) μn :=
          integrable_polynomial_bivariateGaussian ρ hρ C m hm_nn
        apply MeasureTheory.Integrable.mono' h_poly
        · exact (h_int_phi_hess i).aestronglyMeasurable
        · filter_upwards with xy
          have hcdf_le : ‖stdNormalCDF (Φ_arg xy)‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalCDF_nonneg _)]
            exact stdNormalCDF_le_one _
          have hhess_le : ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i‖ ≤
              C * (1 + ‖y_coords xy‖^m) := hbound (y_coords xy) i i
          have h_y_norm_le : ‖y_coords xy‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) :=
            y_coords_norm_le_sum xy
          calc ‖stdNormalCDF (Φ_arg xy) *
                  gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i‖
              ≤ ‖stdNormalCDF (Φ_arg xy)‖ *
                  ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) (y_coords xy) i‖ :=
                norm_mul_le _ _
            _ ≤ 1 * (C * (1 + ‖y_coords xy‖^m)) := by
                apply mul_le_mul hcdf_le hhess_le (norm_nonneg _) zero_le_one'
            _ ≤ C * (1 + (∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖))^m) := by
                simp only [one_mul]
                gcongr

    -- Step 8: Combine remaining terms
    have h_final_form :
        ∫ xy, Φ_val xy * deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn =
        -(ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (w xy) *
          (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
      classical
      have h_drift_term_int :
          ∀ i, MeasureTheory.Integrable
            (fun xy => (y_coords xy) i * (Φ_val xy * P_t_grad xy i)) μn := by
        intro i
        exact integrable_drift_term_y ρ hρ t f g g hf hg hf_interior hg_interior
          hf_smooth.continuous hg_smooth.continuous hPtg_grad_bound hPtg_grad_cont i

      rw [h_expand_deriv, h_split]

      -- Rewrite drift integral via IBP
      have h_drift_eq :
          ∫ xy, drift_integrand xy ∂μn =
            -∑ i, ∫ xy, (ρ * gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i +
                   gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
        have h_sum :
            ∫ xy, ∑ i, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn =
              ∑ i, ∫ xy, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn :=
          MeasureTheory.integral_finsetSum _ (fun i _ => h_drift_term_int i)
        calc
          ∫ xy, drift_integrand xy ∂μn
              = ∫ xy, -∑ i, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  congr 1; ext xy; simp [drift_integrand, mul_comm, mul_left_comm]
          _ = -∫ xy, ∑ i, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  rw [MeasureTheory.integral_neg]
          _ = -∑ i, ∫ xy, (y_coords xy) i * (Φ_val xy * P_t_grad xy i) ∂μn := by
                  rw [h_sum]
          _ = -∑ i, ∫ xy, (ρ * gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i +
                     gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i) ∂μn := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro i _
                  exact h_IBP_drift i

      -- Product rule expansions for the gradients of G_i
      have h_grad_Gi_y : ∀ xy i,
          gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i =
            gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
              (y_coords xy) i * P_t_grad xy i +
            Φ_val xy * P_t_hess xy i := by
        intro xy i
        -- `gradient'_cdf_mul_ouGrad` with the roles of `f` and `g` exchanged
        have h := gradient'_cdf_mul_ouGrad g f t ρ σ (y_coords xy) (x_coords xy) i
          hρ_abs ht rfl hg hg_interior hg_smooth hg_grad_growth hg_hess_growth
        simp only [G_i, Φ_val, Φ_arg, P_t_grad, P_t_hess, v, w] at h ⊢
        exact h

      have h_grad_Gi_x : ∀ xy i,
          gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i =
            gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
              (x_coords xy) i * P_t_grad xy i := by
        intro xy i
        let A : (Fin n → ℝ) → ℝ := fun x =>
          stdNormalCDF ((v_t t f x - ρ * w xy) / σ)
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have hA_diff : DifferentiableAt ℝ A (x_coords xy) := by
          have h := @differentiable_cdf_of_v_t_x' n f g t ρ (y_coords xy) (x_coords xy)
            hf hf_interior ht hf_smooth2 hf_grad_growth hρ_abs
          simpa [A] using h
        have h_grad_mul_const :=
          gradient_mul_const (c := P_t_grad xy i) (f := A) (y := x_coords xy) hA_diff
        have h_gradA : gradient' A (x_coords xy) i =
            gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i := rfl
        have h_comp := congrArg (fun v => v i) h_grad_mul_const
        simp only [Pi.smul_apply, smul_eq_mul] at h_comp
        have h_Gi_eq : ∀ x, G_i i x (y_coords xy) = A x * P_t_grad xy i := by
          intro x
          simp only [G_i, A, P_t_grad, w]
        have h_fun_eq : (fun x => G_i i x (y_coords xy)) = (fun x => A x * P_t_grad xy i) := by
          ext x; exact h_Gi_eq x
        rw [h_fun_eq, h_comp, mul_comm, h_gradA]

      have h_int_each : ∀ i, Integrable (fun xy =>
          gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i +
          ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i * P_t_grad xy i)) μn := by
        intro i
        have h_rewrite : ∀ xy, gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i +
            ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i * P_t_grad xy i) =
            (gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i + ρ * gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i) - Φ_val xy * P_t_hess xy i := by
          intro xy
          have h1 := h_grad_Gi_y xy i
          have h2 := h_grad_Gi_x xy i
          rw [h2]
          have h1' : gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i =
              gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i - Φ_val xy * P_t_hess xy i :=
            eq_sub_of_add_eq h1
          rw [h1']
          ring
        simp_rw [h_rewrite]
        apply Integrable.sub
        · apply Integrable.add
          · -- gradient(G_i)(y) is integrable from polynomial bound
            exact integrable_Fi_gradient_snd ρ hρ G_i hG_grad_bound
              (fun i j => (hG_grad_cont i j).2) i
          · -- ρ * gradient(G_i)(x) is integrable
            apply Integrable.const_mul
            exact integrable_Fi_gradient_fst ρ hρ G_i hG_grad_bound
              (fun i j => (hG_grad_cont i j).1) i
        · exact h_int_phi_hess i

      rw [h_drift_eq]
      have h_drift_expand :
          -∑ i, ∫ xy, (ρ * gradient' (fun x => G_i i x (y_coords xy)) (x_coords xy) i +
                 gradient' (fun y => G_i i (x_coords xy) y) (y_coords xy) i) ∂μn =
            -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                               (x_coords xy) i * P_t_grad xy i) +
                     (gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                               (y_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i)) ∂μn := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        congr 1
        ext xy
        rw [h_grad_Gi_x xy i, h_grad_Gi_y xy i]
      rw [h_drift_expand]

      -- Cancel Laplacian terms
      have h_lap_cancel' :
          ∫ xy, laplacian_integrand xy ∂μn =
            ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn := by
        have h := eq_neg_of_add_eq_zero_left h_laplacian_cancel
        simpa using h
      rw [h_lap_cancel']
      have h_cancel :
          -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                               (x_coords xy) i * P_t_grad xy i) +
                     (gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                               (y_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i)) ∂μn
            + ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn =
          -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                               (x_coords xy) i * P_t_grad xy i) +
                     gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                               (y_coords xy) i * P_t_grad xy i) ∂μn := by
        have h_sum_split : ∀ i,
            ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                           (x_coords xy) i * P_t_grad xy i) +
                 (gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                           (y_coords xy) i * P_t_grad xy i +
                 Φ_val xy * P_t_hess xy i)) ∂μn =
              ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                           (x_coords xy) i * P_t_grad xy i) +
                 gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                           (y_coords xy) i * P_t_grad xy i) ∂μn +
              ∫ xy, Φ_val xy * P_t_hess xy i ∂μn := by
          intro i
          rw [← MeasureTheory.integral_add]
          · congr 1
            ext xy
            ring
          · have h_rewrite : ∀ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                           (x_coords xy) i * P_t_grad xy i) +
                 gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                           (y_coords xy) i * P_t_grad xy i) =
                gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i +
                ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i * P_t_grad xy i) := by
              intro xy; ring
            simp_rw [h_rewrite]
            exact h_int_each i
          · exact h_int_phi_hess i
        simp_rw [h_sum_split, Finset.sum_add_distrib]
        simp only [neg_add, add_assoc, neg_add_cancel, add_zero]
      calc
        -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                               (x_coords xy) i * P_t_grad xy i) +
                     (gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                               (y_coords xy) i * P_t_grad xy i +
                     Φ_val xy * P_t_hess xy i)) ∂μn
            + ∑ i, ∫ xy, Φ_val xy * P_t_hess xy i ∂μn
            = -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                               (x_coords xy) i * P_t_grad xy i) +
                     gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                               (y_coords xy) i * P_t_grad xy i) ∂μn := h_cancel
        _ = -(ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (w xy) *
            (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
          have h_integrand_eq : ∀ xy,
              -∑ i, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) =
              -(ρ / σ) * φ_val xy * stdNormalPDF (w xy) *
                (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) := by
            intro xy
            simp_rw [h_grad_Φ_y xy, h_grad_Φ_x xy, h_Pt_to_wt xy]
            simp only [grad_v, grad_w]
            rw [← Finset.sum_neg_distrib]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          have h_int_eq : (∫ xy, -∑ i, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) ∂μn) =
              -(ρ / σ) * ∫ xy, φ_val xy * stdNormalPDF (w xy) *
                (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
            have h_eq : (fun xy => -∑ i, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i)) =
                (fun xy => -(ρ / σ) * (φ_val xy * stdNormalPDF (w xy) *
                  (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)))) := by
              ext xy
              rw [h_integrand_eq xy]
              ring
            rw [h_eq, ← integral_const_mul]
          have h_sum_int : -∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) ∂μn =
              ∫ xy, -∑ i, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) ∂μn := by
            have h1 : ∑ i, ∫ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) ∂μn =
                ∫ xy, ∑ i, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                        (x_coords xy) i * P_t_grad xy i) +
                   gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                            (y_coords xy) i * P_t_grad xy i) ∂μn := by
              have h_int_each' : ∀ i ∈ Finset.univ, Integrable (fun xy =>
                  ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i * P_t_grad xy i) +
                  gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i) μn := by
                intro i _
                have h_rewrite : ∀ xy, (ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ))
                             (x_coords xy) i * P_t_grad xy i) +
                       gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ))
                                 (y_coords xy) i * P_t_grad xy i) =
                      gradient' (fun y => stdNormalCDF ((v xy - ρ * v_t t g y) / σ)) (y_coords xy) i * P_t_grad xy i +
                      ρ * (gradient' (fun x => stdNormalCDF ((v_t t f x - ρ * w xy) / σ)) (x_coords xy) i * P_t_grad xy i) := by
                    intro xy; ring
                simp_rw [h_rewrite]
                exact h_int_each i
              exact (MeasureTheory.integral_finsetSum _ h_int_each').symm
            rw [h1, ← integral_neg]
          rw [h_sum_int, h_int_eq]

    convert h_final_form using 2

  exact h_combine



end Gaussian
