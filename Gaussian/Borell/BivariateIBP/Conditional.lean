import Gaussian.Bivariate.Density.HasPDF
import Gaussian.Borell.BivariateIBP.ArithmeticHelpers
import Gaussian.Borell.BivariateIBP.CompositionGrowth
import Gaussian.Borell.BivariateIBP.GradientGrowth
import Gaussian.Borell.BivariateIBP.ConditionalIntegrability
import Gaussian.Borell.BivariateIBP.GradientAffine
import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate
import Gaussian.OU.PolynomialGrowth.TimesGaussian

/-!
# Gaussian integration by parts for a correlated pair

For `ρ`-correlated standard Gaussian vectors `(X, Y)` on `ℝⁿ` and a smooth `F` of polynomial
growth, `gaussianIBP_conditional_bivariate` proves
`E[X_i F(X, Y)] = E[∂F/∂x_i(X, Y) + ρ ∂F/∂y_i(X, Y)]`.
The proof writes `Y = ρX + σZ` with `σ = √(1 - ρ²)` and `Z` independent of `X` (the pushforward
identity of `bivariateGaussian_pi_eq_prod_map`), integrates by parts in `X` for each fixed `Z`,
and integrates over `Z`. This is the integration by parts in the proof of Lemma 2.2 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The product of `n` copies of `bivariateGaussian ρ` is the pushforward of `γₙ ⊗ γₙ` under
`(x, z) ↦ (j ↦ (x j, ρ * x j + σ * z j))`, where `σ = √(1 - ρ²)`. -/
lemma bivariateGaussian_pi_eq_prod_map {n : ℕ} (ρ : ℝ) :
    let σ := Real.sqrt (1 - ρ^2)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ) :=
      fun ⟨x, z⟩ j => (x j, ρ * x j + σ * z j)
    μn = (γn.prod γn).map ψ := by
  intro σ γn μn ψ
  let γ := ProbabilityTheory.gaussianReal 0 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let c : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => gaussianCoupling ρ (xy i)
  -- ψ = c ∘ e.symm
  have hψ_eq : ψ = fun p => c (e.symm p) := by
    ext ⟨x, z⟩ j
    · simp only [ψ, c, e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
        gaussianCoupling_apply]
    · simp only [ψ, c, e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
        gaussianCoupling_apply, σ]
  -- (Measure.pi (fun _ => γ.prod γ)).map c = μn by pi_map_pi
  have h_pi_map_c : (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map c = μn := by
    have h_c_form : c = fun xy i => gaussianCoupling ρ (xy i) := rfl
    rw [h_c_form, MeasureTheory.Measure.pi_map_pi]
    · rfl
    · intro j
      apply Measurable.aemeasurable
      exact (gaussianCoupling ρ).measurable
  -- (γn.prod γn).map e.symm = Measure.pi (fun _ => γ.prod γ)
  have h_mp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => γ) (fun _ => γ)
  have h_e_inv : (γn.prod γn).map e.symm = MeasureTheory.Measure.pi (fun _ => γ.prod γ) :=
    (h_mp.symm e).map_eq
  rw [hψ_eq]
  have hc_meas : Measurable c := by
    apply Measurable.of_eval
    intro j
    exact (gaussianCoupling ρ).measurable.comp (measurable_pi_apply j)
  rw [← h_pi_map_c, ← h_e_inv, MeasureTheory.Measure.map_map hc_meas e.symm.measurable]
  rfl

set_option maxHeartbeats 1900000
/-- Gaussian integration by parts in `X` for `ρ`-correlated standard Gaussian vectors
`(X, Y)`, `|ρ| < 1`:

  E_ρ[X_i · F(X, Y)] = E_ρ[∂F/∂x_i(X, Y) + ρ · ∂F/∂y_i(X, Y)],

for `F` differentiable (separately and jointly) with `F` and its partial gradients bounded by
`C (1 + ‖x‖^m + ‖y‖^m)`.

Writing `Y = ρX + σZ` with `Z` independent of `X`, this is integration by parts in `X` for
`G(X) = F(X, ρX + σZ)` at fixed `Z`, followed by integration over `Z`. -/
lemma gaussianIBP_conditional_bivariate {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : |ρ| < 1)
    (hF_diff_x : ∀ y, Differentiable ℝ (fun x => F x y))
    (hF_diff_y : ∀ x, Differentiable ℝ (fun y => F x y))
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (hF_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x y, ‖F x y‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m))
    (hF_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x y i, ‖gradient' (fun x' => F x' y) x i‖ + ‖gradient' (fun y' => F x y') y i‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    ∀ i : Fin n,
    ∫ xy, (x_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn =
    ∫ xy, (gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
           ρ * gradient' (fun y => F (x_coords xy) y) (y_coords xy) i) ∂μn := by
  intro μn x_coords y_coords i
  let σ := Real.sqrt (1 - ρ^2)
  -- Change of variables Y = ρX + σZ, with Z standard Gaussian independent of X
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have h1 : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
    linarith
  have hσ_ne_zero : σ ≠ 0 := ne_of_gt hσ_pos
  have hσ_sq : σ^2 = 1 - ρ^2 := Real.sq_sqrt (by nlinarith [(sq_lt_one_iff_abs_lt_one ρ).mpr hρ])

  -- G(x, z) = F(x, ρx + σz)
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => F x (fun j => ρ * x j + σ * z j)

  -- Chain rule: ∂G/∂x_i = ∂F/∂x_i + ρ ∂F/∂y_i, evaluated at y = ρx + σz
  have h_chain_rule : ∀ x z,
      gradient' (fun x' => G x' z) x i =
      gradient' (fun x' => F x' (fun j => ρ * x j + σ * z j)) x i +
      ρ * gradient' (fun y => F x y) (fun j => ρ * x j + σ * z j) i := by
    intro x z
    let y₀ := fun j => ρ * x j + σ * z j
    exact gradient_affine_composition F ρ σ x z i hF_diff_x hF_diff_y hF_joint

  -- γn is the n-dimensional standard Gaussian
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- Differentiability and growth bounds for G, from those of F
  obtain ⟨C_F, m_F, hC_F_pos, hm_F_nn, hF_bound⟩ := hF_growth
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, hF_grad_bound⟩ := hF_grad_growth

  have hG_diff : ∀ z, Differentiable ℝ (fun x => G x z) := fun z =>
    G_differentiable (ρ := ρ) (σ := σ) hF_joint z

  have hG_growth : ∀ z, ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ x, ‖G x z‖ ≤ C' * (1 + ‖x‖^m') := fun z =>
    G_growth_bound (ρ := ρ) (σ := σ) hC_F_pos hm_F_nn hF_bound z

  have hG_grad_growth : ∀ z, ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖fderiv ℝ (fun x' => G x' z) x‖ ≤ C' * (1 + ‖x‖^m') := fun z =>
    G_gradient_growth_bound (ρ := ρ) (σ := σ) hF_diff_x hF_diff_y hF_joint hC_grad_pos hm_grad_nn hF_grad_bound z

  -- Integration by parts in x for each fixed z (`gaussianIBP_poly`)

  have h_ibp_for_fixed_z : ∀ z,
      ∫ x, x i * G x z ∂γn = ∫ x, gradient' (fun x' => G x' z) x i ∂γn := fun z => by
    obtain ⟨C', m', hC'_pos, hm'_nn, hG_bound⟩ := hG_growth z
    obtain ⟨C'', m'', hC''_pos, hm''_nn, hG_grad_bound⟩ := hG_grad_growth z
    have hG_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖G x z‖ ≤ C * (1 + ‖x‖^m) := ⟨C', m', hC'_pos, hm'_nn, hG_bound⟩
    have hG_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ (fun x' => G x' z) x‖ ≤ C * (1 + ‖x‖^m) :=
      ⟨C'', m'', hC''_pos, hm''_nn, hG_grad_bound⟩
    exact gaussianIBP_poly (fun x => G x z) i (hG_diff z) hG_growth' hG_grad_growth'

  have h_grad_identity : ∀ x z,
      gradient' (fun x' => G x' z) x i =
      gradient' (fun x' => F x' (fun j => ρ * x j + σ * z j)) x i +
      ρ * gradient' (fun y => F x y) (fun j => ρ * x j + σ * z j) i := h_chain_rule

  -- The computation:
  --   ∫ x_i F(x, y) dμn = ∫∫ x_i G(x, z) dγn(x) dγn(z)            (change of variables)
  --                     = ∫∫ ∂G/∂x_i dγn(x) dγn(z)                 (Fubini, IBP for fixed z)
  --                     = ∫∫ (∂F/∂x_i + ρ ∂F/∂y_i) dγn(x) dγn(z)   (chain rule)
  --                     = ∫ (∂F/∂x_i + ρ ∂F/∂y_i) dμn              (change of variables back)

  -- At z = (y - ρx)/σ the right-hand integrand is the chain-rule expression for G
  have h_integrand_eq : ∀ xy : Fin n → ℝ × ℝ,
      let x := x_coords xy
      let y := y_coords xy
      gradient' (fun x' => G x' (fun j => (y j - ρ * x j) / σ)) x i =
      gradient' (fun x' => F x' y) x i + ρ * gradient' (fun y' => F x y') y i := by
    intro xy
    simp only [x_coords, y_coords]
    let x := fun k => (xy k).1
    let y := fun k => (xy k).2
    let z := fun j => (y j - ρ * x j) / σ
    -- ρx + σz = ρx + σ(y - ρx)/σ = y
    have h_y_eq : (fun j => ρ * x j + σ * z j) = y := by
      ext j
      simp only [z]
      field_simp
      ring
    have := h_grad_identity x z
    simp only [G, z, h_y_eq] at this ⊢
    exact this

  -- ψ(x, z) = (j ↦ (x_j, ρx_j + σz_j))
  let ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ × ℝ) := fun ⟨x, z⟩ j => (x j, ρ * x j + σ * z j)

  -- x_coords ∘ ψ = fst and y_coords ∘ ψ = ρ • fst + σ • snd
  have hψ_x : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ), x_coords (ψ xz) = xz.1 := fun ⟨x, z⟩ => rfl
  have hψ_y : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ), y_coords (ψ xz) = fun j => ρ * xz.1 j + σ * xz.2 j :=
    fun ⟨x, z⟩ => rfl

  -- F ∘ ψ = G
  have hFG : ∀ x z, F (x_coords (ψ (x, z))) (y_coords (ψ (x, z))) = G x z := fun x z => by
    simp only [hψ_x, hψ_y, G]

  -- The gradient terms also match under ψ
  have hGrad : ∀ x z,
      gradient' (fun x' => F x' (y_coords (ψ (x, z)))) (x_coords (ψ (x, z))) i +
      ρ * gradient' (fun y' => F (x_coords (ψ (x, z))) y') (y_coords (ψ (x, z))) i =
      gradient' (fun x' => G x' z) x i := fun x z => by
    simp only [hψ_x, hψ_y, G]
    exact (h_grad_identity x z).symm

  let γn_prod := γn.prod γn
  have hψ_meas : Measurable ψ := by
    apply Measurable.of_eval
    intro j
    apply Measurable.prodMk
    · exact measurable_pi_apply j |>.comp measurable_fst
    · have h1 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ρ * p.1 j) :=
        measurable_const.mul (measurable_pi_apply j |>.comp measurable_fst)
      have h2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => σ * p.2 j) :=
        measurable_const.mul (measurable_pi_apply j |>.comp measurable_snd)
      exact h1.add h2

  -- μn = (γn ⊗ γn).map ψ: the identity `bivariateGaussian_pi_eq_prod_map`, re-proved here
  have h_μn_eq : μn = γn_prod.map ψ := by
    let γ := ProbabilityTheory.gaussianReal 0 1
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    let c : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => gaussianCoupling ρ (xy i)
    have hψ_eq : ψ = fun p => c (e.symm p) := by
      ext ⟨x, z⟩ j
      · simp only [ψ, c, e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
          MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
          gaussianCoupling_apply]
      · simp only [ψ, c, e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
          MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk,
          gaussianCoupling_apply, σ]
    have h_pi_map_c : (MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)).map c = μn := by
      have h_c_form : c = fun xy i => gaussianCoupling ρ (xy i) := rfl
      rw [h_c_form, MeasureTheory.Measure.pi_map_pi]
      · rfl
      · intro j
        apply Measurable.aemeasurable
        exact (gaussianCoupling ρ).measurable
    have h_mp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => γ) (fun _ => γ)
    have h_e_inv : (γn.prod γn).map e.symm = MeasureTheory.Measure.pi (fun _ => γ.prod γ) :=
      (h_mp.symm e).map_eq
    rw [hψ_eq]
    have hc_meas : Measurable c := by
      apply Measurable.of_eval
      intro j
      exact (gaussianCoupling ρ).measurable.comp (measurable_pi_apply j)
    rw [← h_pi_map_c, ← h_e_inv, MeasureTheory.Measure.map_map hc_meas e.symm.measurable]
    rfl

  -- Integrals over μn as integrals over γn ⊗ γn
  have h_measure_equiv : ∀ f : (Fin n → ℝ × ℝ) → ℝ,
      Measurable f →
      Integrable f μn →
      ∫ xy, f xy ∂μn = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), f (ψ xz) ∂γn_prod := fun f hf_meas _ => by
    rw [h_μn_eq]
    rw [MeasureTheory.integral_map hψ_meas.aemeasurable hf_meas.aestronglyMeasurable]

  -- Integrability of the pulled-back integrands on γn ⊗ γn
  have h_int_LHS :
      Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => xz.1 i * G xz.1 xz.2) γn_prod :=
    conditional_IBP_LHS_integrable (ρ := ρ) (σ := σ) hF_joint hC_F_pos hm_F_nn hF_bound i

  have h_int_RHS : Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
      gradient' (fun x' => G x' xz.2) xz.1 i) γn_prod :=
    conditional_IBP_RHS_integrable (ρ := ρ) (σ := σ) hρ hF_diff_x hF_diff_y hF_joint
      hC_grad_pos hm_grad_nn hF_grad_bound i

  -- The left side, pulled back
  have h_LHS : ∫ xy, (x_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn =
      ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), xz.1 i * G xz.1 xz.2 ∂γn_prod := by
    have h_eq : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
        (x_coords (ψ xz) i) * F (x_coords (ψ xz)) (y_coords (ψ xz)) = xz.1 i * G xz.1 xz.2 := by
      intro ⟨x, z⟩
      simp only [hψ_x, hψ_y, G]
    let f : (Fin n → ℝ × ℝ) → ℝ := fun xy => (x_coords xy i) * F (x_coords xy) (y_coords xy)
    have hf_meas : Measurable f := by
      apply Measurable.mul
      · exact measurable_pi_apply i |>.fst
      · -- F is jointly differentiable, hence continuous, hence measurable
        have hg : Measurable (fun a : Fin n → ℝ × ℝ => (x_coords a, y_coords a)) := by
          apply Measurable.prodMk
          · exact Measurable.of_eval (fun j => measurable_pi_apply j |>.fst)
          · exact Measurable.of_eval (fun j => measurable_pi_apply j |>.snd)
        exact hF_joint.continuous.measurable.comp hg
    have hf_int : Integrable f μn := by
      have h_equiv :=
        (MeasureTheory.integrable_map_measure (μ := γn_prod) (f := ψ) (g := f)
          (hg := hf_meas.aestronglyMeasurable) (hf := hψ_meas.aemeasurable))
      have h_map : Integrable f μn ↔ Integrable (fun xz => f (ψ xz)) γn_prod := by
        rw [h_μn_eq]
        change Integrable f (Measure.map ψ γn_prod) ↔ Integrable (f ∘ ψ) γn_prod
        exact h_equiv
      have h_pull : Integrable (fun xz => f (ψ xz)) γn_prod := by
        simpa [f, hψ_x, hψ_y, G] using h_int_LHS
      exact h_map.mpr h_pull
    rw [h_measure_equiv f hf_meas hf_int]

  -- Fubini, then integration by parts in x for each z
  have h_fubini_ibp : ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), xz.1 i * G xz.1 xz.2 ∂γn_prod =
      ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), gradient' (fun x' => G x' xz.2) xz.1 i ∂γn_prod := by
    rw [MeasureTheory.integral_prod_symm _ h_int_LHS]
    rw [MeasureTheory.integral_prod_symm _ h_int_RHS]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    exact h_ibp_for_fixed_z z

  -- Chain rule inside the integral
  have h_grad_rewrite : ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), gradient' (fun x' => G x' xz.2) xz.1 i ∂γn_prod =
      ∫ xz : (Fin n → ℝ) × (Fin n → ℝ),
        (gradient' (fun x' => F x' (fun j => ρ * xz.1 j + σ * xz.2 j)) xz.1 i +
         ρ * gradient' (fun y => F xz.1 y) (fun j => ρ * xz.1 j + σ * xz.2 j) i) ∂γn_prod := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ⟨x, z⟩
    exact h_grad_identity x z

  -- The right side, pulled back
  have h_RHS : ∫ xz : (Fin n → ℝ) × (Fin n → ℝ),
        (gradient' (fun x' => F x' (fun j => ρ * xz.1 j + σ * xz.2 j)) xz.1 i +
         ρ * gradient' (fun y => F xz.1 y) (fun j => ρ * xz.1 j + σ * xz.2 j) i) ∂γn_prod =
      ∫ xy, (gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
             ρ * gradient' (fun y => F (x_coords xy) y) (y_coords xy) i) ∂μn := by
    let g : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
      gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
      ρ * gradient' (fun y => F (x_coords xy) y) (y_coords xy) i
    -- x_coords ∘ ψ = fst and y_coords ∘ ψ = ρ • fst + σ • snd
    have h_eq : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
        g (ψ xz) = gradient' (fun x' => F x' (fun j => ρ * xz.1 j + σ * xz.2 j)) xz.1 i +
                   ρ * gradient' (fun y => F xz.1 y) (fun j => ρ * xz.1 j + σ * xz.2 j) i := by
      intro ⟨x, z⟩
      simp only [g, hψ_x, hψ_y]
    have hg_meas : Measurable g := by
      -- Measurability of the gradient terms, via fderiv with parameters
      let h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p =>
        gradient' (fun x => F x p.2) p.1 i +
        ρ * gradient' (fun y => F p.1 y) p.2 i
      have hcoords_meas :
          Measurable (fun a : Fin n → ℝ × ℝ => (x_coords a, y_coords a)) := by
        apply Measurable.prodMk
        · exact Measurable.of_eval (fun j => measurable_pi_apply j |>.fst)
        · exact Measurable.of_eval (fun j => measurable_pi_apply j |>.snd)
      have h_gradx_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          gradient' (fun x => F x p.2) p.1 i) := by
        let f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun y x => F x y
        have h_cont : Continuous f.uncurry := by
          change Continuous ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ Prod.swap)
          exact hF_joint.continuous.comp continuous_swap
        have h_meas_fderiv :
            Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun x => F x p.1) p.2 (Pi.single i 1)) := by
          simpa [f] using
            (measurable_fderiv_apply_const_with_param (𝕜 := ℝ) (f := f) h_cont (Pi.single i 1))
        have h_meas_fderiv' :
            Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun x => F x p.2) p.1 (Pi.single i 1)) := by
          change Measurable
            ((fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun x => F x p.1) p.2 (Pi.single i 1)) ∘ Prod.swap)
          exact h_meas_fderiv.comp measurable_swap
        have h_eq :
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gradient' (fun x => F x p.2) p.1 i) =
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun x => F x p.2) p.1 (Pi.single i 1)) := by
          ext p
          exact gradient_eq_fderiv i ((hF_diff_x p.2).differentiableAt)
        simpa [h_eq] using h_meas_fderiv'
      have h_grady_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          gradient' (fun y => F p.1 y) p.2 i) := by
        let f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => F x y
        have h_cont : Continuous f.uncurry := by
          change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2)
          exact hF_joint.continuous
        have h_meas_fderiv :
            Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun y => F p.1 y) p.2 (Pi.single i 1)) := by
          simpa [f] using
            (measurable_fderiv_apply_const_with_param (𝕜 := ℝ) (f := f) h_cont (Pi.single i 1))
        have h_eq :
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gradient' (fun y => F p.1 y) p.2 i) =
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (fun y => F p.1 y) p.2 (Pi.single i 1)) := by
          ext p
          exact gradient_eq_fderiv i ((hF_diff_y p.1).differentiableAt)
        simpa [h_eq] using h_meas_fderiv
      have h_meas_h : Measurable h := by
        exact (h_gradx_meas.add (measurable_const.mul h_grady_meas))
      change Measurable (h ∘ fun a : Fin n → ℝ × ℝ => (x_coords a, y_coords a))
      exact h_meas_h.comp hcoords_meas
    have hg_int : Integrable g μn := by
      have h_equiv :=
        (MeasureTheory.integrable_map_measure (μ := γn_prod) (f := ψ) (g := g)
          (hg := hg_meas.aestronglyMeasurable) (hf := hψ_meas.aemeasurable))
      have h_map : Integrable g μn ↔ Integrable (fun xz => g (ψ xz)) γn_prod := by
        rw [h_μn_eq]
        change Integrable g (Measure.map ψ γn_prod) ↔ Integrable (g ∘ ψ) γn_prod
        exact h_equiv
      have h_pull : Integrable (fun xz => g (ψ xz)) γn_prod := by
        have h_ae : (fun xz => g (ψ xz)) =ᵐ[γn_prod]
            (fun xz => gradient' (fun x' => G x' xz.2) xz.1 i) := by
          refine ae_of_all _ ?_
          intro xz
          rcases xz with ⟨x, z⟩
          simpa [g, hψ_x, hψ_y] using (hGrad x z)
        exact (MeasureTheory.integrable_congr h_ae).2 h_int_RHS
      exact h_map.mpr h_pull
    symm
    rw [h_measure_equiv g hg_meas hg_int]

  calc ∫ xy, (x_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn
      = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), xz.1 i * G xz.1 xz.2 ∂γn_prod := h_LHS
    _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ), gradient' (fun x' => G x' xz.2) xz.1 i ∂γn_prod := h_fubini_ibp
    _ = ∫ xz : (Fin n → ℝ) × (Fin n → ℝ),
          (gradient' (fun x' => F x' (fun j => ρ * xz.1 j + σ * xz.2 j)) xz.1 i +
           ρ * gradient' (fun y => F xz.1 y) (fun j => ρ * xz.1 j + σ * xz.2 j) i) ∂γn_prod := h_grad_rewrite
    _ = ∫ xy, (gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
               ρ * gradient' (fun y => F (x_coords xy) y) (y_coords xy) i) ∂μn := h_RHS

end Gaussian
