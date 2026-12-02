import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.BakryLedoux.WeightedQuantile
import Gaussian.BakryLedoux.Growth.Quantile
import Gaussian.BakryLedoux.Growth.Tools
import Gaussian.BakryLedoux.Gap.Basic
import Gaussian.BakryLedoux.Gap.Nonneg
import Gaussian.Isoperimetry.Profile

/-!
# Pointwise algebra for the Bakry–Ledoux gap

Coordinate computations behind the cancellation in the gap identity: the weighted-quantile term
in explicit form, the scalar identity `bakryLedoux_rational_cancellation`, gradients of the weight
`Wfun = 1/(φ(v)·√(1+Γv))` and of `ΓuFun = φ(v)²·Γv`, the explicit expansion of `Γ(W, Γu)`,
Cauchy–Schwarz bounds for the Hessian-gradient contraction, and the integrability of the terms
of the post-IBP integrand.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! ### Integral linearity and elementary helpers -/

lemma integral_linear_combo_three {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C : α → ℝ) (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    (-(1 / 2 : ℝ)) * (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - (∫ x, C x ∂μ)
      = ∫ x, (-(1 / 2 : ℝ)) * A x - B x - C x ∂μ := by
  have hA' : Integrable (fun x => (-(1 / 2 : ℝ)) * A x) μ := hA.const_mul _
  have hAB : Integrable (fun x => (-(1 / 2 : ℝ)) * A x - B x) μ := hA'.sub hB
  calc
    (-(1 / 2 : ℝ)) * (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - (∫ x, C x ∂μ)
        = ((-(1 / 2 : ℝ)) * (∫ x, A x ∂μ) - (∫ x, B x ∂μ)) - (∫ x, C x ∂μ) := by ring
    _ = ((∫ x, (-(1 / 2 : ℝ)) * A x ∂μ) - (∫ x, B x ∂μ)) - (∫ x, C x ∂μ) := by
          rw [← MeasureTheory.integral_const_mul (r := (-(1 / 2 : ℝ))) (f := A) (μ := μ)]
    _ = (∫ x, (-(1 / 2 : ℝ)) * A x - B x ∂μ) - (∫ x, C x ∂μ) := by
          rw [(MeasureTheory.integral_sub hA' hB).symm]
    _ = ∫ x, ((-(1 / 2 : ℝ)) * A x - B x) - C x ∂μ := by
          rw [(MeasureTheory.integral_sub hAB hC).symm]
    _ = ∫ x, (-(1 / 2 : ℝ)) * A x - B x - C x ∂μ := by
          rfl

lemma integral_sub_sub_three {α : Type} [MeasurableSpace α] (μ : Measure α)
    (A B C : α → ℝ) (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - (∫ x, C x ∂μ)
      = ∫ x, A x - B x - C x ∂μ := by
  have hAB : Integrable (fun x => A x - B x) μ := hA.sub hB
  calc
    (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - (∫ x, C x ∂μ)
        = ((∫ x, A x ∂μ) - (∫ x, B x ∂μ)) - (∫ x, C x ∂μ) := by ring
    _ = (∫ x, A x - B x ∂μ) - (∫ x, C x ∂μ) := by
      rw [(MeasureTheory.integral_sub hA hB).symm]
    _ = ∫ x, (A x - B x) - C x ∂μ := by
      rw [(MeasureTheory.integral_sub hAB hC).symm]
    _ = ∫ x, A x - B x - C x ∂μ := by rfl

lemma denom_ne_zero {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    Real.sqrt (1 + carreduChampSelfEuc v x) ≠ 0 := by
  have hΓv_nn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
  exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))

lemma differentiableAt_ofLp_update {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f) (coords : Fin n → ℝ) (k : Fin n) :
    DifferentiableAt ℝ (fun t => f (WithLp.toLp 2 (Function.update coords k t))) (coords k) := by
  have h_toLp : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
  have hf' : ContDiff ℝ 1 (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) :=
    hf.comp (h_toLp.of_le (m := (1 : WithTop ℕ∞)) (withTopNatInf_le_top (1 : WithTop ℕ∞)))
  have h_update : DifferentiableAt ℝ (Function.update coords k) (coords k) :=
    (hasFDerivAt_update coords (coords k)).differentiableAt
  have h_f_at_update :
      DifferentiableAt ℝ (fun y : Fin n → ℝ => f (WithLp.toLp 2 y))
        (Function.update coords k (coords k)) :=
    (hf'.differentiable (by norm_num)).differentiableAt
  exact h_f_at_update.comp (coords k) h_update

lemma cross_swap {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) :
    (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i)
      = ∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j := by
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [eHess_symmetric v hv x i j]

lemma eGrad_stdNormalPDF_comp {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 1 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => stdNormalPDF (v y)) x k
      = (-(v x) * stdNormalPDF (v x)) * eGrad v x k := by
  have h :=
    eGrad_comp_scalar stdNormalPDF v
      (contDiff_stdNormalPDF.of_le (m := (1 : WithTop ℕ∞))
        (withTopNatInf_le_top (1 : WithTop ℕ∞))) hv x k
  change eGrad (stdNormalPDF ∘ v) x k =
    (-(v x) * stdNormalPDF (v x)) * eGrad v x k
  simpa [Function.comp, (stdNormalPDF_hasDerivAt (v x)).deriv, mul_assoc, mul_left_comm, mul_comm] using h

lemma eGrad_stdNormalPDF_sq_comp {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 1 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => (stdNormalPDF (v y))^2) x k
      = (-2 * v x * (stdNormalPDF (v x))^2) * eGrad v x k := by
  have h :=
    eGrad_comp_scalar stdNormalPDF_sq v
      (contDiff_stdNormalPDF_sq.of_le (m := (1 : WithTop ℕ∞))
        (withTopNatInf_le_top (1 : WithTop ℕ∞))) hv x k
  change eGrad (stdNormalPDF_sq ∘ v) x k =
    (-2 * v x * (stdNormalPDF (v x))^2) * eGrad v x k
  simpa [stdNormalPDF_sq, Function.comp, deriv_stdNormalPDF_sq (v x), mul_assoc, mul_left_comm, mul_comm] using h

lemma abs_carreduChampEuc_le_fderiv_mul {n : ℕ} (f g : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    |carreduChampEuc f g x| ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ := by
  have h_CS :
      |carreduChampEuc f g x| ≤
        Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) *
          Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) := by
    have h_pos :
        (∑ i : Fin n, eGrad f x i * eGrad g x i) ≤
          Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) *
            Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) := by
      simpa using
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin n => eGrad f x i)
          (fun i : Fin n => eGrad g x i))
    have h_neg :
        -(∑ i : Fin n, eGrad f x i * eGrad g x i) ≤
          Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) *
            Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) := by
      have h_neg_sum :
          -(∑ i : Fin n, eGrad f x i * eGrad g x i) =
            ∑ i : Fin n, (-eGrad f x i) * eGrad g x i := by
        simp only [Finset.sum_neg_distrib, neg_mul]
      rw [h_neg_sum]
      calc
        (∑ i : Fin n, (-eGrad f x i) * eGrad g x i) ≤
            Real.sqrt (∑ i : Fin n, (-eGrad f x i)^2) *
              Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) := by
                simpa using
                  (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
                    (fun i : Fin n => -eGrad f x i) (fun i : Fin n => eGrad g x i))
        _ = Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) *
              Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) := by
                congr 1
                simp
    simpa [carreduChampEuc] using (abs_le.mpr ⟨by linarith, h_pos⟩)
  have hf_bd :
      Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) ≤ ‖fderiv ℝ f x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm f x hf
  have hg_bd :
      Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) ≤ ‖fderiv ℝ g x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm g x hg
  exact le_trans h_CS (by gcongr)

/-- Explicit form of the weighted-quantile `Γ` term when `∇u = φ(v) ∇v`: it equals
`φ(v) (Γv/√(1+Γv) - v ⟨∇v, (∇²v) ∇v⟩ / (1+Γv)^{3/2})`. -/
lemma carreduChamp_weightedQuantile_u_explicit {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (h_grad_rel : ∀ x i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i)
    (x : GaussianSpaceEuc n) :
    carreduChamp_weightedQuantile_u u v x =
      stdNormalPDF (v x) *
        (carreduChampSelfEuc v x / Real.sqrt (1 + carreduChampSelfEuc v x) -
          v x *
            (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) /
              (Real.sqrt (1 + carreduChampSelfEuc v x))^3) := by
  have h1 := carreduChamp_weightedQuantile_u_eq_phi_times_sum u v h_grad_rel x
  have h2 := sum_weightedQuantile_eGrad_mul_eGrad v x
  calc
    carreduChamp_weightedQuantile_u u v x
        = stdNormalPDF (v x) *
            ∑ i : Fin n, weightedQuantile_eGrad v x i * eGrad v x i := h1
    _ = stdNormalPDF (v x) *
          (carreduChampSelfEuc v x / Real.sqrt (1 + carreduChampSelfEuc v x) -
            v x *
              (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x j i) /
                (Real.sqrt (1 + carreduChampSelfEuc v x))^3) := by
          exact congrArg (fun t => stdNormalPDF (v x) * t) h2

/-- The scalar identity behind the cancellation in the Bakry–Ledoux gap: with `d² = 1 + γ`, the
combination of the three pointwise terms reduces to `(φ/d) H - (φ/(4 d³)) GG`. -/
lemma bakryLedoux_rational_cancellation (φ d γ z H C GG : ℝ)
    (hφ : φ ≠ 0) (hd : d ≠ 0) (hd_sq : d ^ 2 = 1 + γ) :
    (1 / 2 : ℝ) *
          (2 * φ *
            (-z^2 * γ^2 / d + z * (1 + 2 * γ) * C / d^3 -
              (1 / 4 : ℝ) * GG / d^3)) +
        (1 / (φ * d)) *
          (φ^2 * H + φ^2 * γ + z^2 * φ^2 * γ^2 + 2 * (-z) * φ^2 * C) -
        φ * (γ / d - z * C / d^3) =
      (φ / d) * H - (1 / 4 : ℝ) * (φ / d^3) * GG := by
  field_simp [hφ, hd]
  rw [hd_sq]
  ring

lemma carreduChampEuc_one_sub_left {n : ℕ} (f g : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f) (x : GaussianSpaceEuc n) :
    carreduChampEuc (fun y => 1 - f y) g x = -carreduChampEuc f g x := by
  have h_grad_const : ∀ k : Fin n,
      eGrad (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x k = 0 := by
    intro k
    simp only [eGrad]
    exact gradient'_const 1 x.ofLp k
  have h_eGrad : ∀ k : Fin n,
      eGrad (fun y => 1 - f y) x k = -eGrad f x k := by
    intro k
    have hsub :=
      eGrad_sub (f₁ := fun _ : GaussianSpaceEuc n => (1 : ℝ)) (f₂ := f)
        (hf₁ := contDiff_const) (hf₂ := hf) x k
    change eGrad ((fun _ : GaussianSpaceEuc n => (1 : ℝ)) - f) x k = -eGrad f x k
    simpa [Pi.sub_apply, h_grad_const] using hsub
  calc
    carreduChampEuc (fun y => 1 - f y) g x
        = ∑ k : Fin n, (-eGrad f x k) * eGrad g x k := by
            simp only [carreduChampEuc, h_eGrad, neg_mul, Finset.sum_neg_distrib]
    _ = ∑ k : Fin n, -(eGrad f x k * eGrad g x k) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    _ = -∑ k : Fin n, eGrad f x k * eGrad g x k := by
          simp
    _ = -carreduChampEuc f g x := by
          simp only [carreduChampEuc]

lemma continuous_ouGenerator_carreduChampSelfEuc {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) :
    Continuous (fun x => ouGeneratorEuc (carreduChampSelfEuc u) x) := by
  have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
  have hΓu_cd2 : ContDiff ℝ 2 (carreduChampSelfEuc u) :=
    carreduChampSelfEuc_contDiff u (k := (2 : ℕ∞)) (by
      change ContDiff ℝ 3 u
      exact hu3)
  have hΓu_cd2' : ContDiff ℝ ((0 : ℕ∞) + 2) (carreduChampSelfEuc u) := by
    simpa using hΓu_cd2
  simpa using
    (ouGeneratorEuc_contDiff (f := carreduChampSelfEuc u) (k := (0 : ℕ∞)) hΓu_cd2').continuous

lemma continuous_carreduChamp2Euc {n : ℕ} (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) :
    Continuous (fun x => carreduChamp2Euc u x) := by
  have hLGamma_cont : Continuous fun x => ouGeneratorEuc (carreduChampSelfEuc u) x :=
    continuous_ouGenerator_carreduChampSelfEuc u hu_smooth
  have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
  have hLu_cd1 : ContDiff ℝ 1 (fun x => ouGeneratorEuc u x) := by
    have hu3' : ContDiff ℝ ((1 : ℕ∞) + 2) u := by
      change ContDiff ℝ 3 u
      exact hu3
    simpa using (ouGeneratorEuc_contDiff (f := u) (k := (1 : ℕ∞)) hu3')
  have hΓuLu_cont : Continuous fun x => carreduChampEuc u (fun y => ouGeneratorEuc u y) x := by
    have hΓuLu_cd0 : ContDiff ℝ 0 (fun x => carreduChampEuc u (fun y => ouGeneratorEuc u y) x) := by
      have hu1' : ContDiff ℝ ((0 : ℕ∞) + 1) u := by simpa using hu1
      have hLu1' : ContDiff ℝ ((0 : ℕ∞) + 1) (fun y => ouGeneratorEuc u y) := by
        simpa using hLu_cd1
      simpa using
        (carreduChampEuc_contDiff (f := u) (g := fun y => ouGeneratorEuc u y)
          (k := (0 : ℕ∞)) hu1' hLu1')
    exact hΓuLu_cd0.continuous
  have h_sub : Continuous fun x =>
      ouGeneratorEuc (carreduChampSelfEuc u) x -
        (2 : ℝ) * carreduChampEuc u (fun y => ouGeneratorEuc u y) x :=
    hLGamma_cont.sub (continuous_const.mul hΓuLu_cont)
  have h_all : Continuous fun x =>
      (1 / 2 : ℝ) *
        (ouGeneratorEuc (carreduChampSelfEuc u) x -
          (2 : ℝ) * carreduChampEuc u (fun y => ouGeneratorEuc u y) x) :=
    continuous_const.mul h_sub
  simpa [carreduChamp2Euc, mul_assoc] using h_all

lemma integrable_one_sub_mul_carreduChamp2Euc {n : ℕ}
    (u weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => (1 - weight x) * carreduChamp2Euc u x)
      (gaussianMeasureEuc n) := by
  obtain ⟨C_W, m_W, hC_W, hm_W, h_W_bound⟩ := hweight_growth
  have h_1mW_bound : ∀ x, ‖1 - weight x‖ ≤ (1 + C_W) * (1 + ‖x‖^m_W) :=
    one_sub_poly_growth h_W_bound
  have hu3 : ContDiff ℝ 3 u := hu_smooth.of_le (by norm_num)
  obtain ⟨C1, m1, hC1, hm1, h1⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨C2, m2, hC2, hm2, h2⟩ := hu_deriv_growth 2 (by norm_num)
  obtain ⟨C3, m3, hC3, hm3, h3⟩ := hu_deriv_growth 3 (by norm_num)
  obtain ⟨C_G2, m_G2, hC_G2, hm_G2, h_G2_bound⟩ :=
    carreduChamp2Euc_polyGrowth u hu3
      ⟨C1, m1, hC1, hm1, h1⟩ ⟨C2, m2, hC2, hm2, h2⟩ ⟨C3, m3, hC3, hm3, h3⟩
  obtain ⟨C_prod, m_prod, hC_prod, hm_prod, h_prod_bound⟩ :=
    mul_polyGrowth (by linarith : 0 < 1 + C_W) hm_W hC_G2 hm_G2
      h_1mW_bound h_G2_bound
  have h_bound : ∀ x, ‖(1 - weight x) * carreduChamp2Euc u x‖ ≤
      C_prod * (1 + ‖x‖^m_prod) := by
    intro x
    simpa using h_prod_bound x
  have h_meas : AEStronglyMeasurable
      (fun x => (1 - weight x) * carreduChamp2Euc u x)
      (gaussianMeasureEuc n) := by
    have h_cont : Continuous fun x => 1 - weight x :=
      continuous_const.sub hweight_smooth.continuous
    have hΓ2_cont : Continuous fun x => carreduChamp2Euc u x :=
      continuous_carreduChamp2Euc u hu_smooth
    exact (h_cont.mul hΓ2_cont).aestronglyMeasurable
  exact polyGrowth_integrable_gaussianEuc _ h_meas C_prod m_prod hC_prod hm_prod h_bound

lemma integrable_carreduChamp_weightedQuantile_u {n : ℕ}
    (u v : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u) (hv_smooth : ContDiff ℝ 3 v)
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 1 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m))
    (hv_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => carreduChamp_weightedQuantile_u u v x)
      (gaussianMeasureEuc n) := by
  have hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hv_deriv_growth 0 (by norm_num)
    refine ⟨C, m, hC, hm, ?_⟩
    intro x
    simpa [iteratedFDeriv_zero_eq_comp] using h x
  have hv_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ v x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hv_deriv_growth 1 (by norm_num)
    refine ⟨C, m, hC, hm, ?_⟩
    intro x
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact h x
  have hv_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * (1 + ‖x‖^m) :=
    hv_deriv_growth 2 (by norm_num)
  obtain ⟨C_wQ, m_wQ, hC_wQ, hm_wQ, h_wQ_bound⟩ :=
    weightedQuantile_grad_growth v hv_smooth hv_growth hv_grad_growth hv_hess_growth
  have hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hu_deriv_growth 1 (by norm_num)
    refine ⟨C, m, hC, hm, ?_⟩
    intro x
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact h x
  obtain ⟨C_u, m_u, hC_u, hm_u, h_u_bound⟩ := hu_grad_growth
  have h_wQ_norm : ∀ x, ‖‖fderiv ℝ (weightedQuantile v) x‖‖ ≤
      C_wQ * (1 + ‖x‖^m_wQ) := by
    intro x
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact h_wQ_bound x
  have h_u_norm : ∀ x, ‖‖fderiv ℝ u x‖‖ ≤ C_u * (1 + ‖x‖^m_u) := by
    intro x
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact h_u_bound x
  obtain ⟨C_prod, m_prod, hC_prod, hm_prod, h_prod_bound⟩ :=
    mul_polyGrowth hC_wQ hm_wQ hC_u hm_u h_wQ_norm h_u_norm
  have h_bound : ∀ x, ‖carreduChamp_weightedQuantile_u u v x‖ ≤
      C_prod * (1 + ‖x‖^m_prod) := by
    intro x
    have hwQ_smooth : ContDiff ℝ 1 (weightedQuantile v) := by
      exact weightedQuantile_contDiff (n := n) (k := 1) v (by
        change ContDiff ℝ 3 v
        exact hv_smooth)
    have hwQ_diff : DifferentiableAt ℝ (weightedQuantile v) x :=
      (hwQ_smooth.differentiable (by norm_num)).differentiableAt
    have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu1.differentiable (by norm_num)).differentiableAt
    have h_abs :=
      abs_carreduChampEuc_le_fderiv_mul (weightedQuantile v) u x hwQ_diff hu_diff
    have h_eq : carreduChamp_weightedQuantile_u u v x =
        carreduChampEuc (weightedQuantile v) u x := by
      exact (carreduChampEuc_weightedQuantile_eq (u := u) (v := v) hv_smooth x).symm
    rw [h_eq, Real.norm_eq_abs]
    have h_bound' : |carreduChampEuc (weightedQuantile v) u x| ≤
        ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ := h_abs
    have h_nonneg : 0 ≤ ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      |carreduChampEuc (weightedQuantile v) u x|
          ≤ ‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖ := h_bound'
      _ = ‖‖fderiv ℝ (weightedQuantile v) x‖ * ‖fderiv ℝ u x‖‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
      _ ≤ C_prod * (1 + ‖x‖^m_prod) := by
        simpa using h_prod_bound x
  have h_meas : AEStronglyMeasurable
      (fun x => carreduChamp_weightedQuantile_u u v x)
      (gaussianMeasureEuc n) := by
    have hwQ_smooth : ContDiff ℝ 1 (weightedQuantile v) := by
      exact weightedQuantile_contDiff (n := n) (k := 1) v (by
        change ContDiff ℝ 3 v
        exact hv_smooth)
    have hu1 : ContDiff ℝ 1 u := hu_smooth.of_le (by norm_num)
    have h_cont : Continuous (fun x => carreduChampEuc (weightedQuantile v) u x) := by
      have hwQ1 : ContDiff ℝ ((0 : ℕ∞) + 1) (weightedQuantile v) := by
        simpa using hwQ_smooth
      have hu1' : ContDiff ℝ ((0 : ℕ∞) + 1) u := by
        simpa using hu1
      exact (carreduChampEuc_contDiff (f := weightedQuantile v) (g := u)
        (k := (0 : ℕ∞)) hwQ1 hu1').continuous
    have h_eq : (fun x => carreduChamp_weightedQuantile_u u v x) =
        fun x => carreduChampEuc (weightedQuantile v) u x := by
      funext x
      exact (carreduChampEuc_weightedQuantile_eq (u := u) (v := v) hv_smooth x).symm
    rw [h_eq]
    exact h_cont.aestronglyMeasurable
  exact polyGrowth_integrable_gaussianEuc _ h_meas C_prod m_prod hC_prod hm_prod h_bound

lemma integrable_one_sub_mul_ouGenerator_carreduChampSelfEuc {n : ℕ}
    (u weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hweight_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖weight x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 3 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => (1 - weight x) *
      ouGeneratorEuc (carreduChampSelfEuc u) x) (gaussianMeasureEuc n) := by
  obtain ⟨C_W, m_W, hC_W, hm_W, h_W_bound⟩ := hweight_growth
  have h_1mW_bound : ∀ x, ‖1 - weight x‖ ≤ (1 + C_W) * (1 + ‖x‖^m_W) :=
    one_sub_poly_growth h_W_bound
  obtain ⟨C1, m1, hC1, hm1, h1⟩ := hu_deriv_growth 1 (by norm_num)
  obtain ⟨C2, m2, hC2, hm2, h2⟩ := hu_deriv_growth 2 (by norm_num)
  obtain ⟨C3, m3, hC3, hm3, h3⟩ := hu_deriv_growth 3 (by norm_num)
  obtain ⟨K, M, hM, h_LGamma_bound⟩ := ouGenerator_carreduChampSelf_poly_bound u
    (hu_smooth.of_le (by norm_num)) C1 C2 C3 m1 m2 m3
      hC1 hC2 hC3 hm1 hm2 hm3 h1 h2 h3
  have h_LGamma_euc : ∀ x, ‖ouGeneratorEuc (carreduChampSelfEuc u) x‖ ≤
      (|K| + 1) * (1 + ‖x‖^M) := by
    intro x
    have hx := h_LGamma_bound ((MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x)
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at hx
    have h_norm_le : ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖ ≤ ‖x‖ :=
      norm_toLp_symm_le x
    have h_pow : ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖^M ≤ ‖x‖^M :=
      Real.rpow_le_rpow (norm_nonneg _) h_norm_le hM
    have hpoly' : 0 ≤ 1 + ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖^M := by
      have h := Real.rpow_nonneg
        (norm_nonneg ((MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x)) M
      linarith
    have h_1poly_mono :
        1 + ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖^M ≤ 1 + ‖x‖^M := by
      linarith [h_pow]
    calc
      ‖ouGeneratorEuc (carreduChampSelfEuc u) x‖
          ≤ K * (1 + ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖^M) := hx
      _ ≤ |K| * (1 + ‖(MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)).symm x‖^M) := by
        apply mul_le_mul_of_nonneg_right (le_abs_self K) hpoly'
      _ ≤ |K| * (1 + ‖x‖^M) :=
        mul_le_mul_of_nonneg_left h_1poly_mono (abs_nonneg K)
      _ ≤ (|K| + 1) * (1 + ‖x‖^M) := by
        nlinarith [abs_nonneg K]
  obtain ⟨C_prod, m_prod, hC_prod, hm_prod, h_prod_bound⟩ :=
    mul_polyGrowth (by linarith : 0 < 1 + C_W) hm_W (by positivity : 0 < |K| + 1) hM
      h_1mW_bound h_LGamma_euc
  have h_bound : ∀ x, ‖(1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x‖ ≤
      C_prod * (1 + ‖x‖^m_prod) := by
    intro x
    simpa using h_prod_bound x
  have h_meas : AEStronglyMeasurable
      (fun x => (1 - weight x) * ouGeneratorEuc (carreduChampSelfEuc u) x)
      (gaussianMeasureEuc n) := by
    have h_weight_cont : Continuous fun x => 1 - weight x :=
      continuous_const.sub hweight_smooth.continuous
    have h_LGamma_cont : Continuous fun x => ouGeneratorEuc (carreduChampSelfEuc u) x :=
      continuous_ouGenerator_carreduChampSelfEuc u hu_smooth
    exact (h_weight_cont.mul h_LGamma_cont).aestronglyMeasurable
  exact polyGrowth_integrable_gaussianEuc _ h_meas C_prod m_prod hC_prod hm_prod h_bound

lemma integrable_carreduChamp_one_sub_weight_carreduChampSelfEuc {n : ℕ}
    (u weight : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (hweight_smooth : ContDiff ℝ 1 weight)
    (hweight_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ weight x‖ ≤ C * (1 + ‖x‖^m))
    (hu_deriv_growth : ∀ k : ℕ, k ≤ 2 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (1 + ‖x‖^m)) :
    Integrable (fun x => carreduChampEuc (fun y => 1 - weight y)
      (carreduChampSelfEuc u) x) (gaussianMeasureEuc n) := by
  obtain ⟨C_W, m_W, hC_W, hm_W, h_W_bound⟩ := hweight_grad_growth
  have h_1mW_bound : ∀ x, ‖fderiv ℝ (fun y => 1 - weight y) x‖ ≤
      C_W * (1 + ‖x‖^m_W) := by
    intro x
    have h_eq : fderiv ℝ (fun y => 1 - weight y) x = -fderiv ℝ weight x :=
      fderiv_const_sub (1 : ℝ)
    simpa [h_eq] using h_W_bound x
  have hu2 : ContDiff ℝ 2 u := hu_smooth.of_le (by norm_num)
  have hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C, m, hC, hm, h⟩ := hu_deriv_growth 1 (by norm_num)
    refine ⟨C, m, hC, hm, ?_⟩
    intro x
    rw [norm_fderiv_eq_norm_iteratedFDeriv_one]
    exact h x
  have hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m) :=
    hu_deriv_growth 2 (by norm_num)
  obtain ⟨C_Γu, m_Γu, hC_Γu, hm_Γu, h_Γu_bound⟩ :=
    carreduChampSelfEuc_fderiv_growth (n := n) u hu2 hu_grad_growth hu_hess_growth
  let F : GaussianSpaceEuc n → ℝ := fun x => ‖fderiv ℝ (fun y => 1 - weight y) x‖
  let G : GaussianSpaceEuc n → ℝ := fun x => ‖fderiv ℝ (carreduChampSelfEuc u) x‖
  have hF_bound : ∀ x, ‖F x‖ ≤ C_W * (1 + ‖x‖^m_W) := by
    intro x
    simpa [F, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      h_1mW_bound x
  have hG_bound : ∀ x, ‖G x‖ ≤ C_Γu * (1 + ‖x‖^m_Γu) := by
    intro x
    simp only [norm_norm, G]
    exact h_Γu_bound x
  obtain ⟨C_prod, m_prod, hC_prod, hm_prod, h_prod_bound⟩ :=
    mul_polyGrowth hC_W hm_W hC_Γu hm_Γu hF_bound hG_bound
  have h_bound : ∀ x, ‖carreduChampEuc (fun y => 1 - weight y)
      (carreduChampSelfEuc u) x‖ ≤ C_prod * (1 + ‖x‖^m_prod) := by
    intro x
    have h1mW_smooth : ContDiff ℝ 1 (fun y => 1 - weight y) :=
      contDiff_const.sub hweight_smooth
    have hf_diff : DifferentiableAt ℝ (fun y => 1 - weight y) x :=
      (h1mW_smooth.differentiable (by norm_num)).differentiableAt
    have hΓu_smooth : ContDiff ℝ 1 (carreduChampSelfEuc u) :=
      carreduChampSelfEuc_contDiff u (k := (1 : ℕ∞)) (by
        simpa using (hu_smooth.of_le (by norm_num)))
    have hΓu_diff : DifferentiableAt ℝ (carreduChampSelfEuc u) x :=
      (hΓu_smooth.differentiable (by norm_num)).differentiableAt
    have h_abs := abs_carreduChampEuc_le_fderiv_mul
      (fun y => 1 - weight y) (carreduChampSelfEuc u) x hf_diff hΓu_diff
    calc
      ‖carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x‖
          = |carreduChampEuc (fun y => 1 - weight y) (carreduChampSelfEuc u) x| :=
            Real.norm_eq_abs _
      _ ≤ F x * G x := by simpa [F, G] using h_abs
      _ = ‖F x * G x‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ C_prod * (1 + ‖x‖^m_prod) := by simpa using h_prod_bound x
  have h_meas : AEStronglyMeasurable
      (fun x => carreduChampEuc (fun y => 1 - weight y)
        (carreduChampSelfEuc u) x) (gaussianMeasureEuc n) := by
    have h1mW_smooth : ContDiff ℝ 1 (fun y => 1 - weight y) :=
      contDiff_const.sub hweight_smooth
    have hΓu_smooth : ContDiff ℝ 1 (carreduChampSelfEuc u) :=
      carreduChampSelfEuc_contDiff u (k := (1 : ℕ∞)) (by
        simpa using (hu_smooth.of_le (by norm_num)))
    have h_cont : Continuous (fun x => carreduChampEuc (fun y => 1 - weight y)
        (carreduChampSelfEuc u) x) := by
      have h_cd0 : ContDiff ℝ 0 (fun x => carreduChampEuc (fun y => 1 - weight y)
          (carreduChampSelfEuc u) x) :=
        carreduChampEuc_contDiff (k := (0 : ℕ∞))
          (f := fun y => 1 - weight y) (g := carreduChampSelfEuc u)
          (by simpa using h1mW_smooth) (by simpa using hΓu_smooth)
      exact h_cd0.continuous
    exact h_cont.aestronglyMeasurable
  exact polyGrowth_integrable_gaussianEuc _ h_meas C_prod m_prod hC_prod hm_prod h_bound

lemma eGrad_denom {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) x k
      = (1 / (2 * Real.sqrt (1 + carreduChampSelfEuc v x)))
          * eGrad (carreduChampSelfEuc v) x k := by
  -- Reduce to a one-variable derivative along coordinate `k`.
  simp only [eGrad]
  set coords := x.ofLp
  let ψ : ℝ → ℝ := fun t =>
    1 + carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))
  have hψ_diff : DifferentiableAt ℝ ψ (coords k) := by
    have hΓv_cd1 : ContDiff ℝ 1 (carreduChampSelfEuc v) :=
      contDiff_carreduChampSelfEuc v 1 (by
        change ContDiff ℝ 2 v
        exact hv)
    exact (differentiableAt_ofLp_update (f := carreduChampSelfEuc v) hΓv_cd1 coords k).const_add 1
  have hψ_ne : ψ (coords k) ≠ 0 := by
    have hΓv_nn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
    have hpos : 0 < 1 + carreduChampSelfEuc v x := by linarith
    have : ψ (coords k) = 1 + carreduChampSelfEuc v x := by simp only [Function.update_eq_self, WithLp.toLp_ofLp, ψ, coords]
    rw [this]
    exact ne_of_gt hpos
  have h_deriv_sqrt :
      deriv (fun t => Real.sqrt (ψ t)) (coords k) =
        deriv ψ (coords k) / (2 * Real.sqrt (ψ (coords k))) :=
    deriv_sqrt hψ_diff hψ_ne
  have hL : deriv (fun t => Real.sqrt (ψ t)) (coords k) =
      deriv (fun t => Real.sqrt (1 + carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))))
        (coords k) := by
    simp only [ψ]
  have hR : Real.sqrt (ψ (coords k)) = Real.sqrt (1 + carreduChampSelfEuc v x) := by
    simp only [Function.update_eq_self, WithLp.toLp_ofLp, ψ, coords]
  have hψ' : deriv ψ (coords k) =
      deriv (fun t => carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))) (coords k) := by
    simp only [deriv_const_add', ψ]
  have : deriv (fun t => Real.sqrt (1 + carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))))
        (coords k)
      = (1 / (2 * Real.sqrt (1 + carreduChampSelfEuc v x))) *
          deriv (fun t => carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))) (coords k) := by
    have := congrArg (fun z => z) h_deriv_sqrt
    simpa [hL, hR, hψ', div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h_deriv_sqrt
  dsimp [gradient']
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
  change
    deriv (fun t => Real.sqrt (1 + carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t))))
        (coords k)
      =
    (1 / (2 * Real.sqrt (1 + carreduChampSelfEuc v x))) *
      deriv (fun t => carreduChampSelfEuc v (WithLp.toLp 2 (Function.update coords k t)))
        (coords k)
  exact this

lemma eGrad_mul {n : ℕ} (f g : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => f y * g y) x k = eGrad f x k * g x + f x * eGrad g x k := by
  -- One-variable derivative along coordinate `k`; product rule.
  simp only [eGrad]
  set coords := x.ofLp
  let φf : ℝ → ℝ := fun t => f (WithLp.toLp 2 (Function.update coords k t))
  let φg : ℝ → ℝ := fun t => g (WithLp.toLp 2 (Function.update coords k t))
  have hφf : DifferentiableAt ℝ φf (coords k) := by
    simpa [φf] using differentiableAt_ofLp_update f hf coords k
  have hφg : DifferentiableAt ℝ φg (coords k) := by
    simpa [φg] using differentiableAt_ofLp_update g hg coords k
  have := deriv_mul (x := coords k) hφf hφg
  simp only [Function.update_eq_self, WithLp.toLp_ofLp, φf, coords, φg] at this
  dsimp [gradient']
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
  change
    deriv
        ((fun t => f (WithLp.toLp 2 (Function.update coords k t))) *
          fun t => g (WithLp.toLp 2 (Function.update coords k t)))
        (coords k)
      =
    deriv (fun t => f (WithLp.toLp 2 (Function.update coords k t))) (coords k) * g x +
      f x * deriv (fun t => g (WithLp.toLp 2 (Function.update coords k t))) (coords k)
  exact this

lemma eGrad_inv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f) (hf_ne : ∀ x, f x ≠ 0)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => (f y)⁻¹) x k = -((f x)⁻¹ ^ (2 : ℕ)) * eGrad f x k := by
  -- One-variable derivative along coordinate `k`; reciprocal rule.
  simp only [eGrad]
  set coords := x.ofLp
  let φ : ℝ → ℝ := fun t => f (WithLp.toLp 2 (Function.update coords k t))
  have hφ : DifferentiableAt ℝ φ (coords k) := by
    simpa [φ] using differentiableAt_ofLp_update f hf coords k
  have hφ_ne : φ (coords k) ≠ 0 := by
    simpa [φ, coords] using hf_ne x
  have h := deriv_inv'' (x := coords k) hφ hφ_ne
  simp only [Function.update_eq_self, WithLp.toLp_ofLp, pow_two, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_neg,
    mul_assoc, φ, coords] at h
  dsimp [gradient']
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
  have hinv_fun : (fun t => (φ t)⁻¹) = φ⁻¹ := by
    ext t
    rfl
  change deriv (fun t => (φ t)⁻¹) (coords k) =
    -((f x)⁻¹ ^ (2 : ℕ)) * deriv φ (coords k)
  rw [hinv_fun]
  simpa [φ, coords, pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-!
### Gradients of the weight and of `Γu`

Coordinate gradients of the weight `Wfun = 1/(φ(v)·√(1+Γv))` and of `ΓuFun = φ(v)²·Γv`, by the
product and inverse rules.
-/

/-- Coordinate gradient of `Wfun(x) = 1 / (φ(v x) * √(1 + Γv(x)))`, in inverse-of-product form. -/
lemma eGrad_Wfun {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => 1 / (stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y))) x k
      =
    -(eGrad (fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) x k) /
      (stdNormalPDF (v x) * Real.sqrt (1 + carreduChampSelfEuc v x)) ^ (2 : ℕ) := by
  -- `W = 1 / D` with `D = φ(v) · √(1 + Γv)`; reciprocal rule.
  let D : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)
  have hD_smooth : ContDiff ℝ 1 D := by
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
    have hφ : ContDiff ℝ 1 (fun y => stdNormalPDF (v y)) := by
      have hpdf1 : ContDiff ℝ 1 stdNormalPDF :=
        contDiff_stdNormalPDF.of_le (m := (1 : WithTop ℕ∞)) (withTopNatInf_le_top (1 : WithTop ℕ∞))
      change ContDiff ℝ 1 (stdNormalPDF ∘ v)
      exact hpdf1.comp hv1
    have hΓv : ContDiff ℝ 1 (fun y => carreduChampSelfEuc v y) := by
      exact carreduChampSelfEuc_contDiff (n := n) (k := (1 : ℕ∞)) v (by
        change ContDiff ℝ 2 v
        exact hv)
    have hinside : ContDiff ℝ 1 (fun y => 1 + carreduChampSelfEuc v y) :=
      contDiff_const.add hΓv
    have hinside_ne : ∀ y, (1 + carreduChampSelfEuc v y) ≠ 0 := by
      intro y
      have hΓv_nn : 0 ≤ carreduChampSelfEuc v y := carreduChampSelfEuc_nonneg v y
      exact ne_of_gt (by linarith)
    have hdenom : ContDiff ℝ 1 (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) :=
      ContDiff.sqrt hinside hinside_ne
    simpa [D] using hφ.mul hdenom
  have hD_ne : ∀ y, D y ≠ 0 := by
    intro y
    have hφ_pos : 0 < stdNormalPDF (v y) := stdNormalPDF_pos (v y)
    have hΓv_nn : 0 ≤ carreduChampSelfEuc v y := carreduChampSelfEuc_nonneg v y
    have hdenom_pos : 0 < Real.sqrt (1 + carreduChampSelfEuc v y) := by positivity
    exact mul_ne_zero (ne_of_gt hφ_pos) (ne_of_gt hdenom_pos)
  have h_inv := eGrad_inv (f := D) (hf := hD_smooth) hD_ne x k
  simpa [D, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using h_inv

/-- Product rule for `ΓuFun(y) = (φ(v y))^2 * Γv(y)`. -/
lemma eGrad_ΓuFun {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => (stdNormalPDF (v y))^2 * carreduChampSelfEuc v y) x k
      =
    eGrad (fun y => (stdNormalPDF (v y))^2) x k * carreduChampSelfEuc v x
      + (stdNormalPDF (v x))^2 * eGrad (carreduChampSelfEuc v) x k := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hφsq : ContDiff ℝ 1 (fun y => (stdNormalPDF (v y))^2) := by
    have hpdfsq1 : ContDiff ℝ 1 stdNormalPDF_sq :=
      contDiff_stdNormalPDF_sq.of_le (m := (1 : WithTop ℕ∞)) (withTopNatInf_le_top (1 : WithTop ℕ∞))
    change ContDiff ℝ 1 (stdNormalPDF_sq ∘ v)
    exact hpdfsq1.comp hv1
  have hΓv : ContDiff ℝ 1 (fun y => carreduChampSelfEuc v y) := by
    exact carreduChampSelfEuc_contDiff (n := n) (k := (1 : ℕ∞)) v (by
      change ContDiff ℝ 2 v
      exact hv)
  simpa using
    (eGrad_mul (f := fun y => (stdNormalPDF (v y))^2) (g := fun y => carreduChampSelfEuc v y)
      (hf := hφsq) (hg := hΓv) x k)

lemma eGrad_Wfun_simplified {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    let Γv : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc v y
    let denom : GaussianSpaceEuc n → ℝ := fun y => Real.sqrt (1 + Γv y)
    let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
    let Wfun : GaussianSpaceEuc n → ℝ := fun y => 1 / (φ y * denom y)
    eGrad Wfun x k
      =
    Wfun x *
      (v x * eGrad v x k -
        (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)) := by
  intro Γv denom φ Wfun
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hW_raw := eGrad_Wfun (v := v) hv x k
  -- Product rule for the denominator `D = φ(v) · √(1 + Γv)`.
  have hD :
      eGrad (fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) x k =
        eGrad (fun y => stdNormalPDF (v y)) x k * denom x +
          φ x * eGrad (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) x k := by
    simpa [denom, φ] using
      (eGrad_mul (f := fun y => stdNormalPDF (v y))
        (g := fun y => Real.sqrt (1 + carreduChampSelfEuc v y))
        (hf :=
          (contDiff_stdNormalPDF.of_le (m := (1 : WithTop ℕ∞))
              (withTopNatInf_le_top (1 : WithTop ℕ∞))).comp hv1)
        (hg :=
          (ContDiff.sqrt
            (contDiff_const.add
              (carreduChampSelfEuc_contDiff (k := (1 : ℕ∞)) v (by
                change ContDiff ℝ 2 v
                exact hv)))
            (by
              intro y
              have hΓv_nn : 0 ≤ carreduChampSelfEuc v y := carreduChampSelfEuc_nonneg v y
              exact ne_of_gt (by linarith))))
        x k)
  have hφ : eGrad (fun y => stdNormalPDF (v y)) x k = (-(v x) * φ x) * eGrad v x k := by
    simpa [φ] using eGrad_stdNormalPDF_comp (v := v) hv1 x k
  have hΓv : eGrad (carreduChampSelfEuc v) x k = 2 * ∑ i : Fin n, eGrad v x i * eHess v x i k :=
    eGrad_carreduChampSelf v (hv.of_le (by norm_num)) x k
  have hdenom :
      eGrad (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) x k
        = (1 / denom x) * ∑ i : Fin n, eGrad v x i * eHess v x i k := by
    have h0 := eGrad_denom (v := v) (hv := hv.of_le (by norm_num)) x k
    -- `∂ₖ√(1 + Γv) = ∂ₖΓv / (2√(1 + Γv))` and `∂ₖΓv = 2 ∑ᵢ ∂ᵢv ∂ᵢₖv`.
    calc
      eGrad (fun y => Real.sqrt (1 + carreduChampSelfEuc v y)) x k
          = (1 / (2 * denom x)) * eGrad (carreduChampSelfEuc v) x k := by
              simpa [denom] using h0
      _ = (1 / (2 * denom x)) * (2 * ∑ i : Fin n, eGrad v x i * eHess v x i k) := by
              simp only [one_div, mul_inv_rev, hΓv]
      _ = (1 / denom x) * ∑ i : Fin n, eGrad v x i * eHess v x i k := by
              ring
  have hnum :
      eGrad (fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) x k =
        (-(v x) * φ x) * eGrad v x k * denom x +
          φ x * ((1 / denom x) * ∑ i : Fin n, eGrad v x i * eHess v x i k) := by
    rw [hD, hφ, hdenom]
  -- Reciprocal rule: `∂ₖW = -∂ₖD / D²`.
  have hW' :
      eGrad Wfun x k =
        -((-(v x) * φ x) * eGrad v x k * denom x +
            φ x * ((1 / denom x) * ∑ i : Fin n, eGrad v x i * eHess v x i k)) /
          (φ x * denom x) ^ (2 : ℕ) := by
    have hW_raw' :
        eGrad Wfun x k =
          -(eGrad (fun y => stdNormalPDF (v y) * Real.sqrt (1 + carreduChampSelfEuc v y)) x k) /
            (φ x * denom x) ^ (2 : ℕ) := by
      simpa [Γv, Wfun, φ, denom, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using hW_raw
    simpa [hnum] using hW_raw'
  have hdenom_sq : (denom x) ^ 2 = 1 + Γv x := by
    have hΓv_nn : 0 ≤ Γv x := by simp only [Γv]; exact carreduChampSelfEuc_nonneg v x
    have : (Real.sqrt (1 + Γv x)) ^ 2 = 1 + Γv x := by
      simpa using (Real.sq_sqrt (show 0 ≤ 1 + Γv x by linarith))
    simpa [denom, pow_two] using this
  have hφ_ne : φ x ≠ 0 := (stdNormalPDF_pos (v x)).ne'
  have hdenom_ne : denom x ≠ 0 := denom_ne_zero (v := v) x
  rw [hW']
  rw [← hdenom_sq]
  simp only [mul_comm, mul_neg, neg_mul, mul_assoc, mul_left_comm, div_eq_mul_inv, one_mul, neg_add_rev, neg_neg,
    pow_two, mul_inv_rev, mul_eq_mul_left_iff, inv_eq_zero, Wfun]
  field_simp [Γv, Wfun, hφ_ne, hdenom_ne]
  ring_nf
  simp

lemma eGrad_ΓuFun_explicit {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    let Γv : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc v y
    let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
    eGrad (fun y => (φ y)^2 * Γv y) x k
      =
    (φ x)^2 * (2 * (∑ i : Fin n, eGrad v x i * eHess v x i k) - 2 * v x * Γv x * eGrad v x k) := by
  intro Γv φ
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hΓu := eGrad_ΓuFun (v := v) hv x k
  have hφsq : eGrad (fun y => (stdNormalPDF (v y))^2) x k = (-2 * v x * (φ x)^2) * eGrad v x k := by
    simpa [φ] using eGrad_stdNormalPDF_sq_comp (v := v) hv1 x k
  have hΓv_grad : eGrad (carreduChampSelfEuc v) x k = 2 * ∑ i : Fin n, eGrad v x i * eHess v x i k :=
    eGrad_carreduChampSelf v (hv.of_le (by norm_num)) x k
  calc
    eGrad (fun y => (φ y)^2 * Γv y) x k
        = (-2 * v x * (φ x)^2) * eGrad v x k * Γv x + (φ x)^2 * (2 * ∑ i : Fin n, eGrad v x i * eHess v x i k) := by
            simpa [Γv, φ, hφsq, hΓv_grad, mul_assoc, add_assoc, add_comm, add_left_comm] using hΓu
    _ = (φ x)^2 * (2 * (∑ i : Fin n, eGrad v x i * eHess v x i k) - 2 * v x * Γv x * eGrad v x k) := by
            ring

/-! ### Contraction identities for the Hessian and gradient -/

lemma cross_eq_sum_eGrad_mul_sum_eHess {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) :
    (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j)
      =
    ∑ k : Fin n, eGrad v x k * (∑ i : Fin n, eGrad v x i * eHess v x i k) := by
  symm
  calc
    (∑ k : Fin n, eGrad v x k * (∑ i : Fin n, eGrad v x i * eHess v x i k))
        = ∑ k : Fin n, ∑ i : Fin n, eGrad v x k * (eGrad v x i * eHess v x i k) := by
            simp only [Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ k : Fin n, eGrad v x k * (eGrad v x i * eHess v x i k) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring

lemma sum_sq_sum_eGrad_mul_eHess_eq_quarter_gammaGamma {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
      =
    (1 / 4 : ℝ) * carreduChampSelfEuc (carreduChampSelfEuc v) x := by
  have hΓv_grad :
      ∀ k : Fin n, eGrad (carreduChampSelfEuc v) x k = 2 * ∑ i : Fin n, eGrad v x i * eHess v x i k :=
    fun k => eGrad_carreduChampSelf v hv x k
  have h1 :
      (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
        =
      (1 / 4 : ℝ) * ∑ k : Fin n, (eGrad (carreduChampSelfEuc v) x k)^2 := by
    -- `∑ᵢ ∂ᵢv ∂ᵢₖv = ½ ∂ₖΓv`.
    have hk' : ∀ k : Fin n,
        (∑ i : Fin n, eGrad v x i * eHess v x i k) = (1 / 2 : ℝ) * eGrad (carreduChampSelfEuc v) x k := by
      intro k
      have := hΓv_grad k
      nlinarith
    calc
      (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
          = ∑ k : Fin n, ((1 / 2 : ℝ) * eGrad (carreduChampSelfEuc v) x k)^2 := by
              simp only [hk', one_div]
      _ = ∑ k : Fin n, (1 / 4 : ℝ) * (eGrad (carreduChampSelfEuc v) x k)^2 := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
      _ = (1 / 4 : ℝ) * ∑ k : Fin n, (eGrad (carreduChampSelfEuc v) x k)^2 := by
            simp only [one_div, Finset.mul_sum]
  have hGammaGamma :
      (∑ k : Fin n, (eGrad (carreduChampSelfEuc v) x k)^2)
        = carreduChampSelfEuc (carreduChampSelfEuc v) x := by
    simp only [carreduChampSelfEuc, carreduChampEuc, pow_two]
  simpa [hGammaGamma, mul_assoc] using h1

/-!
### Cauchy–Schwarz bounds for the Hessian-gradient contraction

Inequalities that control the `Γ(Γv)` term in the explicit expansion of `Γ(W, Γu)`.
-/

lemma sum_hess_grad_contraction_sq_le_hessNormSq_mul_gamma {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) :
    (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
      ≤ eHessNormSq v x * carreduChampSelfEuc v x := by
  -- For each fixed `k`, Cauchy–Schwarz in the inner sum over `i`.
  have h_inner :
      ∀ k : Fin n,
        (∑ i : Fin n, eGrad v x i * eHess v x i k) ^ 2
          ≤ (∑ i : Fin n, (eGrad v x i) ^ 2) * (∑ i : Fin n, (eHess v x i k) ^ 2) := by
    intro k
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => eGrad v x i) (g := fun i : Fin n => eHess v x i k))
  -- Sum over `k` and factor out `∑ᵢ (∂ᵢv)²`.
  calc
    (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
        = ∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k) ^ 2 := by
            simp only [pow_two]
    _ ≤ ∑ k : Fin n, (∑ i : Fin n, (eGrad v x i) ^ 2) * (∑ i : Fin n, (eHess v x i k) ^ 2) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          simpa [pow_two] using h_inner k
    _ = (∑ i : Fin n, (eGrad v x i) ^ 2) * ∑ k : Fin n, ∑ i : Fin n, (eHess v x i k) ^ 2 := by
          simp only [Finset.mul_sum, mul_comm]
    _ = (∑ i : Fin n, (eGrad v x i) ^ 2) * eHessNormSq v x := by
          -- `Finset.sum_comm` is applied once by hand; `simp` with it can loop.
          have hswap :
              (∑ k : Fin n, ∑ i : Fin n, (eHess v x i k) ^ 2)
                = ∑ i : Fin n, ∑ k : Fin n, (eHess v x i k) ^ 2 := by
            simpa using
              (Finset.sum_comm :
                (∑ k : Fin n, ∑ i : Fin n, (eHess v x i k) ^ 2)
                  = ∑ i : Fin n, ∑ k : Fin n, (eHess v x i k) ^ 2)
          simp only [eHessNormSq, hswap]
    _ = eHessNormSq v x * carreduChampSelfEuc v x := by
          simp only [carreduChampSelfEuc, carreduChampEuc, pow_two, mul_comm]

lemma carreduChampSelfEuc_carreduChampSelfEuc_le_four_mul_hessNormSq_mul_gamma
    {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    carreduChampSelfEuc (carreduChampSelfEuc v) x ≤
      4 * eHessNormSq v x * carreduChampSelfEuc v x := by
  -- `Γ(Γv) = 4 ∑ₖ (∑ᵢ ∂ᵢv ∂ᵢₖv)²`, then the Cauchy–Schwarz bound on that contraction.
  have h_contract :
      (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
        = (1 / 4 : ℝ) * carreduChampSelfEuc (carreduChampSelfEuc v) x :=
    sum_sq_sum_eGrad_mul_eHess_eq_quarter_gammaGamma (v := v) hv x
  have h_cs :
      (∑ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k)^2)
        ≤ eHessNormSq v x * carreduChampSelfEuc v x :=
    sum_hess_grad_contraction_sq_le_hessNormSq_mul_gamma (v := v) x
  have h_quarter :
      (1 / 4 : ℝ) * carreduChampSelfEuc (carreduChampSelfEuc v) x
        ≤ eHessNormSq v x * carreduChampSelfEuc v x := by
    simpa [h_contract] using h_cs
  have h0 : (0 : ℝ) ≤ 4 := by norm_num
  have h_mul := mul_le_mul_of_nonneg_left h_quarter h0
  simpa [mul_assoc, mul_left_comm, mul_comm] using h_mul

lemma gapCoeff1_mul_one_add_gamma_eq_gapCoeff2 {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    gapCoeff1 v x * (1 + carreduChampSelfEuc v x) = gapCoeff2 v x := by
  -- Unfold the coefficients and cancel `1 + Γv = (√(1 + Γv))²`.
  have hdenom_ne : Real.sqrt (1 + carreduChampSelfEuc v x) ≠ 0 := denom_ne_zero (v := v) x
  have h_nonneg : 0 ≤ 1 + carreduChampSelfEuc v x := by
    have hΓv_nn : 0 ≤ carreduChampSelfEuc v x := carreduChampSelfEuc_nonneg v x
    linarith
  have hsq : (Real.sqrt (1 + carreduChampSelfEuc v x)) ^ 2 = 1 + carreduChampSelfEuc v x :=
    Real.sq_sqrt h_nonneg
  simp only [gapCoeff1, gapCoeff2]
  field_simp [hdenom_ne]
  simp only [hsq]

lemma quarter_gapCoeff1_mul_gammaGamma_le_gapCoeff2_mul_hessNormSq
    {n : ℕ} (v : GaussianSpaceEuc n → ℝ) (hv : ContDiff ℝ 2 v) (x : GaussianSpaceEuc n) :
    (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x ≤
      gapCoeff2 v x * eHessNormSq v x := by
  have hΓΓ_le :
      carreduChampSelfEuc (carreduChampSelfEuc v) x ≤
        4 * eHessNormSq v x * carreduChampSelfEuc v x :=
    carreduChampSelfEuc_carreduChampSelfEuc_le_four_mul_hessNormSq_mul_gamma (v := v) hv x
  have hmul_nonneg : 0 ≤ (1 / 4 : ℝ) * gapCoeff1 v x := by
    have hpos : 0 < gapCoeff1 v x := gapCoeff1_pos v x
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hΓΓ_le hmul_nonneg
  have hcoeff :
      gapCoeff1 v x * carreduChampSelfEuc v x ≤ gapCoeff2 v x := by
    have hΓv_le : carreduChampSelfEuc v x ≤ 1 + carreduChampSelfEuc v x := by linarith
    have hgap1_nonneg : 0 ≤ gapCoeff1 v x := (gapCoeff1_pos v x).le
    have := mul_le_mul_of_nonneg_left hΓv_le hgap1_nonneg
    simpa [mul_assoc, gapCoeff1_mul_one_add_gamma_eq_gapCoeff2 (v := v) (x := x)] using this
  have hHess_nonneg : 0 ≤ eHessNormSq v x := by
    simp only [eHessNormSq]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h2 := mul_le_mul_of_nonneg_right hcoeff hHess_nonneg
  calc
    (1 / 4 : ℝ) * gapCoeff1 v x * carreduChampSelfEuc (carreduChampSelfEuc v) x
        = ((1 / 4 : ℝ) * gapCoeff1 v x) * carreduChampSelfEuc (carreduChampSelfEuc v) x := by ring
    _ ≤ ((1 / 4 : ℝ) * gapCoeff1 v x) * (4 * eHessNormSq v x * carreduChampSelfEuc v x) := by
          simpa [mul_assoc] using h1
    _ = (gapCoeff1 v x * carreduChampSelfEuc v x) * eHessNormSq v x := by ring
    _ ≤ (gapCoeff2 v x) * eHessNormSq v x := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using h2

/-- Explicit expansion of `Γ(W,Γu)` for `W = 1/(φ(v) * √(1+Γv))` and `Γu = φ(v)^2 * Γv`.

The term `Γ(Γv)` (a sum of squares) is kept explicit, since it does not simplify away
pointwise; it is controlled by the Cauchy–Schwarz bounds above. -/
lemma carreduChampEuc_Wfun_ΓuFun_explicit {n : ℕ} (v : GaussianSpaceEuc n → ℝ)
    (hv : ContDiff ℝ 3 v) (x : GaussianSpaceEuc n) :
    let Γv : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc v y
    let denom : GaussianSpaceEuc n → ℝ := fun y => Real.sqrt (1 + Γv y)
    let φ : GaussianSpaceEuc n → ℝ := fun y => stdNormalPDF (v y)
    let Wfun : GaussianSpaceEuc n → ℝ := fun y => 1 / (φ y * denom y)
    let ΓuFun : GaussianSpaceEuc n → ℝ := fun y => (φ y)^2 * Γv y
    carreduChampEuc Wfun ΓuFun x
      =
    2 * (φ x) *
        (-(v x)^2 * (Γv x)^2 / denom x
          + v x * (1 + 2 * Γv x) *
              (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j) / (denom x)^3
          - (1 / 4 : ℝ) * carreduChampSelfEuc (Γv) x / (denom x)^3) := by
  intro Γv denom φ Wfun ΓuFun
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  -- Expand `Γ(W, Γu)` as a sum over coordinates.
  simp only [carreduChampEuc]
  have hW : ∀ k : Fin n,
      eGrad Wfun x k =
        Wfun x *
          (v x * eGrad v x k -
            (∑ i : Fin n, eGrad v x i * eHess v x i k) / (1 + Γv x)) := by
    intro k
    simpa [Γv, denom, φ, Wfun] using eGrad_Wfun_simplified (v := v) hv2 x k
  have hΓu : ∀ k : Fin n,
      eGrad ΓuFun x k =
        (φ x)^2 * (2 * (∑ i : Fin n, eGrad v x i * eHess v x i k) - 2 * v x * Γv x * eGrad v x k) := by
    intro k
    simpa [Γv, φ, ΓuFun] using eGrad_ΓuFun_explicit (v := v) hv2 x k
  simp_rw [hW, hΓu]
  set S : Fin n → ℝ := fun k => ∑ i : Fin n, eGrad v x i * eHess v x i k
  have hS : ∀ k : Fin n, (∑ i : Fin n, eGrad v x i * eHess v x i k) = S k := by
    intro k; rfl
  simp_rw [hS]
  have h_pull :
      (∑ k : Fin n,
          (Wfun x * (v x * eGrad v x k - S k / (1 + Γv x))) *
              ((φ x)^2 * (2 * S k - 2 * v x * Γv x * eGrad v x k)))
        =
      2 * (Wfun x * (φ x)^2) *
        ∑ k : Fin n,
          (v x * eGrad v x k - S k / (1 + Γv x)) * (S k - v x * Γv x * eGrad v x k) := by
    set A : Fin n → ℝ := fun k => v x * eGrad v x k - S k / (1 + Γv x)
    set B : Fin n → ℝ := fun k => S k - v x * Γv x * eGrad v x k
    have hterm :
        ∀ k : Fin n,
          (Wfun x * A k) * ((φ x)^2 * (2 * S k - 2 * v x * Γv x * eGrad v x k))
            =
          (2 * (Wfun x * (φ x)^2)) * (A k * B k) := by
      intro k
      simp only [A, B]
      ring
    calc
      (∑ k : Fin n, (Wfun x * A k) * ((φ x)^2 * (2 * S k - 2 * v x * Γv x * eGrad v x k)))
          = ∑ k : Fin n, (2 * (Wfun x * (φ x)^2)) * (A k * B k) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              simp only [hterm k]
      _ = (2 * (Wfun x * (φ x)^2)) * ∑ k : Fin n, A k * B k := by
            rw [← Finset.mul_sum]
      _ = 2 * (Wfun x * (φ x)^2) *
            ∑ k : Fin n, (v x * eGrad v x k - S k / (1 + Γv x)) * (S k - v x * Γv x * eGrad v x k) := by
            simp only [A, B, mul_assoc]
  rw [h_pull]
  have hφ_pos : 0 < φ x := by
    simpa [φ] using stdNormalPDF_pos (v x)
  have hφ_ne : φ x ≠ 0 := hφ_pos.ne'
  have hdenom_ne : denom x ≠ 0 := denom_ne_zero (v := v) x
  have hWφ : Wfun x * (φ x)^2 = (φ x) / denom x := by
    have h' :
        (1 / (φ x * denom x)) * (φ x)^2 = (φ x) / denom x := by
      field_simp [hφ_ne, hdenom_ne]
    simpa [Wfun, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using h'
  have hdenom_sq : (denom x)^2 = 1 + Γv x := by
    have hΓv_nn : 0 ≤ Γv x := by simp only [Γv]; exact carreduChampSelfEuc_nonneg v x
    simpa [denom, pow_two] using (Real.sq_sqrt (show 0 ≤ 1 + Γv x by linarith))
  -- Expand the inner sum into its three pieces.
  have h_inner :
      ∑ k : Fin n, (v x * eGrad v x k - S k / (1 + Γv x)) * (S k - v x * Γv x * eGrad v x k)
        =
      v x * (∑ k : Fin n, eGrad v x k * S k)
        - (v x)^2 * (Γv x)^2
        - (1 / (1 + Γv x)) * ∑ k : Fin n, (S k)^2
        + (v x * Γv x / (1 + Γv x)) * (∑ k : Fin n, eGrad v x k * S k) := by
    classical
    set d : ℝ := 1 + Γv x
    have hd : d = 1 + Γv x := rfl
    have h_expand :
        ∀ k : Fin n,
          (v x * eGrad v x k - S k / d) * (S k - v x * Γv x * eGrad v x k)
            =
          v x * eGrad v x k * S k
            - v x * eGrad v x k * (v x * Γv x * eGrad v x k)
            - (S k / d) * S k
            + (S k / d) * (v x * Γv x * eGrad v x k) := by
      intro k
      ring
    have h_sum :
        ∑ k : Fin n, (v x * eGrad v x k - S k / d) * (S k - v x * Γv x * eGrad v x k)
          =
        (∑ k : Fin n, v x * eGrad v x k * S k)
          - (∑ k : Fin n, v x * eGrad v x k * (v x * Γv x * eGrad v x k))
          - (∑ k : Fin n, (S k / d) * S k)
          + (∑ k : Fin n, (S k / d) * (v x * Γv x * eGrad v x k)) := by
      calc
        ∑ k : Fin n, (v x * eGrad v x k - S k / d) * (S k - v x * Γv x * eGrad v x k)
            = ∑ k : Fin n,
                (v x * eGrad v x k * S k
                  - v x * eGrad v x k * (v x * Γv x * eGrad v x k)
                  - (S k / d) * S k
                  + (S k / d) * (v x * Γv x * eGrad v x k)) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                simp only [h_expand k]
        _ = (∑ k : Fin n, v x * eGrad v x k * S k)
              - (∑ k : Fin n, v x * eGrad v x k * (v x * Γv x * eGrad v x k))
              - (∑ k : Fin n, (S k / d) * S k)
              + (∑ k : Fin n, (S k / d) * (v x * Γv x * eGrad v x k)) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_sub_distrib]
    have hT1 :
        (∑ k : Fin n, v x * eGrad v x k * S k) = v x * (∑ k : Fin n, eGrad v x k * S k) := by
      simp only [Finset.mul_sum, mul_assoc]
    have hΓv_def : (∑ k : Fin n, (eGrad v x k)^2) = Γv x := by
      simp only [Γv, carreduChampSelfEuc, carreduChampEuc, pow_two]
    have hT2 :
        (∑ k : Fin n, v x * eGrad v x k * (v x * Γv x * eGrad v x k))
          = (v x)^2 * (Γv x)^2 := by
      calc
        (∑ k : Fin n, v x * eGrad v x k * (v x * Γv x * eGrad v x k))
            = ∑ k : Fin n, (v x)^2 * Γv x * (eGrad v x k)^2 := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                ring
        _ = (v x)^2 * Γv x * ∑ k : Fin n, (eGrad v x k)^2 := by
              rw [← Finset.mul_sum]
        _ = (v x)^2 * Γv x * Γv x := by simp only [hΓv_def]
        _ = (v x)^2 * (Γv x)^2 := by ring
    have hT3 :
        (∑ k : Fin n, (S k / d) * S k) = (1 / d) * ∑ k : Fin n, (S k)^2 := by
      calc
        (∑ k : Fin n, (S k / d) * S k) = ∑ k : Fin n, (1 / d) * (S k)^2 := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp [div_eq_mul_inv, pow_two, mul_left_comm, mul_comm]
        _ = (1 / d) * ∑ k : Fin n, (S k)^2 := by
          rw [← Finset.mul_sum]
    have hT4 :
        (∑ k : Fin n, (S k / d) * (v x * Γv x * eGrad v x k))
          = (v x * Γv x / d) * (∑ k : Fin n, eGrad v x k * S k) := by
      calc
        (∑ k : Fin n, (S k / d) * (v x * Γv x * eGrad v x k))
            =
          ∑ k : Fin n, (v x * Γv x / d) * (eGrad v x k * S k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        _ = (v x * Γv x / d) * (∑ k : Fin n, eGrad v x k * S k) := by
            rw [← Finset.mul_sum]
    rw [h_sum, hT1, hT2, hT3, hT4]
  rw [h_inner]
  have h_cross : (∑ k : Fin n, eGrad v x k * S k)
      = (∑ i : Fin n, ∑ j : Fin n, eGrad v x i * eGrad v x j * eHess v x i j) := by
    simpa [S] using (cross_eq_sum_eGrad_mul_sum_eHess (v := v) x).symm
  have h_sq :
      (∑ k : Fin n, (S k)^2)
        =
      (1 / 4 : ℝ) * carreduChampSelfEuc (Γv) x := by
    simpa [S, Γv] using (sum_sq_sum_eGrad_mul_eHess_eq_quarter_gammaGamma (v := v) hv2 x)
  have hΓv_def : ∑ k : Fin n, (eGrad v x k)^2 = Γv x := by
    simp only [Γv, carreduChampSelfEuc, carreduChampEuc, pow_two]
  rw [h_cross, h_sq]
  rw [hWφ]
  have hdenom_sq' : (1 + Γv x) = (denom x) ^ 2 := by
    simpa using hdenom_sq.symm
  rw [hdenom_sq']
  field_simp [hφ_ne, hdenom_ne]
  rw [← hdenom_sq']
  ring_nf


end Gaussian

