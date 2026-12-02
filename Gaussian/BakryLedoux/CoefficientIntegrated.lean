import Gaussian.BakryLedoux.CoefficientPointwise

/-!
# Integrated Bochner identity for the Ornstein–Uhlenbeck generator

Under polynomial growth of the first four derivatives, `∫ Γ(f, Lf) dγ = -∫ Γ₂(f) dγ`
(`integral_carreduChampEuc_ouGenerator`), and hence, by the curvature bound `Γ₂ ≥ Γ`,
`∫ Γ(f, Lf) dγ ≤ -∫ Γ(f) dγ` (`integral_carreduChampEuc_ouGenerator_le`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- `∫ Γ(f, Lf) dγ = -∫ Γ₂(f) dγ` for a `C⁴` function `f` whose derivatives of order `k ≤ 4`
satisfy `‖D^k f(x)‖ ≤ C (1 + ‖x‖^m)`. Here `L` is the Ornstein–Uhlenbeck generator, `γ` the
standard Gaussian measure, `Γ` the carré du champ and `Γ₂` the iterated carré du champ. -/
lemma integral_carreduChampEuc_ouGenerator {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f)
    (hf_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, carreduChampEuc f (ouGeneratorEuc f) x ∂gaussianMeasureEuc n =
      -∫ x, carreduChamp2Euc f x ∂gaussianMeasureEuc n := by
  -- Integrate `Γ(f, Lf) = ½ L(Γ f) - Γ₂ f` and use `∫ L g dγ = 0`:
  have h_pointwise : ∀ x, carreduChampEuc f (ouGeneratorEuc f) x =
      (1/2) * ouGeneratorEuc (carreduChampSelfEuc f) x - carreduChamp2Euc f x := by
    intro x
    exact carreduChampEuc_ouGenerator_eq f x
  simp only [h_pointwise]
  -- ∫ (½L(Γ) - Γ₂) = ½∫L(Γ) - ∫Γ₂ = ½·0 - ∫Γ₂ = -∫Γ₂
  have h_int_LΓ_zero : ∫ x, ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n = 0 :=
    integral_ouGeneratorEuc_carreduChampSelfEuc_eq_zero f hf hf_deriv_growth
  rw [MeasureTheory.integral_sub]
  · -- `∫ ½ L(Γ f) dγ = 0`
    have hI :
        (∫ x : GaussianSpaceEuc n, (1 / 2 : ℝ) * ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n) = 0 := by
      calc
        (∫ x : GaussianSpaceEuc n, (1 / 2 : ℝ) * ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n) =
            (1 / 2 : ℝ) * ∫ x : GaussianSpaceEuc n, ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n := by
              simpa using
                (MeasureTheory.integral_const_mul (μ := gaussianMeasureEuc n) (r := (1 / 2 : ℝ))
                  (f := fun x : GaussianSpaceEuc n => ouGeneratorEuc (carreduChampSelfEuc f) x))
        _ = 0 := by simp [h_int_LΓ_zero]
    have hI' :
        (∫ x : GaussianSpaceEuc n, (2⁻¹ : ℝ) * ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n) = 0 := by
      simpa [one_div] using hI
    simp [hI']
  · -- Integrability of `½ L(Γ f)`
    apply MeasureTheory.Integrable.const_mul
    -- First-through-third derivative growth bounds give a polynomial majorant
    -- for L(Γ(f)); transfer to coordinates and apply Gaussian polynomial integrability.
    have hΓ_diff : ContDiff ℝ 2 (carreduChampSelfEuc f) :=
      contDiff_carreduChampSelfEuc f 2 (hf.of_le (by norm_num))
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have h1 := hf_deriv_growth 1 (by norm_num)
    have hΓ_growth := carreduChampSelfEuc_growth f hf1 h1
    obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hf_deriv_growth 1 (by norm_num)
    obtain ⟨C2, m2, hC2, hm2, h2_bound⟩ := hf_deriv_growth 2 (by norm_num)
    obtain ⟨C3, m3, hC3, hm3, h3_bound⟩ := hf_deriv_growth 3 (by norm_num)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have h_meas_eq : gaussianMeasureEuc n = Measure.map (⇑e) γn := rfl
    rw [h_meas_eq]
    rw [MeasureTheory.integrable_map_equiv e]
    obtain ⟨K, M, hM_nn, h_poly_bound⟩ := ouGenerator_carreduChampSelf_poly_bound f hf C1 C2 C3 m1 m2 m3
        hC1 hC2 hC3 hm1 hm2 hm3 h1_bound h2_bound h3_bound
    have h_poly_int : Integrable (fun z => K * (1 + ‖z‖^M)) γn :=
      polynomial_times_gaussian_integrable K M hM_nn
    have h_meas : AEStronglyMeasurable (ouGeneratorEuc (carreduChampSelfEuc f) ∘ e) γn := by
      -- `L g = Δg - x · ∇g` is continuous for `C²` g
      have hΓ_C2 : ContDiff ℝ 2 (carreduChampSelfEuc f) :=
        contDiff_carreduChampSelfEuc f 2 (hf.of_le (by norm_num))
      have h_cont : Continuous ((ouGeneratorEuc (carreduChampSelfEuc f)) ∘ e) := by
        let g : (Fin n → ℝ) → ℝ := fun y => (carreduChampSelfEuc f) (WithLp.toLp 2 y)
        have hg_diff : ContDiff ℝ 2 g := hΓ_C2.comp (PiLp.contDiff_toLp (E := fun _ : Fin n => ℝ))
        have h_ouGen_cont : Continuous (ouGenerator g) := by
          unfold ouGenerator
          apply continuous_finsetSum
          intro i _
          apply Continuous.sub
          · -- `D²g` evaluated at `(eᵢ, eᵢ)` is continuous
            have h1 : Continuous (iteratedFDeriv ℝ 2 g) :=
              hg_diff.continuous_iteratedFDeriv (m := 2) le_rfl
            let v : Fin 2 → (Fin n → ℝ) := ![Pi.single i 1, Pi.single i 1]
            exact (continuous_eval_const v).comp h1
          · -- the drift term `xᵢ ∂ᵢg` is continuous
            apply Continuous.mul
            · exact continuous_apply i
            · -- `∂ᵢg` is continuous for `C²` g
              exact continuous_gradient' g hg_diff i
        have h_eq : (ouGeneratorEuc (carreduChampSelfEuc f)) ∘ e = ouGenerator g := by
          ext z
          simp only [Function.comp_apply, ouGeneratorEuc]
          rfl
        rw [h_eq]
        exact h_ouGen_cont
      exact h_cont.aestronglyMeasurable
    exact Integrable.mono' h_poly_int h_meas (ae_of_all _ h_poly_bound)
  · -- Integrability of `Γ₂ f`
    have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
    have h_grad_growth := hf_deriv_growth 1 (by norm_num)
    have h_hess_growth := hf_deriv_growth 2 (by norm_num)
    exact carreduChamp2Euc_integrable f hf3 h_grad_growth h_hess_growth

/-- Under the hypotheses of `integral_carreduChampEuc_ouGenerator`,
`∫ Γ(f, Lf) dγ ≤ -∫ Γ(f) dγ`.

Combines `∫ Γ(f, Lf) dγ = -∫ Γ₂(f) dγ` with the pointwise curvature bound `Γ₂(f) ≥ Γ(f)`
(`carreduChamp2Euc_ge_carreduChampSelfEuc`). -/
lemma integral_carreduChampEuc_ouGenerator_le {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f)
    (hf_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, carreduChampEuc f (ouGeneratorEuc f) x ∂gaussianMeasureEuc n ≤
      -∫ x, carreduChampSelfEuc f x ∂gaussianMeasureEuc n := by
  -- `∫ Γ(f, Lf) dγ = -∫ Γ₂ f dγ ≤ -∫ Γ f dγ`
  rw [integral_carreduChampEuc_ouGenerator f hf hf_deriv_growth]
  apply neg_le_neg
  -- integrate the pointwise bound `Γ₂ f ≥ Γ f`
  apply MeasureTheory.integral_mono
  · -- integrability of `Γ f`
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    have h_grad_growth := hf_deriv_growth 1 (by norm_num)
    exact carreduChampSelfEuc_integrable f hf2 h_grad_growth
  · -- integrability of `Γ₂ f`
    have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
    have h_grad_growth := hf_deriv_growth 1 (by norm_num)
    have h_hess_growth := hf_deriv_growth 2 (by norm_num)
    exact carreduChamp2Euc_integrable f hf3 h_grad_growth h_hess_growth
  · -- pointwise bound `Γ₂ f ≥ Γ f`, the curvature condition `CD(1, ∞)`
    intro x
    have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
    exact carreduChamp2Euc_ge_carreduChampSelfEuc f hf3 x


end Gaussian
