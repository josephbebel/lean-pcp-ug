import Mathlib.Algebra.Lie.OfAssociative
import Gaussian.Bivariate.ConditionalStdDev
import Gaussian.Bivariate.GCI.Basic
import Gaussian.Bivariate.Plackett.CDFIntegral
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Borell.J.Symmetric
import Gaussian.CDF.Derivatives
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partial derivatives of Borell's `J`

For `|ρ| < 1` and `x, y ∈ (0, 1)`,
`∂J/∂x = Φ((Φ⁻¹(y) - ρ Φ⁻¹(x))/√(1 - ρ²))` and symmetrically in `y`
(`borellJ_hasDerivAt_x`, `borellJ_hasDerivAt_y`), and these partial derivatives are continuous
on the open unit square. This is the computation behind Lemma 2.1 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- For `|ρ| < 1` and `x, y ∈ (0,1)`,
`∂J/∂x (x, y; ρ) = Φ((Φ⁻¹(y) - ρ Φ⁻¹(x))/√(1 - ρ²))`, the conditional probability
`Pr[Y ≤ Φ⁻¹(y) | X = Φ⁻¹(x)]` for `ρ`-correlated standard Gaussians `X, Y`.

Write `J(u, y; ρ) = G(Φ⁻¹(u))` with `G(a) = ∫_{-∞}^a F(s) ds` and
`F(s) = ∫_{-∞}^{Φ⁻¹(y)} φ_ρ(s, t) dt = φ(s) Φ((Φ⁻¹(y) - ρ s)/√(1 - ρ²))`. The fundamental
theorem of calculus gives `G' = F`, and `(Φ⁻¹)'(u) = 1/φ(Φ⁻¹(u))`, so the factor `φ(Φ⁻¹(x))`
cancels. -/
lemma borellJ_hasDerivAt_x (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    HasDerivAt (fun u => borellJ u y ρ)
      (stdNormalCDF ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
                     Real.sqrt (1 - ρ^2))) x := by
  set a := stdNormalQuantile x with ha_def
  set b := stdNormalQuantile y with hb_def
  set σ := Real.sqrt (1 - ρ^2) with hσ_def

  have hσsq_pos : 0 < 1 - ρ^2 := by nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  have hσ_pos : 0 < σ := Real.sqrt_pos_of_pos hσsq_pos

  -- Step 1: For u ∈ (0,1), borellJ u y ρ = bivariate CDF at (Φ⁻¹(u), b)
  have h_borellJ_eq : ∀ u, 0 < u → u < 1 →
      borellJ u y ρ = (bivariateGaussian ρ).real
        (Set.Iic (stdNormalQuantile u) ×ˢ Set.Iic b) := by
    intro u hu0 hu1
    unfold borellJ
    simp only [not_le.mpr hu0, not_le.mpr hy.1, or_self, false_and,
               not_le.mpr hu1, not_le.mpr hy.2, ↓reduceIte, hb_def]

  -- Step 2: J(u, y; ρ) = G(Φ⁻¹(u)) for u ∈ (0,1), where
  -- G(a') = (bivariateGaussian ρ).real (Set.Iic a' ×ˢ Set.Iic b)
  let G : ℝ → ℝ := fun a' => (bivariateGaussian ρ).real (Set.Iic a' ×ˢ Set.Iic b)

  -- The inner integral F(a') = ∫ t in Iic b, bivariateGaussianPDF ρ a' t
  let F : ℝ → ℝ := fun a' => ∫ t in Set.Iic b, bivariateGaussianPDF ρ a' t

  -- Step 3: F(a') = stdNormalPDF(a') * conditionalCDF_bivariate ρ b a'
  have h_F_eq : ∀ a', F a' = stdNormalPDF a' * conditionalCDF_bivariate ρ b a' := by
    intro a'
    simp only [F]
    exact setIntegral_Iic_bivariateGaussianPDF_eq hρ a' b

  -- Step 4: G(a') = ∫ s in Iic a', F(s) by Fubini (from bivariateGaussian_cdf_eq_integral)
  have h_G_eq : ∀ a', G a' = ∫ s in Set.Iic a', F s := by
    intro a'
    simp only [G, F]
    rw [bivariateGaussian_cdf_eq_integral ρ a' b hρ]

  -- Step 5: F is continuous (needed for FTC)
  have h_F_cont : Continuous F := by
    simp only [F]
    exact innerIntegral_continuous_x ρ b hρ

  -- Step 6: F is integrable on ℝ (needed for FTC)
  have h_F_integrable : MeasureTheory.Integrable F := by
    have h_bound : ∀ s, |F s| ≤ stdNormalPDF s := by
      intro s
      rw [h_F_eq s]
      have h_cond_bounds := conditionalCDF_bounded ρ b s
      rw [abs_mul, abs_of_nonneg (stdNormalPDF_nonneg s)]
      calc stdNormalPDF s * |conditionalCDF_bivariate ρ b s|
          = stdNormalPDF s * conditionalCDF_bivariate ρ b s := by
            rw [abs_of_nonneg h_cond_bounds.1]
        _ ≤ stdNormalPDF s * 1 := by
            apply mul_le_mul_of_nonneg_left h_cond_bounds.2 (stdNormalPDF_nonneg s)
        _ = stdNormalPDF s := mul_one _
    have h_pdf_int : MeasureTheory.Integrable stdNormalPDF := by
      have h_half_pos : (0 : ℝ) < 1/2 := by norm_num
      have h_gauss_int : MeasureTheory.Integrable (fun x => Real.exp (-(1/2) * x^2)) :=
        integrable_exp_neg_mul_sq h_half_pos
      have h_eq : stdNormalPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2) * x^2) := by
        ext x; unfold stdNormalPDF; congr 1; ring_nf
      rw [h_eq]
      exact h_gauss_int.const_mul _
    exact h_pdf_int.mono' h_F_cont.aestronglyMeasurable (ae_of_all _ h_bound)

  -- Step 7: G has derivative F(a) at a (FTC for upper limit of integral)
  -- G(a) = ∫_{a-1}^a F(s) ds + ∫_{-∞}^{a-1} F(s) ds, and the first term has derivative F(a)
  have h_G_hasDerivAt : HasDerivAt G (F a) a := by
    have h_cont_at : ContinuousAt F a := h_F_cont.continuousAt
    have hIic_sdiff_Iic :
        ∀ {u v : ℝ}, u ≤ v → Set.Iic v \ Set.Iic u = Set.Ioc u v := by
      intro u v huv
      ext z
      constructor
      · intro hz
        exact ⟨lt_of_not_ge hz.2, hz.1⟩
      · intro hz
        exact ⟨hz.2, fun hzu => not_le_of_gt hz.1 hzu⟩
    have h_interval_deriv : HasDerivAt (fun x => ∫ s in a - 1..x, F s) (F a) a :=
      intervalIntegral.integral_hasDerivAt_right (h_F_integrable.intervalIntegrable)
        h_F_cont.aestronglyMeasurable.stronglyMeasurableAtFilter h_cont_at
    let c_const := ∫ s in Set.Iic (a - 1), F s
    have h_G_eq_shift : ∀ x, G x = (∫ s in a - 1..x, F s) + c_const := by
      intro x
      rw [h_G_eq x]
      by_cases hx : a - 1 ≤ x
      · rw [intervalIntegral.integral_of_le hx]
        have h_diff := MeasureTheory.setIntegral_sdiff (t := Set.Iic (a - 1))
          measurableSet_Iic (h_F_integrable.integrableOn) (Set.Iic_subset_Iic.mpr hx)
        rw [hIic_sdiff_Iic hx] at h_diff
        have h_diff' :
            (∫ s in Set.Ioc (a - 1) x, F s) + (∫ s in Set.Iic (a - 1), F s)
              = ∫ s in Set.Iic x, F s := by
          exact eq_sub_iff_add_eq.mp h_diff
        calc
          ∫ s in Set.Iic x, F s
              = (∫ s in Set.Ioc (a - 1) x, F s) + (∫ s in Set.Iic (a - 1), F s) := by
                  simpa [add_comm] using h_diff'.symm
          _ = (∫ s in Set.Ioc (a - 1) x, F s) + c_const := by simp [c_const]
      · push Not at hx
        rw [intervalIntegral.integral_of_ge (le_of_lt hx)]
        have h_diff := MeasureTheory.setIntegral_sdiff (t := Set.Iic x)
          measurableSet_Iic (h_F_integrable.integrableOn) (Set.Iic_subset_Iic.mpr (le_of_lt hx))
        rw [hIic_sdiff_Iic (le_of_lt hx)] at h_diff
        have h_diff' :
            ∫ s in Set.Iic x, F s = (∫ s in Set.Iic (a - 1), F s) - (∫ s in Set.Ioc x (a - 1), F s) := by
          refine eq_sub_iff_add_eq.mpr ?_
          have h := eq_sub_iff_add_eq.mp h_diff
          simpa only [add_comm] using h
        calc
          ∫ s in Set.Iic x, F s = (∫ s in Set.Iic (a - 1), F s) - (∫ s in Set.Ioc x (a - 1), F s) := h_diff'
          _ = -(∫ s in Set.Ioc x (a - 1), F s) + c_const := by
            simp only [sub_eq_add_neg, add_comm, c_const]
    have h_eq_fun : G = fun x => (∫ s in a - 1..x, F s) + c_const := by
      ext x; exact h_G_eq_shift x
    rw [h_eq_fun]
    exact h_interval_deriv.add_const c_const

  -- Step 8: stdNormalQuantile has derivative at x
  have h_quant_hasDerivAt : HasDerivAt stdNormalQuantile (gaussianPDF01 a)⁻¹ x := by
    have := stdNormalQuantile_hasDerivAt hx.1 hx.2
    simp only [ha_def] at this ⊢
    exact this

  -- Step 9: Rewrite the PDF inverse in terms of stdNormalPDF
  have h_pdf_inv_eq : (gaussianPDF01 a)⁻¹ = (stdNormalPDF a)⁻¹ := by
    apply congrArg (fun x : ℝ => x⁻¹)
    unfold gaussianPDF01 ProbabilityTheory.gaussianPDFReal stdNormalPDF
    simp only [sub_zero, NNReal.coe_one, mul_one]

  -- Step 10: Apply chain rule
  have h_eq_comp : ∀ᶠ u in nhds x, borellJ u y ρ = G (stdNormalQuantile u) := by
    have h_open := Ioo_mem_nhds hx.1 hx.2
    filter_upwards [h_open] with u hu
    rw [h_borellJ_eq u hu.1 hu.2]

  rw [h_pdf_inv_eq] at h_quant_hasDerivAt
  have h_chain : HasDerivAt (fun u => borellJ u y ρ) (F a * (stdNormalPDF a)⁻¹) x := by
    have h_comp := h_G_hasDerivAt.comp x h_quant_hasDerivAt
    exact h_comp.congr_of_eventuallyEq h_eq_comp

  -- Step 11: Simplify F(a) * (stdNormalPDF a)⁻¹ = conditionalCDF_bivariate ρ b a
  have h_simplify : F a * (stdNormalPDF a)⁻¹ = conditionalCDF_bivariate ρ b a := by
    rw [h_F_eq a]
    have h_pdf_pos : 0 < stdNormalPDF a := stdNormalPDF_pos a
    field_simp


  -- Step 12: Rewrite conditionalCDF in terms of stdNormalCDF
  have h_cond_eq : conditionalCDF_bivariate ρ b a =
      stdNormalCDF ((b - ρ * a) / Real.sqrt (1 - ρ^2)) := by
    unfold conditionalCDF_bivariate
    rfl

  convert h_chain using 1
  rw [h_simplify, h_cond_eq]

/-- For `|ρ| < 1` and `x, y ∈ (0,1)`,
`∂J/∂y (x, y; ρ) = Φ((Φ⁻¹(x) - ρ Φ⁻¹(y))/√(1 - ρ²))`, by symmetry of `J` from
`borellJ_hasDerivAt_x`. -/
lemma borellJ_hasDerivAt_y (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    HasDerivAt (fun v => borellJ x v ρ)
      (stdNormalCDF ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
                     Real.sqrt (1 - ρ^2))) y := by
  -- J(x, v; ρ) = J(v, x; ρ), so this is `borellJ_hasDerivAt_x` with x and y exchanged
  have hρ_sq : ρ^2 ≤ 1 := by nlinarith [sq_abs ρ, (abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  have h_symm : ∀ v, borellJ x v ρ = borellJ v x ρ := fun v => borellJ_symmetric x v ρ hρ_sq
  have h_fun_eq : (fun v => borellJ x v ρ) = (fun v => borellJ v x ρ) := funext h_symm
  rw [h_fun_eq]
  exact borellJ_hasDerivAt_x y x ρ hρ hy hx

lemma borellJ_partial_x (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    deriv (fun u => borellJ u y ρ) x =
      stdNormalCDF ((stdNormalQuantile y - ρ * stdNormalQuantile x) /
                    Real.sqrt (1 - ρ^2)) :=
  (borellJ_hasDerivAt_x x y ρ hρ hx hy).deriv

lemma borellJ_partial_y (x y ρ : ℝ) (hρ : |ρ| < 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    deriv (fun u => borellJ x u ρ) y =
      stdNormalCDF ((stdNormalQuantile x - ρ * stdNormalQuantile y) /
                    Real.sqrt (1 - ρ^2)) :=
  (borellJ_hasDerivAt_y x y ρ hρ hx hy).deriv

/-- For `|ρ| < 1`, the partial derivative `∂J/∂x` is continuous on the open square
`(0,1) × (0,1)`.

There it equals `Φ((Φ⁻¹(y) - ρ Φ⁻¹(x))/√(1 - ρ²))`, a composition of continuous functions. -/
lemma continuousOn_borellJ_deriv_x (ρ : ℝ) (hρ : |ρ| < 1) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => borellJ u p.2 ρ) p.1)
       (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  apply continuousOn_of_forall_continuousAt
  intro ⟨x, y⟩ ⟨hx, hy⟩
  -- Continuity of Φ((Φ⁻¹(y) - ρ Φ⁻¹(x))/√(1 - ρ²)) at (x, y)
  have hqx : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.1) (x, y) := by
    change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.1) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x, y))
      (hg := stdNormalQuantile_continuousAt hx.1 hx.2) (hf := continuousAt_fst)
  have hqy : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.2) (x, y) := by
    change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.2) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (x, y))
      (hg := stdNormalQuantile_continuousAt hy.1 hy.2) (hf := continuousAt_snd)
  have hnum : ContinuousAt
      (fun p : ℝ × ℝ => stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) (x, y) :=
    hqy.sub (hqx.const_mul ρ)
  have hdiv : ContinuousAt
      (fun p : ℝ × ℝ =>
        (stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
          Real.sqrt (1 - ρ^2)) (x, y) := hnum.div_const _
  have h_formula : ContinuousAt
      (fun p : ℝ × ℝ => stdNormalCDF ((stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
          Real.sqrt (1 - ρ^2))) (x, y) :=
    stdNormalCDF_continuous.continuousAt.comp hdiv
  have h_eq : ∀ p ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
      deriv (fun u => borellJ u p.2 ρ) p.1 =
        stdNormalCDF ((stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
          Real.sqrt (1 - ρ^2)) := by
    intro ⟨u, v⟩ ⟨hu, hv⟩
    exact borellJ_partial_x u v ρ hρ hu hv
  have hmem : (x, y) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := ⟨hx, hy⟩
  have h_nhds : Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ∈ nhds (x, y) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem
  have h_eq_nhds : ∀ᶠ p in nhds (x, y),
      stdNormalCDF ((stdNormalQuantile p.2 - ρ * stdNormalQuantile p.1) /
          Real.sqrt (1 - ρ^2)) =
      deriv (fun u => borellJ u p.2 ρ) p.1 := by
    filter_upwards [h_nhds] with p hp using (h_eq p hp).symm
  exact h_formula.congr h_eq_nhds

/-- For `|ρ| < 1`, the partial derivative `∂J/∂y` is continuous on the open square
`(0,1) × (0,1)`.

There it equals `Φ((Φ⁻¹(x) - ρ Φ⁻¹(y))/√(1 - ρ²))`, a composition of continuous functions. -/
lemma continuousOn_borellJ_deriv_y (ρ : ℝ) (hρ : |ρ| < 1) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun v => borellJ p.1 v ρ) p.2)
       (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
  apply continuousOn_of_forall_continuousAt
  intro ⟨x, y⟩ ⟨hx, hy⟩
  -- Continuity of Φ((Φ⁻¹(x) - ρ Φ⁻¹(y))/√(1 - ρ²)) at (x, y)
  have hqx : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.1) (x, y) := by
    change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.1) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x, y))
      (hg := stdNormalQuantile_continuousAt hx.1 hx.2) (hf := continuousAt_fst)
  have hqy : ContinuousAt (fun p : ℝ × ℝ => stdNormalQuantile p.2) (x, y) := by
    change ContinuousAt (stdNormalQuantile ∘ fun p : ℝ × ℝ => p.2) (x, y)
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (x, y))
      (hg := stdNormalQuantile_continuousAt hy.1 hy.2) (hf := continuousAt_snd)
  have hnum : ContinuousAt
      (fun p : ℝ × ℝ => stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) (x, y) :=
    hqx.sub (hqy.const_mul ρ)
  have hdiv : ContinuousAt
      (fun p : ℝ × ℝ =>
        (stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
          Real.sqrt (1 - ρ^2)) (x, y) := hnum.div_const _
  have h_formula : ContinuousAt
      (fun p : ℝ × ℝ => stdNormalCDF ((stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
          Real.sqrt (1 - ρ^2))) (x, y) :=
    stdNormalCDF_continuous.continuousAt.comp hdiv
  have h_eq : ∀ p ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
      deriv (fun v => borellJ p.1 v ρ) p.2 =
        stdNormalCDF ((stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
          Real.sqrt (1 - ρ^2)) := by
    intro ⟨u, v⟩ ⟨hu, hv⟩
    exact borellJ_partial_y u v ρ hρ hu hv
  have hmem : (x, y) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := ⟨hx, hy⟩
  have h_nhds : Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ∈ nhds (x, y) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem
  have h_eq_nhds : ∀ᶠ p in nhds (x, y),
      stdNormalCDF ((stdNormalQuantile p.1 - ρ * stdNormalQuantile p.2) /
          Real.sqrt (1 - ρ^2)) =
      deriv (fun v => borellJ p.1 v ρ) p.2 := by
    filter_upwards [h_nhds] with p hp using (h_eq p hp).symm
  exact h_formula.congr h_eq_nhds
end Gaussian
