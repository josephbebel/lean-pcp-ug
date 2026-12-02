import Gaussian.BakryLedoux.IBP
import Gaussian.BakryLedoux.WeightedQuantile

/-!
# Entropy dissipation along the Ornstein–Uhlenbeck generator

For a `C²` function `g ≥ c > 0` on Gaussian space whose value, gradient and Hessian grow at most
polynomially, integration by parts against the Ornstein–Uhlenbeck generator `L` gives
`∫ log g · L g dγ = -∫ |∇g|²/g dγ` (`integral_log_mul_ouGeneratorEuc_eq_neg_integral_div`).
The file also proves the gradient formula for `log g` and the polynomial growth of `log g` and of
its derivative needed for the integration by parts.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian
open scoped BigOperators

noncomputable section

lemma abs_log_le_abs_log_lower_add_self
    {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) :
    |Real.log u| ≤ |Real.log c| + u := by
  have hu : 0 < u := lt_of_lt_of_le hc hcu
  have hlog_lower : -|Real.log c| ≤ Real.log u := by
    have hlogc_le : Real.log c ≤ Real.log u := Real.log_le_log hc hcu
    have hneg : -|Real.log c| ≤ Real.log c := by
      simpa using (neg_abs_le (Real.log c))
    linarith
  have hlog_upper : Real.log u ≤ u := by
    have h' := Real.log_le_sub_one_of_pos hu
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · exact le_trans hlog_upper (by
      have := abs_nonneg (Real.log c)
      linarith)

lemma fderiv_log_comp
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (x : E) (hg : DifferentiableAt ℝ g x) (hx : 0 < g x) :
    fderiv ℝ (fun y => Real.log (g y)) x =
      (ContinuousLinearMap.toSpanSingleton ℝ ((g x)⁻¹)).comp (fderiv ℝ g x) := by
  have hx0 : g x ≠ 0 := hx.ne'
  have hcomp := (Real.hasDerivAt_log hx0).hasFDerivAt.comp x hg.hasFDerivAt
  change fderiv ℝ (Real.log ∘ g) x =
    (ContinuousLinearMap.toSpanSingleton ℝ ((g x)⁻¹)).comp (fderiv ℝ g x)
  exact hcomp.fderiv

lemma fderiv_log_norm_le_of_lower_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ) (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    {x : E} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => Real.log (g y)) x‖ ≤ c⁻¹ * ‖fderiv ℝ g x‖ := by
  have hxpos : 0 < g x := lt_of_lt_of_le hc (hlower x)
  have hfd := fderiv_log_comp g x hg hxpos
  rw [hfd]
  calc
    ‖(ContinuousLinearMap.toSpanSingleton ℝ ((g x)⁻¹)).comp (fderiv ℝ g x)‖
        ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ ((g x)⁻¹)‖ * ‖fderiv ℝ g x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = |(g x)⁻¹| * ‖fderiv ℝ g x‖ := by
          rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    _ ≤ c⁻¹ * ‖fderiv ℝ g x‖ := by
          have hx_le : (g x)⁻¹ ≤ c⁻¹ := by
            simpa [one_div] using (one_div_le_one_div_of_le hc (hlower x))
          have hx_nonneg : 0 ≤ (g x)⁻¹ := by positivity
          rw [abs_of_nonneg hx_nonneg]
          gcongr

lemma eGrad_log {n : ℕ} (g : GaussianSpaceEuc n → ℝ)
    (hg : ContDiff ℝ 2 g) (hpos : ∀ x, 0 < g x)
    (x : GaussianSpaceEuc n) (i : Fin n) :
    eGrad (fun y => Real.log (g y)) x i = eGrad g x i / g x := by
  let g' : (Fin n → ℝ) → ℝ := fun y => g (WithLp.toLp 2 y)
  have hg' : ContDiff ℝ 2 g' := hg.comp PiLp.contDiff_toLp
  have hdiff' : DifferentiableAt ℝ g' x.ofLp :=
    (hg'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
  have hfd := fderiv_log_comp g' x.ofLp hdiff' (hpos x)
  rw [show eGrad (fun y => Real.log (g y)) x i =
      fderiv ℝ (fun y => Real.log (g' y)) x.ofLp (Pi.single i (1 : ℝ)) by
        simp [eGrad, g']
        rw [gradient'_eq_fderiv_single _ ((hg'.log fun y => (hpos (WithLp.toLp 2 y)).ne'))
          x.ofLp i]]
  rw [hfd]
  simp [ContinuousLinearMap.comp_apply, eGrad, g']
  rw [gradient'_eq_fderiv_single _ hg' x.ofLp i]
  ring

lemma carreduChampEuc_log_right {n : ℕ} (g : GaussianSpaceEuc n → ℝ)
    (hg : ContDiff ℝ 2 g) (hpos : ∀ x, 0 < g x)
    (x : GaussianSpaceEuc n) :
    carreduChampEuc (fun y => Real.log (g y)) g x = carreduChampSelfEuc g x / g x := by
  have hx0 : g x ≠ 0 := (hpos x).ne'
  have hterm : ∀ i : Fin n,
      eGrad (fun y => Real.log (g y)) x i * eGrad g x i =
        (eGrad g x i)^2 / g x := by
    intro i
    rw [eGrad_log g hg hpos x i]
    field_simp [hx0]
  calc
    carreduChampEuc (fun y => Real.log (g y)) g x
        = ∑ i : Fin n, (eGrad g x i)^2 / g x := by
            rw [carreduChampEuc]
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i
    _ = (∑ i : Fin n, (eGrad g x i)^2) / g x := by
          rw [Finset.sum_div]
    _ = (∑ i : Fin n, eGrad g x i * eGrad g x i) / g x := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = carreduChampSelfEuc g x / g x := by
          rw [carreduChampSelfEuc, carreduChampEuc]

lemma log_growth_exists_of_lower_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ) (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hgrowth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖Real.log (g x)‖ ≤ C * (1 + ‖x‖ ^ m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hgrowth
  refine ⟨|Real.log c| + C, m, by positivity, hm, ?_⟩
  intro x
  have hlog : |Real.log (g x)| ≤ |Real.log c| + g x :=
    abs_log_le_abs_log_lower_add_self hc (hlower x)
  have hg_nonneg : 0 ≤ g x := le_trans hc.le (hlower x)
  have hg_le : g x ≤ C * (1 + ‖x‖ ^ m) := by
    have := hbound x
    simpa [Real.norm_eq_abs, abs_of_nonneg hg_nonneg] using this
  have hpow : 0 ≤ ‖x‖ ^ m := by positivity
  calc
    ‖Real.log (g x)‖ = |Real.log (g x)| := Real.norm_eq_abs _
    _ ≤ |Real.log c| + g x := hlog
    _ ≤ |Real.log c| + C * (1 + ‖x‖ ^ m) := by linarith
    _ ≤ |Real.log c| * (1 + ‖x‖ ^ m) + C * (1 + ‖x‖ ^ m) := by
          gcongr
          calc
            |Real.log c| = |Real.log c| * 1 := by ring
            _ ≤ |Real.log c| * (1 + ‖x‖ ^ m) := by
                have hfac : 1 ≤ 1 + ‖x‖ ^ m := by linarith
                gcongr
    _ = (|Real.log c| + C) * (1 + ‖x‖ ^ m) := by ring

lemma log_fderiv_growth_exists_of_lower_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (c : ℝ) (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hg : ContDiff ℝ 2 g)
    (hgrad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ (fun y => Real.log (g y)) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  obtain ⟨C, m, hC, hm, hbound⟩ := hgrad
  refine ⟨c⁻¹ * C, m, by positivity, hm, ?_⟩
  intro x
  have hdiff : DifferentiableAt ℝ g x :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
  have hnorm := fderiv_log_norm_le_of_lower_bound g c hc hlower hdiff
  calc
    ‖fderiv ℝ (fun y => Real.log (g y)) x‖ ≤ c⁻¹ * ‖fderiv ℝ g x‖ := hnorm
    _ ≤ c⁻¹ * (C * (1 + ‖x‖ ^ m)) := by
          gcongr
          exact hbound x
    _ = (c⁻¹ * C) * (1 + ‖x‖ ^ m) := by ring

/-- Entropy dissipation identity: for `g ∈ C²` with `g ≥ c > 0` and with `g`, `Dg`, `D²g` of
polynomial growth, `∫ log g · L g dγ = -∫ Γ(g)/g dγ`, where `L` is the Ornstein–Uhlenbeck
generator and `Γ(g) = |∇g|²`. -/
lemma integral_log_mul_ouGeneratorEuc_eq_neg_integral_div
    {n : ℕ} (g : GaussianSpaceEuc n → ℝ) (c : ℝ)
    (hg : ContDiff ℝ 2 g)
    (hc : 0 < c)
    (hlower : ∀ x, c ≤ g x)
    (hgrowth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ m))
    (hgrad : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖ ^ m))
    (hhess : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∫ x, Real.log (g x) * ouGeneratorEuc g x ∂gaussianMeasureEuc n =
      -∫ x, carreduChampSelfEuc g x / g x ∂gaussianMeasureEuc n := by
  have hpos : ∀ x, 0 < g x := fun x => lt_of_lt_of_le hc (hlower x)
  have hlog_diff : ContDiff ℝ 1 (fun x => Real.log (g x)) := by
    exact (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).log (fun x => (hpos x).ne')
  have hlog_growth := log_growth_exists_of_lower_bound g c hc hlower hgrowth
  have hlog_grad_growth := log_fderiv_growth_exists_of_lower_bound g c hc hlower hg hgrad
  have hibp := integral_mul_ouGeneratorEuc (fun x => Real.log (g x)) g
      hlog_diff hg hlog_growth hgrowth hlog_grad_growth hgrad hhess
  have hpoint : (fun x => carreduChampEuc (fun y => Real.log (g y)) g x) =
      fun x => carreduChampSelfEuc g x / g x := by
    funext x
    exact carreduChampEuc_log_right g hg hpos x
  simpa [hpoint] using hibp

end
