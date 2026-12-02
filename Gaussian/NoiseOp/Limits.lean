import Gaussian.Borell.RtPath.BoundaryValues
import Gaussian.Borell.RtDeriv.Formula
import Gaussian.NoiseStability.Zero
import Gaussian.NoiseOp.Interval
import Gaussian.NoiseOp.StronglyMeasurable

/-!
# Limits of the noise operator and the functional Borell inequality

Continuity of `U_ρ f` at `ρ = 0`, the limits `P_t f → E f` and `R_t → J(E f, E g)` as
`t → ∞`, monotonicity of the Borell path `R_t` from the nonnegativity of its derivative, and the
resulting functional Borell inequality `gaussian_functional_borell` for smooth functions with
values uniformly inside `(0, 1)`. The file ends with the change of variables
`z₁ = (x + y)/2`, `z₂ = (x - y)/2`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Continuity and limits of the noise operator -/

/-- For bounded continuous `f`, the map `ρ ↦ U_ρ f(x)` is continuous at `ρ = 0`, where
`U_0 f(x) = E f`. -/
lemma gaussianNoiseOp_continuousAt_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf_meas : Measurable f)
    (hf_bounded : ∃ M : ℝ, ∀ y, |f y| ≤ M)
    (hf_cont : Continuous f) :
    ContinuousAt (fun ρ => gaussianNoiseOp n ρ f x) 0 := by
  classical
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure μn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  obtain ⟨M, hM⟩ := hf_bounded
  let F : ℝ → (Fin n → ℝ) → ℝ :=
    fun ρ z => f (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i)
  have h_meas : ∀ᶠ ρ in nhds (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F ρ) μn := by
    refine Filter.Eventually.of_forall ?_
    intro ρ
    have h_aff :
        Measurable (fun z : Fin n → ℝ => fun i =>
          ρ * x i + Real.sqrt (1 - ρ^2) * z i) := by
      refine Measurable.of_eval ?_
      intro i
      exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_pi_apply i))
    exact (hf_meas.comp h_aff).aestronglyMeasurable
  have h_bound : ∃ C, ∀ᶠ ρ in nhds (0 : ℝ), (∀ᵐ z ∂μn, ‖F ρ z‖ ≤ C) := by
    refine ⟨M, Filter.Eventually.of_forall ?_⟩
    intro ρ
    refine Filter.Eventually.of_forall ?_
    intro z
    simpa [Real.norm_eq_abs, F] using hM (fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i)
  have h_lim :
      ∀ᵐ z ∂μn,
        Filter.Tendsto
          (fun ρ => F ρ z) (nhds (0 : ℝ)) (nhds (f z)) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    have hρ : Filter.Tendsto (fun ρ => ρ) (nhds (0 : ℝ)) (nhds (0 : ℝ)) :=
      (continuous_id.tendsto 0)
    have hρ2 : Filter.Tendsto (fun ρ => ρ^2) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
      simpa [pow_two] using (hρ.mul hρ)
    have hσ : Filter.Tendsto (fun ρ => Real.sqrt (1 - ρ^2)) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
      have h1 : Filter.Tendsto (fun ρ => 1 - ρ^2) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
        simpa using (tendsto_const_nhds.sub hρ2)
      have h_sqrt :
          Filter.Tendsto (fun x : ℝ => Real.sqrt x) (nhds (1 : ℝ)) (nhds (Real.sqrt 1)) :=
        Real.continuous_sqrt.tendsto 1
      convert h_sqrt.comp h1 using 1
      · ext ρ
        rfl
      · norm_num
    have h_arg :
        Filter.Tendsto
          (fun ρ => fun i => ρ * x i + Real.sqrt (1 - ρ^2) * z i)
          (nhds (0 : ℝ)) (nhds z) := by
      refine tendsto_pi_nhds.2 ?_
      intro i
      have hρi :
          Filter.Tendsto (fun ρ => ρ * x i) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
        simpa using (hρ.mul tendsto_const_nhds)
      have hσi :
          Filter.Tendsto (fun ρ => Real.sqrt (1 - ρ^2) * z i) (nhds (0 : ℝ))
            (nhds (1 * z i)) := by
        simpa using (hσ.mul tendsto_const_nhds)
      simpa using (hρi.add hσi)
    exact (hf_cont.tendsto z).comp h_arg
  have h_tendsto := MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (μ := μn) (l := nhds (0 : ℝ)) (F := F) (f := fun z => f z)
      h_meas h_bound h_lim
  have h_tendsto' :
      Filter.Tendsto (fun ρ => gaussianNoiseOp n ρ f x) (nhds (0 : ℝ))
        (nhds (gaussianMean n f)) := by
    change Filter.Tendsto
      (fun ρ => ∫ z, f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂μn)
      (nhds (0 : ℝ)) (nhds (∫ ω : Fin n → ℝ, f ω ∂μn))
    exact h_tendsto
  simpa [ContinuousAt, gaussianNoiseOp_zero] using h_tendsto'

/-- For bounded continuous `f`, `P_t f(x) → E f` as `t → ∞`, where `P_t` is the
Ornstein–Uhlenbeck semigroup `ornsteinUhlenbeck' n t`.

Since `e^{-t} → 0`, this is continuity of `ρ ↦ U_ρ f(x)` at `ρ = 0`. -/
lemma ornsteinUhlenbeck'_tendsto_mean {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (_hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hf_meas : Measurable f)
    (hf_bounded : ∃ M : ℝ, ∀ y, |f y| ≤ M)
    (hf_cont : Continuous f) :
    Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f x)
      Filter.atTop (nhds (gaussianMean n f)) := by
  have hρ : Filter.Tendsto (fun t => Real.exp (-t)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  have h_ρ_cont := gaussianNoiseOp_continuousAt_zero f x hf_meas hf_bounded hf_cont
  have h_tendsto := h_ρ_cont.tendsto.comp hρ
  convert h_tendsto using 1
  · ext t
    rfl
  · simp [gaussianNoiseOp_zero]

set_option maxHeartbeats 200000

/-- For `0 < ρ < 1` and bounded continuous `f, g` with values in `[0, 1]` and means in `(0, 1)`,
the Borell path `R_t` converges to `J(E f, E g)` as `t → ∞`.

Since `P_t f → E f` and `P_t g → E g` pointwise and `J` is continuous at `(E f, E g)`, dominated
convergence (with the bound `0 ≤ J ≤ 1`) gives `R_t = E_ρ[J(P_t f, P_t g)] → J(E f, E g)`. -/
lemma R_t_tendsto_borellJ_mean {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : MeasureTheory.Integrable g (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bounded : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hg_bounded : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1)
    (hμg : 0 < gaussianMean n g ∧ gaussianMean n g < 1)
    (h_borell_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)) :
    Filter.Tendsto (fun t => R_t t f g ρ)
      Filter.atTop (nhds (borellJ (gaussianMean n f) (gaussianMean n g) ρ)) := by
  classical
  -- Expand the definition and apply dominated convergence.
  unfold R_t R_t' gaussianNoiseStabilityJ'
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have : MeasureTheory.IsProbabilityMeasure μn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  -- Pointwise convergence of P_t f and P_t g
  have hPf_tendsto : ∀ xy, Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f (x_coords xy))
      Filter.atTop (nhds (gaussianMean n f)) := by
    intro xy
    exact ornsteinUhlenbeck'_tendsto_mean f (x_coords xy) hf_int hf_meas hf_bounded hf_cont
  have hPg_tendsto : ∀ xy, Filter.Tendsto (fun t => ornsteinUhlenbeck' n t g (y_coords xy))
      Filter.atTop (nhds (gaussianMean n g)) := by
    intro xy
    exact ornsteinUhlenbeck'_tendsto_mean g (y_coords xy) hg_int hg_meas hg_bounded hg_cont
  -- Continuity of borellJ at the limit point
  have hJ_cont :
      ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
        (gaussianMean n f, gaussianMean n g) := by
    have h_cont_on := borellJ_continuousOn ρ hρ
    have h_mem :
        (gaussianMean n f, gaussianMean n g) ∈ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
      exact ⟨hμf, hμg⟩
    have h_mem_nhds :
        (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∈ nhds (gaussianMean n f, gaussianMean n g) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds h_mem
    exact h_cont_on.continuousAt h_mem_nhds
  -- Pointwise convergence of the integrand
  have h_pointwise :
      ∀ xy,
        Filter.Tendsto
          (fun t =>
            borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
                    (ornsteinUhlenbeck' n t g (y_coords xy)) ρ)
          Filter.atTop (nhds (borellJ (gaussianMean n f) (gaussianMean n g) ρ)) := by
    intro xy
    have h_pair :
        Filter.Tendsto
          (fun t => (ornsteinUhlenbeck' n t f (x_coords xy),
                     ornsteinUhlenbeck' n t g (y_coords xy)))
          Filter.atTop (nhds (gaussianMean n f, gaussianMean n g)) := by
      refine (Prod.tendsto_iff (seq := fun t =>
        (ornsteinUhlenbeck' n t f (x_coords xy),
         ornsteinUhlenbeck' n t g (y_coords xy))) (p := (gaussianMean n f, gaussianMean n g))).2 ?_
      exact ⟨hPf_tendsto xy, hPg_tendsto xy⟩
    exact hJ_cont.tendsto.comp h_pair
  -- Bound by 1 using borellJ_range
  have h_bound :
      ∀ t, ∀ᵐ xy ∂μn,
        ‖borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
                 (ornsteinUhlenbeck' n t g (y_coords xy)) ρ‖ ≤ 1 := by
    intro t
    refine Filter.Eventually.of_forall ?_
    intro xy
    have hPf_range : 0 ≤ ornsteinUhlenbeck' n t f (x_coords xy) ∧
        ornsteinUhlenbeck' n t f (x_coords xy) ≤ 1 := by
      simpa [ornsteinUhlenbeck'] using gaussianNoiseOp_mem_Icc01 n (Real.exp (-t)) f hf (x_coords xy)
    have hPg_range : 0 ≤ ornsteinUhlenbeck' n t g (y_coords xy) ∧
        ornsteinUhlenbeck' n t g (y_coords xy) ≤ 1 := by
      simpa [ornsteinUhlenbeck'] using gaussianNoiseOp_mem_Icc01 n (Real.exp (-t)) g hg (y_coords xy)
    have hJ :=
      borellJ_range
        (ornsteinUhlenbeck' n t f (x_coords xy))
        (ornsteinUhlenbeck' n t g (y_coords xy)) ρ
        hPf_range hPg_range hρ
    have hJ_le :
        borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
          (ornsteinUhlenbeck' n t g (y_coords xy)) ρ ≤ 1 := by
      calc
        borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
          (ornsteinUhlenbeck' n t g (y_coords xy)) ρ
            ≤ min (ornsteinUhlenbeck' n t f (x_coords xy))
                (ornsteinUhlenbeck' n t g (y_coords xy)) := hJ.2
        _ ≤ 1 := by
          apply min_le_of_left_le
          exact hPf_range.2
    have hJ0 : 0 ≤ borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
        (ornsteinUhlenbeck' n t g (y_coords xy)) ρ := hJ.1
    simpa [Real.norm_eq_abs, abs_of_nonneg hJ0] using hJ_le
  have h_meas :
      ∀ t,
        MeasureTheory.AEStronglyMeasurable
          (fun xy =>
            borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
                    (ornsteinUhlenbeck' n t g (y_coords xy)) ρ) μn := by
    intro t
    have hPt_meas_f : Measurable (ornsteinUhlenbeck' n t f) :=
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).measurable
    have hPt_meas_g : Measurable (ornsteinUhlenbeck' n t g) :=
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).measurable
    have hX : Measurable x_coords :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
    have hY : Measurable y_coords :=
      Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
    have h_pair : Measurable (fun xy =>
        (ornsteinUhlenbeck' n t f (x_coords xy),
         ornsteinUhlenbeck' n t g (y_coords xy))) :=
      Measurable.prodMk (hPt_meas_f.comp hX) (hPt_meas_g.comp hY)
    exact (h_borell_meas.comp h_pair).aestronglyMeasurable
  have h_bound_int : MeasureTheory.Integrable (fun _ : Fin n → ℝ × ℝ => (1 : ℝ)) μn :=
    MeasureTheory.integrable_const 1
  have h_lim :
      ∀ᵐ xy ∂μn,
        Filter.Tendsto
          (fun t =>
            borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
                    (ornsteinUhlenbeck' n t g (y_coords xy)) ρ)
          Filter.atTop (nhds (borellJ (gaussianMean n f) (gaussianMean n g) ρ)) := by
    exact Filter.Eventually.of_forall h_pointwise
  -- Dominated convergence
  have h_tendsto := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := Filter.atTop)
      (F := fun t xy =>
        borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
                (ornsteinUhlenbeck' n t g (y_coords xy)) ρ)
      (f := fun _ => borellJ (gaussianMean n f) (gaussianMean n g) ρ)
      (bound := fun _ => (1 : ℝ))
      (hF_meas := Filter.Eventually.of_forall h_meas)
      (h_bound := Filter.Eventually.of_forall (fun t => h_bound t))
      h_bound_int
      h_lim
  simpa using h_tendsto

/-- `t ↦ R_t` is monotonically non-decreasing on `[0, ∞)` for `C³` functions with values in
`[ε, 1 - ε]` and polynomially growing first, second and third derivatives, given that the path is
continuous on `[0, ∞)` and differentiable on `(0, ∞)` (both are hypotheses).

The derivative of `R_t` is nonnegative on `(0, ∞)` by `deriv_R_t_nonneg`, and the mean value
theorem gives monotonicity. -/
lemma R_t_monotone {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (h_cont : ContinuousOn (fun t => R_t t f g ρ) (Set.Ici 0))
    (h_diff : DifferentiableOn ℝ (fun t => R_t t f g ρ) (Set.Ioi 0)) :
    MonotoneOn (fun t => R_t t f g ρ) (Set.Ici 0) := by
  -- Use the derivative nonnegativity on (0,∞) and the mean value theorem.
  have h_deriv : ∀ t ∈ Set.Ioi 0, 0 ≤ deriv (fun s => R_t s f g ρ) t := by
    intro t ht
    exact deriv_R_t_nonneg f g t ρ hρ hf hg
      εf hεf hεf_half hf_uniform_interior
      εg hεg hεg_half hg_uniform_interior
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth
      hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth ht
  have h_deriv' :
      ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv (fun s => R_t s f g ρ) t := by
    simpa [interior_Ici] using h_deriv
  have h_diff' :
      DifferentiableOn ℝ (fun t => R_t t f g ρ) (interior (Set.Ici (0 : ℝ))) := by
    simpa [interior_Ici] using h_diff
  exact monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) h_cont h_diff' h_deriv'

/-- Functional Borell inequality: for `0 < ρ < 1` and `C³` functions `f, g` with values in
`[εf, 1 - εf]` and `[εg, 1 - εg]` whose first three derivatives grow at most polynomially,
`E_ρ[J(f(X), g(Y))] ≤ J(E f, E g)`, where `J = borellJ`.

The statement also assumes that `t ↦ R_t` is continuous on `[0, ∞)` and differentiable on
`(0, ∞)`, that the means lie in `(0, 1)`, and that `J(·, ·, ρ)` is measurable.

The proof identifies `R_0` with the noise-stability functional, applies monotonicity
of `R_t`, and uses its limit at infinity, `borellJ` evaluated at the two means. -/
theorem gaussian_functional_borell
    (n : ℕ) (f g : GaussianSpace n → ℝ)
    (h_range_f : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_range_g : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h_cont : ContinuousOn (fun t => R_t t f g ρ) (Set.Ici 0))
    (h_diff : DifferentiableOn ℝ (fun t => R_t t f g ρ) (Set.Ioi 0))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1)
    (hμg : 0 < gaussianMean n g ∧ gaussianMean n g < 1)
    (h_borell_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)) :
    gaussianNoiseStabilityJ' n ρ f g ≤ borellJ (gaussianMean n f) (gaussianMean n g) ρ := by
  -- Bounded functions are integrable on a probability space.
  have hf_int : MeasureTheory.Integrable f
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    apply MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) 1
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx := h_range_f x
    have h_abs : |f x| ≤ 1 := by
      refine abs_le.mpr ?_
      constructor
      · linarith [hx.1]
      · exact hx.2
    simpa [Real.norm_eq_abs] using h_abs
  have hg_int : MeasureTheory.Integrable g
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    apply MeasureTheory.Integrable.of_bound (hg_meas.aestronglyMeasurable) 1
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx := h_range_g x
    have h_abs : |g x| ≤ 1 := by
      refine abs_le.mpr ?_
      constructor
      · linarith [hx.1]
      · exact hx.2
    simpa [Real.norm_eq_abs] using h_abs
  -- Step 1: R_0 = gaussianNoiseStabilityJ' n ρ f g
  have h_R0 : R_t 0 f g ρ = gaussianNoiseStabilityJ' n ρ f g :=
    R_t_at_zero f g ρ hf_int hg_int
  -- Step 2: R_t is monotone
  have h_mono : MonotoneOn (fun t => R_t t f g ρ) (Set.Ici 0) :=
    R_t_monotone f g ρ hρ h_range_f h_range_g
      εf hεf hεf_half hf_uniform_interior
      εg hεg hεg_half hg_uniform_interior
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth
      hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth
      h_cont h_diff
  -- Step 3: R_t → borellJ (gaussianMean n f) (gaussianMean n g) ρ as t → ∞
  have hf_bounded : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := h_range_f x
    have hx' : |f x| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using hx'
  have hg_bounded : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := h_range_g x
    have hx' : |g x| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using hx'
  have h_limit : Filter.Tendsto (fun t => R_t t f g ρ)
      Filter.atTop (nhds (borellJ (gaussianMean n f) (gaussianMean n g) ρ)) :=
    R_t_tendsto_borellJ_mean f g ρ hρ h_range_f h_range_g hf_int hg_int
      hf_meas hg_meas hf_bounded hg_bounded hf_cont hg_cont hμf hμg h_borell_meas
  -- Conclusion: use monotonicity on [0,∞) to get R_0 ≤ lim R_t
  have h_eventually : ∀ᶠ t in Filter.atTop, R_t 0 f g ρ ≤ R_t t f g ρ := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨0, ?_⟩
    intro t ht
    have ht' : t ∈ Set.Ici (0 : ℝ) := by exact ht
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
    exact h_mono h0 ht' ht
  rw [← h_R0]
  exact ge_of_tendsto h_limit h_eventually

/-- The midpoint `z₁ = (x + y)/2`; together with `z₂ = (x - y)/2` it satisfies `x = z₁ + z₂` and
`y = z₁ - z₂`. -/
noncomputable def z1 {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i => (x i + y i) / 2
/-- The half-difference `z₂ = (x - y)/2`. -/

noncomputable def z2 {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i => (x i - y i) / 2

lemma z1_add_z2_eq_x {n : ℕ} (x y : Fin n → ℝ) : z1 x y + z2 x y = x := by
  ext i
  simp only [Pi.add_apply, z1, z2]
  ring

lemma z1_sub_z2_eq_y {n : ℕ} (x y : Fin n → ℝ) : z1 x y - z2 x y = y := by
  ext i
  simp only [Pi.sub_apply, z1, z2]
  ring

lemma v_diff_z1_z2 {n : ℕ} (v : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :
    v x - v y = v (z1 x y + z2 x y) - v (z1 x y - z2 x y) := by
  simp [z1_add_z2_eq_x, z1_sub_z2_eq_y]



end Gaussian
