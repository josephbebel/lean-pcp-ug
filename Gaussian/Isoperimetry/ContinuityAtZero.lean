import Gaussian.Isoperimetry.RtDifferentiable
import Gaussian.Borell.J.ContinuousAtBoundary
import Gaussian.Borell.J.Measurability
import Gaussian.Linear.Combination
import Gaussian.NoiseOp.StronglyMeasurable
import Gaussian.NoiseOp.Limits
import Gaussian.Borell.RtPath.BoundaryValues
import Gaussian.Isoperimetry.Euclidean.OUMean

/-!
# Continuity of the Borell path at `t = 0`

Let `R_t = E_ρ[J(P_t f(X), P_t g(Y))]` be the Borell interpolation along the Ornstein–Uhlenbeck
(OU) semigroup, with `J = borellJ`. This file proves continuity at `t = 0` of the OU semigroup
on continuous bounded functions and of `R_t` (`R_t_tendsto_at_zero`, `R_t_continuousOn_Ici`),
the functional Borell inequality for `C³` inputs with values in `[δ, 1 - δ]`
(`noiseStability_truncated_le_borellJ`), and continuity of the noise stability
`gaussianNoiseStabilityJ'` under bounded pointwise convergence
(`noiseStabilityJ'_tendsto_of_pointwise`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! ### Continuity at `t = 0` for the OU semigroup -/


/-- For continuous bounded `g`, `P_t g x → g x` as `t → 0⁺`. -/
lemma ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) (x : Fin n → ℝ) :
    Filter.Tendsto (fun t => ornsteinUhlenbeck' n t g x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
  classical
  let μn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure μn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  obtain ⟨M, hM⟩ := hg_bdd
  let ρ : ℝ → ℝ := fun t => Real.exp (-t)
  let σ : ℝ → ℝ := fun t => Real.sqrt (1 - (ρ t)^2)
  let F : ℝ → (Fin n → ℝ) → ℝ :=
    fun t z => g (fun i => ρ t * x i + σ t * z i)
  have h_meas : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      MeasureTheory.AEStronglyMeasurable (F t) μn := by
    refine Filter.Eventually.of_forall ?_
    intro t
    have h_aff :
        Measurable (fun z : Fin n → ℝ => fun i =>
          ρ t * x i + σ t * z i) := by
      refine Measurable.of_eval ?_
      intro i
      exact (measurable_const.mul measurable_const).add
        (measurable_const.mul (measurable_pi_apply i))
    exact (hg_cont.measurable.comp h_aff).aestronglyMeasurable
  have h_bound : ∃ C, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      (∀ᵐ z ∂μn, ‖F t z‖ ≤ C) := by
    refine ⟨M, Filter.Eventually.of_forall ?_⟩
    intro t
    refine Filter.Eventually.of_forall ?_
    intro z
    simpa [F, Real.norm_eq_abs] using hM (fun i => ρ t * x i + σ t * z i)
  have h_lim :
      ∀ᵐ z ∂μn, Filter.Tendsto (fun t => F t z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
    refine Filter.Eventually.of_forall ?_
    intro z
    have hρ0 : Filter.Tendsto (fun t => Real.exp (-t)) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
      have h_neg : Filter.Tendsto (fun t : ℝ => -t) (nhds 0) (nhds (0 : ℝ)) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      change Filter.Tendsto (Real.exp ∘ fun t : ℝ => -t) (nhds 0) (nhds (1 : ℝ))
      simpa using (Real.continuous_exp.tendsto (0 : ℝ)).comp h_neg
    have hρ : Filter.Tendsto (fun t => Real.exp (-t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) :=
      hρ0.mono_left nhdsWithin_le_nhds
    have hρ2 : Filter.Tendsto (fun t => (ρ t)^2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      simpa [ρ] using (hρ.pow 2)
    have hσ : Filter.Tendsto (fun t => σ t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun t => 1 - (ρ t)^2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        have hconst :
            Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) :=
          tendsto_const_nhds
        simpa [sub_self] using (hconst.sub hρ2)
      have h2 : Filter.Tendsto (fun u : ℝ => Real.sqrt u)
          (nhds (0 : ℝ)) (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto (0 : ℝ))
      change Filter.Tendsto ((fun u : ℝ => Real.sqrt u) ∘ fun t => 1 - (ρ t)^2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ))
      simpa using h2.comp h1
    have h_arg :
        Filter.Tendsto
          (fun t => fun i => ρ t * x i + σ t * z i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      refine tendsto_pi_nhds.2 ?_
      intro i
      have hρx : Filter.Tendsto (fun t => ρ t * x i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * x i)) := by
        simpa using (hρ.mul tendsto_const_nhds)
      have hσz : Filter.Tendsto (fun t => σ t * z i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * z i)) := by
        simpa using (hσ.mul tendsto_const_nhds)
      simpa using (hρx.add hσz)
    exact (hg_cont.tendsto x).comp h_arg
  have h_tendsto :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (μ := μn) (l := nhdsWithin 0 (Set.Ioi 0)) (F := F)
      (f := fun _ : Fin n → ℝ => g x) h_meas h_bound h_lim
  simpa [ornsteinUhlenbeck', gaussianNoiseOp, F, ρ, σ, μn] using h_tendsto

/-- For `0 < ρ < 1` and continuous measurable `f, g` with values in `(0,1)`, `R_t f g ρ → R_0 f g ρ`
as `t → 0⁺`.

Proof by dominated convergence on the correlated Gaussian space: `P_t f → f` and `P_t g → g`
pointwise (`ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont`), `J` is continuous on `(0,1)²`
(`borellJ_continuousOn`), and `0 ≤ J ≤ 1` on `[0,1]²`. The limit is identified with `R_0` by
`R_t_at_zero`. -/
lemma R_t_tendsto_at_zero {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_cont : Continuous f) (hg_cont : Continuous g) :
        Filter.Tendsto (fun t => R_t t f g ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (R_t 0 f g ρ)) := by
  classical
  -- Expand `R_t` as an integral and apply dominated convergence.
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have : MeasureTheory.IsProbabilityMeasure μn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _

  -- Integrability of `f` and `g` under the standard Gaussian product measure (bounded by 1).
  let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hf_int : MeasureTheory.Integrable f γn := by
    refine MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have hx := hf x
    have h_abs : |f x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using h_abs
  have hg_int : MeasureTheory.Integrable g γn := by
    refine MeasureTheory.Integrable.of_bound (hg_meas.aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have hx := hg x
    have h_abs : |g x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using h_abs

  have hR0 : R_t 0 f g ρ = gaussianNoiseStabilityJ' n ρ f g := R_t_at_zero f g ρ hf_int hg_int
  let F : ℝ → (Fin n → ℝ × ℝ) → ℝ := fun t xy =>
    borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
            (ornsteinUhlenbeck' n t g (y_coords xy)) ρ
  have hR_eq : ∀ t, R_t t f g ρ = ∫ xy, F t xy ∂μn := by
    intro t
    simp [R_t, R_t', gaussianNoiseStabilityJ', F, μn, x_coords, y_coords]

  -- Measurability of `F t` for each t.
  have hF_meas : ∀ t, MeasureTheory.AEStronglyMeasurable (F t) μn := by
    intro t
    have hx_coords_meas : Measurable x_coords := by
      simpa [x_coords] using
        (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
    have hy_coords_meas : Measurable y_coords := by
      simpa [y_coords] using
        (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
    -- Measurability of `P_t f` and `P_t g`.
    have hPf_meas : Measurable (ornsteinUhlenbeck' n t f) := by
      change Measurable (gaussianNoiseOp n (Real.exp (-t)) f)
      exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).measurable
    have hPg_meas : Measurable (ornsteinUhlenbeck' n t g) := by
      change Measurable (gaussianNoiseOp n (Real.exp (-t)) g)
      exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).measurable
    have h_pair_meas :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          (ornsteinUhlenbeck' n t f (x_coords xy),
           ornsteinUhlenbeck' n t g (y_coords xy))) :=
      Measurable.prodMk (hPf_meas.comp hx_coords_meas) (hPg_meas.comp hy_coords_meas)
    have hJ_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) :=
      borellJ_measurable ρ hρ
    exact (hJ_meas.comp h_pair_meas).aestronglyMeasurable

  -- Pointwise convergence of `F t xy` as t → 0+.
  have h_pointwise :
      ∀ xy,
        Filter.Tendsto (fun t => F t xy) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (borellJ (f (x_coords xy)) (g (y_coords xy)) ρ)) := by
    intro xy
    -- `P_t → id` pointwise on continuous bounded inputs.
    have hf_bdd' : ∀ x, |f x| ≤ 1 := fun x => by
      have hx := hf x
      exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have hg_bdd' : ∀ x, |g x| ≤ 1 := fun x => by
      have hx := hg x
      exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have hPf :
        Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f (x_coords xy))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f (x_coords xy))) :=
      ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont (n := n) f hf_cont ⟨1, hf_bdd'⟩ (x_coords xy)
    have hPg :
        Filter.Tendsto (fun t => ornsteinUhlenbeck' n t g (y_coords xy))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (g (y_coords xy))) :=
      ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont (n := n) g hg_cont ⟨1, hg_bdd'⟩ (y_coords xy)
    -- Continuity of borellJ at the interior point (f x, g y).
    have hJ_cont :
        ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
          (f (x_coords xy), g (y_coords xy)) := by
      have h_cont_on := borellJ_continuousOn ρ hρ
      have h_mem :
          (f (x_coords xy), g (y_coords xy)) ∈ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
        exact ⟨hf_interior (x_coords xy), hg_interior (y_coords xy)⟩
      have h_mem_nhds :
          (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∈ nhds (f (x_coords xy), g (y_coords xy)) :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds h_mem
      exact h_cont_on.continuousAt h_mem_nhds
    have h_pair :
        Filter.Tendsto
            (fun t =>
              (ornsteinUhlenbeck' n t f (x_coords xy),
               ornsteinUhlenbeck' n t g (y_coords xy)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (f (x_coords xy), g (y_coords xy))) :=
      Filter.Tendsto.prodMk_nhds hPf hPg
    exact hJ_cont.tendsto.comp h_pair

  have h_lim :
      ∀ᵐ xy ∂μn,
        Filter.Tendsto (fun t => F t xy) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (borellJ (f (x_coords xy)) (g (y_coords xy)) ρ)) :=
    Filter.Eventually.of_forall h_pointwise

  -- Uniform bound by 1 (since 0 ≤ borellJ ≤ 1 on [0,1]²).
  have h_bound :
      ∀ t, ∀ᵐ xy ∂μn, ‖F t xy‖ ≤ 1 := by
    intro t
    refine Filter.Eventually.of_forall ?_
    intro xy
    have hPf_range : 0 ≤ ornsteinUhlenbeck' n t f (x_coords xy) ∧
        ornsteinUhlenbeck' n t f (x_coords xy) ≤ 1 := by
      simpa [ornsteinUhlenbeck'] using
        gaussianNoiseOp_mem_Icc01 n (Real.exp (-t)) f hf (x_coords xy)
    have hPg_range : 0 ≤ ornsteinUhlenbeck' n t g (y_coords xy) ∧
        ornsteinUhlenbeck' n t g (y_coords xy) ≤ 1 := by
      simpa [ornsteinUhlenbeck'] using
        gaussianNoiseOp_mem_Icc01 n (Real.exp (-t)) g hg (y_coords xy)
    have hJ := borellJ_range
      (ornsteinUhlenbeck' n t f (x_coords xy))
      (ornsteinUhlenbeck' n t g (y_coords xy)) ρ hPf_range hPg_range hρ
    have h_le_one : borellJ (ornsteinUhlenbeck' n t f (x_coords xy))
        (ornsteinUhlenbeck' n t g (y_coords xy)) ρ ≤ 1 := by
      have : min (ornsteinUhlenbeck' n t f (x_coords xy))
          (ornsteinUhlenbeck' n t g (y_coords xy)) ≤ 1 := by
        exact le_trans (min_le_left _ _) hPf_range.2
      exact le_trans hJ.2 this
    have h_nonneg : 0 ≤ F t xy := hJ.1
    simpa [F, Real.norm_eq_abs, abs_of_nonneg h_nonneg] using h_le_one

  have h_bound_int : MeasureTheory.Integrable (fun _ : Fin n → ℝ × ℝ => (1 : ℝ)) μn :=
    MeasureTheory.integrable_const 1

  have hF_meas_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), MeasureTheory.AEStronglyMeasurable (F t) μn :=
    Filter.Eventually.of_forall hF_meas

  -- Dominated convergence.
  have h_tendsto :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μn) (l := nhdsWithin 0 (Set.Ioi 0))
      (F := F)
      (f := fun xy => borellJ (f (x_coords xy)) (g (y_coords xy)) ρ)
      (bound := fun _ => (1 : ℝ))
      hF_meas_ev
      (Filter.Eventually.of_forall h_bound)
      h_bound_int
      h_lim
  -- The limit integral is `gaussianNoiseStabilityJ' n ρ f g`.
  have h_limit_eq :
      (∫ xy, borellJ (f (x_coords xy)) (g (y_coords xy)) ρ ∂μn) =
        gaussianNoiseStabilityJ' n ρ f g := by
    simp [gaussianNoiseStabilityJ', μn, x_coords, y_coords]
  have : Filter.Tendsto (fun t => R_t t f g ρ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianNoiseStabilityJ' n ρ f g)) := by
    simpa [hR_eq, h_limit_eq] using h_tendsto
  simpa [hR0] using this

/-- For `0 < ρ < 1` and `C³` functions `f, g` with values in `[εf, 1 - εf]` and `[εg, 1 - εg]`
(`εf, εg > 0`) whose gradients have polynomial growth, `t ↦ R_t f g ρ` is continuous on
`[0, ∞)`: it is differentiable on `(0, ∞)` (`R_t_differentiableOn_Ioi`) and right-continuous at
`0` (`R_t_tendsto_at_zero`). -/
lemma R_t_continuousOn_Ici {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m)) :
    ContinuousOn (fun t => R_t t f g ρ) (Set.Ici 0) := by
  -- Differentiability on `(0, ∞)`
  have h_diff : DifferentiableOn ℝ (fun t => R_t t f g ρ) (Set.Ioi 0) :=
    R_t_differentiableOn_Ioi f g ρ hρ hf hg εf hεf hf_uniform_interior
      εg hεg hg_uniform_interior hf_meas hg_meas hf_smooth hg_smooth
      hf_grad_growth hg_grad_growth
  -- Continuity on `(0, ∞)`
  have h_cont_Ioi : ContinuousOn (fun t => R_t t f g ρ) (Set.Ioi 0) :=
    h_diff.continuousOn
  -- Right limit at `0`
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεf (hf_uniform_interior x).1,
     lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεg (hg_uniform_interior x).1,
     lt_of_le_of_lt (hg_uniform_interior x).2 (by linarith)⟩
  have h_tendsto : Filter.Tendsto (fun t => R_t t f g ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (R_t 0 f g ρ)) :=
    R_t_tendsto_at_zero f g ρ hρ hf hg hf_interior hg_interior
      hf_meas hg_meas hf_cont hg_cont
  -- Continuity within `[0, ∞)` at `0`
  have h_cwa_Ioi : ContinuousWithinAt (fun t => R_t t f g ρ) (Set.Ioi 0) 0 := h_tendsto
  have h_cwa_Ici : ContinuousWithinAt (fun t => R_t t f g ρ) (Set.Ici 0) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp h_cwa_Ioi
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
  · -- t = 0
    exact h_cwa_Ici
  · -- t > 0: `(0, ∞)` is a neighborhood of `t`
    have ht_mem : t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr ht_pos
    have h_cwa_t : ContinuousWithinAt (fun t => R_t t f g ρ) (Set.Ioi 0) t :=
      h_cont_Ioi t ht_mem
    have h_nhds : Set.Ioi (0 : ℝ) ∈ nhds t := Ioi_mem_nhds ht_pos
    have h_ca : ContinuousAt (fun t => R_t t f g ρ) t :=
      h_cwa_t.continuousAt h_nhds
    exact h_ca.continuousWithinAt

/-- Functional Borell inequality for `C³` inputs bounded away from `0` and `1`: if `0 < δ ≤ 1/2`,
`f` is continuous and `C³` with values in `[δ, 1 - δ]`, its first three derivatives have
polynomial growth, and its Gaussian mean lies in `(0,1)`, then for `0 < ρ < 1`
`gaussianNoiseStabilityJ' n ρ f f ≤ J(E f, E f; ρ)`.

This applies `gaussian_functional_borell`; the continuity of `t ↦ R_t(f,f,ρ)` on `[0,∞)` and its
differentiability on `(0,∞)`, which that theorem takes as hypotheses, come from
`R_t_continuousOn_Ici` and `R_t_differentiableOn_Ioi`. -/
lemma noiseStability_truncated_le_borellJ {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1/2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ)
    (hf_meas : Measurable f) (hf_smooth : ContDiff ℝ 3 f)
    (hf_cont : Continuous f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1) :
    gaussianNoiseStabilityJ' n ρ f f ≤ borellJ (gaussianMean n f) (gaussianMean n f) ρ := by
  have hf_range01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨le_trans (le_of_lt hδ) (hf_range x).1,
    le_trans (hf_range x).2 (by linarith)⟩
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hδ (hf_range x).1, lt_of_le_of_lt (hf_range x).2 (by linarith)⟩
  have h_diff : DifferentiableOn ℝ (fun t => R_t t f f ρ) (Set.Ioi 0) :=
    R_t_differentiableOn_Ioi f f ρ hρ hf_range01 hf_range01
      δ hδ hf_range δ hδ hf_range
      hf_meas hf_meas hf_smooth hf_smooth hf_grad_growth hf_grad_growth
  have h_cont : ContinuousOn (fun t => R_t t f f ρ) (Set.Ici 0) :=
    R_t_continuousOn_Ici f f ρ hρ hf_range01 hf_range01
      δ hδ hf_range δ hδ hf_range
      hf_meas hf_meas hf_cont hf_cont hf_smooth hf_smooth hf_grad_growth hf_grad_growth
  have h_borellJ_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) := by
    exact borellJ_measurable ρ hρ
  exact gaussian_functional_borell n f f hf_range01 hf_range01
    δ hδ hδ_half hf_range δ hδ hδ_half hf_range
    hf_meas hf_meas hf_smooth hf_smooth
    hf_grad_growth hf_grad_growth hf_hess_growth hf_hess_growth
    hf_third_growth hf_third_growth ρ hρ h_cont h_diff hf_cont hf_cont hμf hμf h_borellJ_meas



/-- Noise stability is continuous under bounded pointwise convergence: if measurable `f_k` with
values in `[0,1]` converge pointwise to `f` with values in `[0,1]`, then
`gaussianNoiseStabilityJ' n ρ f_k f_k → gaussianNoiseStabilityJ' n ρ f f` for `0 < ρ < 1`.
Proof by dominated convergence: `J` is continuous on `[0,1]²` and `0 ≤ J ≤ 1` there. -/
lemma noiseStabilityJ'_tendsto_of_pointwise {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ) (f_seq : ℕ → (Fin n → ℝ) → ℝ)
    (hf_seq_meas : ∀ k, Measurable (f_seq k))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_seq_range : ∀ k x, 0 ≤ f_seq k x ∧ f_seq k x ≤ 1)
    (hf_pointwise : ∀ x, Filter.Tendsto (fun k => f_seq k x) Filter.atTop (nhds (f x))) :
    Filter.Tendsto (fun k => gaussianNoiseStabilityJ' n ρ (f_seq k) (f_seq k))
      Filter.atTop (nhds (gaussianNoiseStabilityJ' n ρ f f)) := by
  unfold gaussianNoiseStabilityJ'
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  -- The integrand converges pointwise
  have h_pointwise : ∀ xy,
      Filter.Tendsto (fun k => borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ)
        Filter.atTop (nhds (borellJ (f (x_coords xy)) (f (y_coords xy)) ρ)) := by
    intro xy
    have hJ_cont : ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
        (f (x_coords xy), f (y_coords xy)) := by
      -- `J` is continuous on `(0,1)²` and, by its piecewise definition, at each boundary point
      -- of `[0,1]²`.
      let x₀ := f (x_coords xy)
      let y₀ := f (y_coords xy)
      have hx₀ := hf_range (x_coords xy)
      have hy₀ := hf_range (y_coords xy)
      by_cases hx₀_pos : 0 < x₀
      · by_cases hx₀_lt1 : x₀ < 1
        · by_cases hy₀_pos : 0 < y₀
          · by_cases hy₀_lt1 : y₀ < 1
            · -- Interior case
              have hρ_abs : |ρ| < 1 := by rw [abs_lt]; exact ⟨by linarith [hρ.1], hρ.2⟩
              have h_interior : (x₀, y₀) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by
                simp only [Set.mem_prod, Set.mem_Ioo]
                exact ⟨⟨hx₀_pos, hx₀_lt1⟩, ⟨hy₀_pos, hy₀_lt1⟩⟩
              exact (borellJ_continuousOn ρ hρ).continuousAt
                (IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo) h_interior)
            · -- y₀ = 1 case: borellJ(x, 1) = x, continuous in x
              have hy₀_eq1 : y₀ = 1 := le_antisymm hy₀.2 (not_lt.mp hy₀_lt1)
              rw [show (x₀, y₀) = (x₀, 1) by rw [hy₀_eq1]]
              exact borellJ_continuousAt_y_one x₀ hx₀_pos hx₀_lt1 ρ hρ
          · -- y₀ = 0 case: borellJ(x, 0) = 0, constant
            have hy₀_eq0 : y₀ = 0 := le_antisymm (not_lt.mp hy₀_pos) hy₀.1
            rw [show (x₀, y₀) = (x₀, 0) by rw [hy₀_eq0]]
            exact borellJ_continuousAt_y_zero x₀ ⟨le_of_lt hx₀_pos, le_of_lt hx₀_lt1⟩ ρ hρ
        · -- x₀ = 1 case: borellJ(1, y) = y, continuous in y
          have hx₀_eq1 : x₀ = 1 := le_antisymm hx₀.2 (not_lt.mp hx₀_lt1)
          rw [show (x₀, y₀) = (1, y₀) by rw [hx₀_eq1]]
          by_cases hy₀_pos' : 0 < y₀
          · by_cases hy₀_lt1' : y₀ < 1
            · exact borellJ_continuousAt_x_one y₀ hy₀_pos' hy₀_lt1' ρ hρ
            · -- y₀ = 1 case: corner (1, 1)
              have hy₀_eq1 : y₀ = 1 := le_antisymm hy₀.2 (not_lt.mp hy₀_lt1')
              rw [show ((1 : ℝ), y₀) = (1, 1) by rw [hy₀_eq1]]
              exact borellJ_continuousAt_corner_11 ρ hρ
          · -- y₀ = 0 case: point (1, 0)
            have hy₀_eq0 : y₀ = 0 := le_antisymm (not_lt.mp hy₀_pos') hy₀.1
            rw [show ((1 : ℝ), y₀) = (1, 0) by rw [hy₀_eq0]]
            exact borellJ_continuousAt_y_zero 1 ⟨by linarith, le_refl 1⟩ ρ hρ
      · -- x₀ = 0 case: borellJ(0, y) = 0, constant
        have hx₀_eq0 : x₀ = 0 := le_antisymm (not_lt.mp hx₀_pos) hx₀.1
        rw [show (x₀, y₀) = (0, y₀) by rw [hx₀_eq0]]
        exact borellJ_continuousAt_x_zero y₀ hy₀ ρ hρ
    have h_pair : Filter.Tendsto (fun k => (f_seq k (x_coords xy), f_seq k (y_coords xy)))
        Filter.atTop (nhds (f (x_coords xy), f (y_coords xy))) := by
      exact Filter.Tendsto.prodMk_nhds (hf_pointwise (x_coords xy)) (hf_pointwise (y_coords xy))
    exact hJ_cont.tendsto.comp h_pair
  -- The integrand is bounded by 1
  have h_bound : ∀ k, ∀ᵐ xy ∂μn,
      ‖borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ‖ ≤ 1 := by
    intro k
    refine Filter.Eventually.of_forall ?_
    intro xy
    have hfk_x := hf_seq_range k (x_coords xy)
    have hfk_y := hf_seq_range k (y_coords xy)
    have hJ := borellJ_range (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ hfk_x hfk_y hρ
    rw [Real.norm_of_nonneg hJ.1]
    -- borellJ ≤ min(a, b) ≤ 1 for a, b ∈ [0,1]
    calc borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ
        ≤ min (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) := hJ.2
      _ ≤ f_seq k (x_coords xy) := min_le_left _ _
      _ ≤ 1 := hfk_x.2
  -- Measurability of the integrands
  have h_meas : ∀ k, MeasureTheory.AEStronglyMeasurable
      (fun xy => borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ) μn := by
    intro k
    have hx_meas : Measurable x_coords := Measurable.of_eval fun i =>
      measurable_fst.comp (measurable_pi_apply i)
    have hy_meas : Measurable y_coords := Measurable.of_eval fun i =>
      measurable_snd.comp (measurable_pi_apply i)
    have hfk_x_meas : Measurable (f_seq k ∘ x_coords) := (hf_seq_meas k).comp hx_meas
    have hfk_y_meas : Measurable (f_seq k ∘ y_coords) := (hf_seq_meas k).comp hy_meas
    have hJ_meas : Measurable (fun xy => borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ) := by
      have h_borellJ_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) :=
        borellJ_measurable ρ hρ
      have h_pair_meas : Measurable (fun xy => (f_seq k (x_coords xy), f_seq k (y_coords xy))) :=
        hfk_x_meas.prodMk hfk_y_meas
      exact h_borellJ_meas.comp h_pair_meas
    exact hJ_meas.aestronglyMeasurable
  have h_bound_int : MeasureTheory.Integrable (fun _ : Fin n → ℝ × ℝ => (1 : ℝ)) μn := by
    exact MeasureTheory.integrable_const 1
  have h_ae_lim : ∀ᵐ xy ∂μn, Filter.Tendsto
      (fun k => borellJ (f_seq k (x_coords xy)) (f_seq k (y_coords xy)) ρ)
      Filter.atTop (nhds (borellJ (f (x_coords xy)) (f (y_coords xy)) ρ)) := by
    exact Filter.Eventually.of_forall h_pointwise
  -- Dominated convergence
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ => 1) h_meas h_bound_int h_bound h_ae_lim

end Gaussian
