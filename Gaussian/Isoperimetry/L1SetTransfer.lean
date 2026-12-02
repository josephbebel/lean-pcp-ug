import Gaussian.Isoperimetry.L1IndicatorApprox

/-!
# From the functional Borell inequality to sets

The set-level Borell bound `set_noise_stability_le_borellJ`: for measurable `A` and `ρ ∈ (0,1)`,
the probability that two `ρ`-correlated standard Gaussians both lie in `A` is at most
`borellJ (μ A) (μ A) ρ`. It is obtained from the functional inequality by `L¹` approximation of the
indicator (`noiseStability_le_borellJ_of_l1_approximation`, `noiseStability_indicator_le_borellJ`).
The file also bounds the complement of a thickening by noise stability of the complement
(`thickening_from_noise_stability`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- Limiting step of the indicator approximation. Let `0 < ρ < 1`, let `f₀` and `f k` be
measurable with values in `[0,1]`, and suppose `f k → f₀` in `L¹(γₙ)`. If every `f k` satisfies
the Borell bound `gaussianNoiseStabilityJ' n ρ (f k) (f k) ≤ borellJ (E f k) (E f k) ρ`, then so
does `f₀`. -/
lemma noiseStability_le_borellJ_of_l1_approximation {n : ℕ}
    (f₀ : (Fin n → ℝ) → ℝ) (f : ℕ → (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf₀_meas : Measurable f₀)
    (hf₀_range : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1)
    (hf_meas : ∀ k, Measurable (f k))
    (hf_range : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1)
    (h_l1 :
      Filter.Tendsto
        (fun k =>
          ∫ x, ‖f k x - f₀ x‖
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        Filter.atTop (nhds 0))
    (h_ineq : ∀ k,
      gaussianNoiseStabilityJ' n ρ (f k) (f k) ≤
        borellJ (gaussianMean n (f k)) (gaussianMean n (f k)) ρ) :
    gaussianNoiseStabilityJ' n ρ f₀ f₀ ≤
      borellJ (gaussianMean n f₀) (gaussianMean n f₀) ρ := by
  let μn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hμn_prob : MeasureTheory.IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
  have hf₀_int : MeasureTheory.Integrable f₀ μn := by
    refine MeasureTheory.Integrable.of_bound hf₀_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hx := hf₀_range x
    simpa [Real.norm_eq_abs] using norm_01_abs_le _ hx.1 hx.2

  let μ2n : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  have hμ2n_prob : MeasureTheory.IsProbabilityMeasure μ2n := by
    simpa [μ2n] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (μ := fun _ : Fin n => bivariateGaussian ρ))

  have hx_map : MeasureTheory.Measure.map x_coords μ2n = μn := by
    classical
    have hmap :=
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ)
          (f := fun _ : Fin n => Prod.fst) (hf := fun _ => measurable_fst.aemeasurable))
    simp only [μ2n, μn, x_coords] at hmap ⊢
    rw [hmap]
    congr 1; funext i
    exact bivariateGaussian_fst_marginal ρ
  have hy_map : MeasureTheory.Measure.map y_coords μ2n = μn := by
    classical
    have hmap :=
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ)
          (f := fun _ : Fin n => Prod.snd) (hf := fun _ => measurable_snd.aemeasurable))
    simp only [μ2n, μn, y_coords] at hmap ⊢
    rw [hmap]
    congr 1; funext i
    exact bivariateGaussian_snd_marginal ρ (by
      rw [abs_of_pos hρ.1]
      exact hρ.2.le)
  have hx_coords_meas : Measurable x_coords := by
    simpa [x_coords] using
      (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
  have hy_coords_meas : Measurable y_coords := by
    simpa [y_coords] using
      (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))

  have h_comp_bound : ∀ k x, ‖f k x - f₀ x‖ ≤ 1 := by
    intro k x
    simpa [Real.norm_eq_abs] using
      (abs_sub_le_one_of_01 (f k x) (f₀ x)
        (hf_range k x).1 (hf_range k x).2
        (hf₀_range x).1 (hf₀_range x).2)
  have h_comp_l1 : Filter.Tendsto
      (fun k => ∫ x, ‖f k x - f₀ x‖ ∂μn) Filter.atTop (nhds 0) := by
    simpa [μn, norm_sub_rev] using h_l1

  have hf_x_tendstoInMeasure :
      MeasureTheory.TendstoInMeasure μ2n (fun k xy => f k (x_coords xy)) Filter.atTop
        (fun xy => f₀ (x_coords xy)) :=
    tendstoInMeasure_comp_of_l1_tendsto μn μ2n f f₀ x_coords
      hf_meas hf₀_meas hx_coords_meas hx_map h_comp_bound h_comp_l1
  have hf_y_tendstoInMeasure :
      MeasureTheory.TendstoInMeasure μ2n (fun k xy => f k (y_coords xy)) Filter.atTop
        (fun xy => f₀ (y_coords xy)) :=
    tendstoInMeasure_comp_of_l1_tendsto μn μ2n f f₀ y_coords
      hf_meas hf₀_meas hy_coords_meas hy_map h_comp_bound h_comp_l1

  rcases MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae hf_x_tendstoInMeasure with
    ⟨nsx, hnsx_mono, hnsx_ae⟩
  have hf_y_sub :
      MeasureTheory.TendstoInMeasure μ2n (fun k xy => f (nsx k) (y_coords xy)) Filter.atTop
        (fun xy => f₀ (y_coords xy)) :=
    MeasureTheory.TendstoInMeasure.comp hf_y_tendstoInMeasure hnsx_mono.tendsto_atTop
  rcases MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae hf_y_sub with
    ⟨nsy, hnsy_mono, hnsy_ae⟩
  let ns : ℕ → ℕ := fun k => nsx (nsy k)
  have hns_mono : StrictMono ns := hnsx_mono.comp hnsy_mono
  have hfx_ae :
      ∀ᵐ xy ∂μ2n, Filter.Tendsto (fun k => f (ns k) (x_coords xy)) Filter.atTop
        (nhds (f₀ (x_coords xy))) := by
    filter_upwards [hnsx_ae] with xy hx
    exact hx.comp hnsy_mono.tendsto_atTop
  have hfy_ae :
      ∀ᵐ xy ∂μ2n, Filter.Tendsto (fun k => f (ns k) (y_coords xy)) Filter.atTop
        (nhds (f₀ (y_coords xy))) := by
    simpa [ns] using hnsy_ae

  have h_lhs_lim :
      Filter.Tendsto (fun k => gaussianNoiseStabilityJ' n ρ (f (ns k)) (f (ns k)))
        Filter.atTop (nhds (gaussianNoiseStabilityJ' n ρ f₀ f₀)) := by
    have h_borellJ_meas : Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) :=
      borellJ_measurable ρ hρ
    have h_meas :
        ∀ k, MeasureTheory.AEStronglyMeasurable
          (fun xy => borellJ (f (ns k) (x_coords xy)) (f (ns k) (y_coords xy)) ρ) μ2n := by
      intro k
      have hx_meas : Measurable (fun xy => f (ns k) (x_coords xy)) :=
        (hf_meas (ns k)).comp (by fun_prop)
      have hy_meas : Measurable (fun xy => f (ns k) (y_coords xy)) :=
        (hf_meas (ns k)).comp (by fun_prop)
      have h_pair_meas :
          Measurable (fun xy => (f (ns k) (x_coords xy), f (ns k) (y_coords xy))) :=
        hx_meas.prodMk hy_meas
      exact (h_borellJ_meas.comp h_pair_meas).aestronglyMeasurable
    have h_bound_int :
        MeasureTheory.Integrable (fun _ : Fin n → ℝ × ℝ => (1 : ℝ)) μ2n :=
      MeasureTheory.integrable_const 1
    have h_bound :
        ∀ k, ∀ᵐ xy ∂μ2n,
          ‖borellJ (f (ns k) (x_coords xy)) (f (ns k) (y_coords xy)) ρ‖ ≤ 1 := by
      intro k
      refine Filter.Eventually.of_forall ?_
      intro xy
      have hfk_x := hf_range (ns k) (x_coords xy)
      have hfk_y := hf_range (ns k) (y_coords xy)
      have hJ := borellJ_range (f (ns k) (x_coords xy)) (f (ns k) (y_coords xy)) ρ
        hfk_x hfk_y hρ
      rw [Real.norm_of_nonneg hJ.1]
      exact le_trans hJ.2 (min_le_of_left_le hfk_x.2)
    have h_ae_lim :
        ∀ᵐ xy ∂μ2n, Filter.Tendsto
          (fun k => borellJ (f (ns k) (x_coords xy)) (f (ns k) (y_coords xy)) ρ)
          Filter.atTop (nhds (borellJ (f₀ (x_coords xy)) (f₀ (y_coords xy)) ρ)) := by
      filter_upwards [hfx_ae, hfy_ae] with xy hx hy
      have h_cont :
          ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
            (f₀ (x_coords xy), f₀ (y_coords xy)) :=
        borellJ_continuousAt_Icc _ _ _ (hf₀_range (x_coords xy)) (hf₀_range (y_coords xy)) hρ
      have h_pair :
          Filter.Tendsto (fun k => (f (ns k) (x_coords xy), f (ns k) (y_coords xy))) Filter.atTop
            (nhds (f₀ (x_coords xy), f₀ (y_coords xy))) :=
        Filter.Tendsto.prodMk_nhds hx hy
      exact h_cont.tendsto.comp h_pair
    have h_tendsto_integral :
        Filter.Tendsto (fun k =>
            ∫ xy, borellJ (f (ns k) (x_coords xy)) (f (ns k) (y_coords xy)) ρ ∂μ2n)
          Filter.atTop
          (nhds (∫ xy, borellJ (f₀ (x_coords xy)) (f₀ (y_coords xy)) ρ ∂μ2n)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ => (1 : ℝ)) h_meas h_bound_int h_bound h_ae_lim
    simpa [gaussianNoiseStabilityJ', μ2n, x_coords, y_coords] using h_tendsto_integral

  have h_mean_lim :
      Filter.Tendsto (fun k => gaussianMean n (f (ns k))) Filter.atTop
        (nhds (gaussianMean n f₀)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h_le : ∀ k,
        ‖gaussianMean n (f (ns k)) - gaussianMean n f₀‖ ≤
          ∫ x, ‖f₀ x - f (ns k) x‖ ∂μn := by
      intro k
      have hf_int_nsk : MeasureTheory.Integrable (f (ns k)) μn := by
        refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
        · exact (hf_meas (ns k)).aestronglyMeasurable
        · filter_upwards with x
          have hx := hf_range (ns k) x
          simp only [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, hx.2⟩
      have hle := bobkov_gaussianMean_norm_sub_le_l1 (n := n) (f (ns k)) f₀
        hf_int_nsk hf₀_int
      simpa [norm_sub_rev] using hle
    have h_upper :
        Filter.Tendsto (fun k => ∫ x, ‖f₀ x - f (ns k) x‖ ∂μn) Filter.atTop (nhds 0) :=
      by simpa [Function.comp_def, norm_sub_rev] using (h_comp_l1.comp hns_mono.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ ?_
    · intro k; exact norm_nonneg _
    · intro k; exact h_le k

  have h_rhs_lim :
      Filter.Tendsto
        (fun k => borellJ (gaussianMean n (f (ns k))) (gaussianMean n (f (ns k))) ρ)
        Filter.atTop (nhds (borellJ (gaussianMean n f₀) (gaussianMean n f₀) ρ)) := by
    have hμ : 0 ≤ gaussianMean n f₀ ∧ gaussianMean n f₀ ≤ 1 :=
      bobkov_gaussianMean_mem_Icc_of_measurable_range01 (n := n) f₀ hf₀_meas hf₀_range
    have h_cont :
        ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ)
          (gaussianMean n f₀, gaussianMean n f₀) :=
      borellJ_continuousAt_Icc _ _ _ hμ hμ hρ
    have h_pair :
        Filter.Tendsto (fun k => (gaussianMean n (f (ns k)), gaussianMean n (f (ns k)))) Filter.atTop
          (nhds (gaussianMean n f₀, gaussianMean n f₀)) :=
      Filter.Tendsto.prodMk_nhds h_mean_lim h_mean_lim
    change Filter.Tendsto
      ((fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) ∘
        fun k => (gaussianMean n (f (ns k)), gaussianMean n (f (ns k))))
      Filter.atTop (nhds (borellJ (gaussianMean n f₀) (gaussianMean n f₀) ρ))
    exact h_cont.tendsto.comp h_pair

  refine le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim ?_
  filter_upwards with k
  exact h_ineq (ns k)

set_option maxHeartbeats 900000
/-- Borell's inequality for indicators: for measurable `A` and `0 < ρ < 1`, the noise stability
`gaussianNoiseStabilityJ' n ρ 1_A 1_A` is at most `borellJ (E 1_A) (E 1_A) ρ`.

Proof outline:
1. approximate `1_A` in `L¹` by continuous compactly supported functions `g k`, and clamp them
   into `[0,1]`;
2. replace these by smooth functions and rescale affinely into `[δ_k, 1-δ_k]`, `δ_k = 1/(k+4)`;
3. apply the smooth functional Borell inequality to each smoothed function;
4. pass to the limit with `noiseStability_le_borellJ_of_l1_approximation`. -/
lemma noiseStability_indicator_le_borellJ {n : ℕ} (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let ind_A := Set.indicator A (fun _ => (1 : ℝ))
    gaussianNoiseStabilityJ' n ρ ind_A ind_A ≤
    borellJ (gaussianMean n ind_A) (gaussianMean n ind_A) ρ := by
  intro ind_A
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  classical
  have : MeasureTheory.IsProbabilityMeasure μn := by
    -- `μn` is a product of probability measures.
    simpa [μn] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

  have hind_range : ∀ x, 0 ≤ ind_A x ∧ ind_A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [ind_A, hx]
  have hind_meas : Measurable ind_A := Measurable.indicator measurable_const hA
  have hind_int : MeasureTheory.Integrable ind_A μn := by
    refine MeasureTheory.Integrable.of_bound hind_meas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [ind_A, hx]

  -- L¹ approximation of `ind_A` by continuous, compactly supported functions.
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := eps_seq_pos

  have hg_exists :
      ∀ k, ∃ g : (Fin n → ℝ) → ℝ,
        HasCompactSupport g ∧
          (∫ x, ‖ind_A x - g x‖ ∂μn) ≤ ε k ∧
            Continuous g ∧ MeasureTheory.Integrable g μn := by
    intro k
    simpa using
      (hind_int.exists_hasCompactSupport_integral_sub_le (μ := μn) (hε_pos k))
  choose g hg_comp hg_L1 hg_cont hg_int using hg_exists

  -- Clamp into `[0,1]` while keeping compact support.
  let h : ℕ → (Fin n → ℝ) → ℝ := fun k x => clamp01 (g k x)
  have hh_cont : ∀ k, Continuous (h k) := by
    intro k
    exact (clamp01_lipschitz.continuous.comp (hg_cont k))
  have hh_comp : ∀ k, HasCompactSupport (h k) := by
    intro k
    exact hasCompactSupport_clamp01 (f := g k) (hg_comp k)
  have hh_range : ∀ k x, 0 ≤ h k x ∧ h k x ≤ 1 := by
    intro k x
    simpa [h] using clamp01_bounded (g k x)

  -- L¹ control is preserved by clamping, since `ind_A` already takes values in `[0,1]`.
  have hh_L1 : ∀ k, (∫ x, ‖ind_A x - h k x‖ ∂μn) ≤ ε k := by
    intro k
    -- Pointwise: `‖ind_A - clamp01(g)‖ ≤ ‖ind_A - g‖` by 1-Lipschitzness and
    -- `clamp01(ind_A) = ind_A`.
    have h_point : ∀ x, ‖ind_A x - h k x‖ ≤ ‖ind_A x - g k x‖ := by
      intro x
      have h_fix : clamp01 (ind_A x) = ind_A x := by
        have hx := hind_range x
        unfold clamp01
        -- `ind_A x ∈ [0,1]`, so `max 0 (min (ind_A x) 1) = ind_A x`.
        have hmin : min (ind_A x) 1 = ind_A x := by exact min_eq_left hx.2
        simp [hmin, max_eq_right hx.1]
      have h_lip := clamp01_lipschitz.dist_le_mul (ind_A x) (g k x)
      have h_lip' :
          ‖clamp01 (ind_A x) - clamp01 (g k x)‖ ≤ ‖ind_A x - g k x‖ := by
        simpa [dist_eq_norm, one_mul] using h_lip
      simpa [h, h_fix, norm_sub_rev] using h_lip'

    have h_int : MeasureTheory.Integrable (fun x => ‖ind_A x - g k x‖) μn := by
      exact (hind_int.sub (hg_int k)).norm
    have h_nonneg : 0 ≤ᶠ[ae μn] (fun x => ‖ind_A x - h k x‖) :=
      Filter.Eventually.of_forall (fun x => norm_nonneg _)
    have h_le_ae : (fun x => ‖ind_A x - h k x‖) ≤ᶠ[ae μn] (fun x => ‖ind_A x - g k x‖) :=
      Filter.Eventually.of_forall h_point
    have hmono := MeasureTheory.integral_mono_of_nonneg h_nonneg h_int h_le_ae
    exact le_trans hmono (hg_L1 k)

  -- Smooth approximation of `h k` with support control.
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 4)
  have hδ_pos : ∀ k, 0 < δ k := delta_seq_pos
  have hδ_half : ∀ k, δ k ≤ 1 / 2 := delta_seq_le_half
  let η : ℕ → ℝ := fun k => δ k / 2
  have hη_pos : ∀ k, 0 < η k := fun k => eta_pos_of_delta_pos (δ k) (hδ_pos k)

  have hs_exists :
      ∀ k, ∃ s : (Fin n → ℝ) → ℝ,
        ContDiff ℝ 3 s ∧
          (∀ x, dist (s x) (h k x) < η k) ∧
            Function.support s ⊆ Function.support (h k) := by
    intro k
    rcases (Continuous.exists_contDiff_approx (n := (3 : ℕ∞))
      (f_cont := hh_cont k) (ε := fun _ : (Fin n → ℝ) => η k)
      (ε_cont := continuous_const) (ε_pos := fun _ => hη_pos k)) with ⟨s, hs_cd, hs_dist, hs_supp⟩
    refine ⟨s, ?_, hs_dist, hs_supp⟩
    simpa using hs_cd
  choose s hs_cd hs_dist hs_supp using hs_exists

  have hs_comp : ∀ k, HasCompactSupport (s k) := by
    intro k
    exact (hh_comp k).mono (hs_supp k)

  -- Rescale to obtain a smooth function in `[δ_k, 1-δ_k]`.
  let a : ℕ → ℝ := fun k => (1 - 2 * δ k) / (1 + δ k)
  let b : ℕ → ℝ := fun k => δ k + a k * (δ k / 2)
  let f : ℕ → (Fin n → ℝ) → ℝ := fun k x => a k * s k x + b k

  have hf_range : ∀ k x, δ k ≤ f k x ∧ f k x ≤ 1 - δ k := by
    intro k x
    have hx0 : 0 ≤ h k x := (hh_range k x).1
    have hx1 : h k x ≤ 1 := (hh_range k x).2
    have hdist : dist (s k x) (h k x) < η k := hs_dist k x
    have habs : |s k x - h k x| < η k := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    have h_bounds := abs_lt.mp habs
    have hs_lower' : -(η k) < s k x - h k x := h_bounds.1
    have hs_upper' : s k x - h k x < η k := h_bounds.2
    have hs_lower : -(η k) ≤ s k x - h k x := le_of_lt hs_lower'
    have hs_upper : s k x - h k x ≤ η k := le_of_lt hs_upper'
    have hs_ge : -η k ≤ s k x := by linarith
    have hs_le : s k x ≤ 1 + η k := by linarith
    -- Use the affine bounds `s ∈ [-η, 1+η]` with `η = δ/2`.
    have hη_eq : η k = δ k / 2 := rfl
    have ha_nonneg : 0 ≤ a k := by
      have hδ_le : 2 * δ k ≤ 1 := by linarith [hδ_half k]
      have hnum : 0 ≤ 1 - 2 * δ k := by linarith
      have hden : 0 < 1 + δ k := one_plus_delta_pos' (δ k) (hδ_pos k)
      exact div_nonneg hnum (le_of_lt hden)
    constructor
    · -- lower bound
      have hs_ge' : -(δ k / 2) ≤ s k x := by simpa [hη_eq] using hs_ge
      have : δ k ≤ a k * s k x + b k := by
        -- `a*s + b ≥ a*(-δ/2) + (δ + a*(δ/2)) = δ`
        have := add_le_add_right (mul_le_mul_of_nonneg_left hs_ge' ha_nonneg) (b k)
        have hb : b k = δ k + a k * (δ k / 2) := rfl
        nlinarith [this]
      simpa [f] using this
    · -- upper bound
      have hs_le' : s k x ≤ 1 + δ k / 2 := by simpa [hη_eq] using hs_le
      have : a k * s k x + b k ≤ 1 - δ k := by
        have hmul := mul_le_mul_of_nonneg_left hs_le' ha_nonneg
        have hb : b k = δ k + a k * (δ k / 2) := rfl
        have ha1 : a k * (1 + δ k) = 1 - 2 * δ k := by
          have hden : (1 + δ k) ≠ 0 := ne_of_gt (one_plus_delta_pos' (δ k) (hδ_pos k))
          dsimp [a]
          field_simp [hden]
        -- `a*(1+δ/2) + b ≤ a*(1+δ) + δ = (1-2δ) + δ = 1-δ`
        nlinarith [hmul, ha1]
      simpa [f] using this

  have hf_range01 : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1 := by
    intro k x
    have h := hf_range k x
    refine ⟨le_trans (le_of_lt (hδ_pos k)) h.1, le_trans h.2 ?_⟩
    linarith [hδ_pos k]

  have hf_cont : ∀ k, Continuous (f k) := by
    intro k
    -- `f k` is an affine combination of a `C³` function.
    have h1 : Continuous (fun x => a k * s k x) := continuous_const.mul (hs_cd k).continuous
    have h2 : Continuous (fun x => a k * s k x + b k) := h1.add continuous_const
    simpa [f] using h2

  have hf_meas : ∀ k, Measurable (f k) := fun k => (hf_cont k).measurable

  have hf_smooth : ∀ k, ContDiff ℝ 3 (f k) := by
    intro k
    have hs : ContDiff ℝ 3 (s k) := hs_cd k
    have h1 : ContDiff ℝ 3 (fun x => a k * s k x) := (contDiff_const.mul hs)
    have h2 : ContDiff ℝ 3 (fun x => a k * s k x + b k) := h1.add contDiff_const
    simpa [f] using h2

  -- uniform bounds on the first three derivatives of each `f k`
  have hf_deriv_bounds :
      ∀ k, ∃ M1 M2 M3 : ℝ,
        (∀ i y, ‖gradient' (f k) y i‖ ≤ M1) ∧
        (∀ i j y, ‖gradient' (fun x => gradient' (f k) x i) y j‖ ≤ M2) ∧
        (∀ i j k' y,
          ‖gradient' (fun x => gradient' (fun x => gradient' (f k) x i) x j) y k'‖ ≤ M3) := by
    intro k
    simpa [f] using
      (contDiff3_affine_compactSupport_deriv_bounds (n := n) (s := s k)
        (a := a k) (b := b k) (hs_cd k) (hs_comp k))
  have hf_grad_growth :
      ∀ k, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' (f k) y i‖ ≤ C * (1 + ‖y‖ ^ m) := by
    intro k
    rcases hf_deriv_bounds k with ⟨M1, M2, M3, hM1, hM2, hM3⟩
    refine ⟨max M1 0 + 1, 0, max_add_one_pos_of_nonneg M1 (le_max_right _ _), le_rfl, ?_⟩
    intro i y
    have hmax : ‖gradient' (f k) y i‖ ≤ max M1 0 := (hM1 i y).trans (le_max_left _ _)
    have hy : (1 + ‖y‖ ^ (0 : ℝ)) = 2 := by simp [Real.rpow_zero, one_add_one_eq_two]
    exact hmax.trans (max_le_mul_two M1 (le_max_right _ _) y hy)

  have hf_hess_growth :
      ∀ k, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (fun x => gradient' (f k) x i) y j‖ ≤ C * (1 + ‖y‖ ^ m) := by
    intro k
    rcases hf_deriv_bounds k with ⟨M1, M2, M3, hM1, hM2, hM3⟩
    refine ⟨max M2 0 + 1, 0, max_add_one_pos_of_nonneg M2 (le_max_right _ _), le_rfl, ?_⟩
    intro i j y
    have hmax : ‖gradient' (fun x => gradient' (f k) x i) y j‖ ≤ max M2 0 :=
      (hM2 i j y).trans (le_max_left _ _)
    have hy : (1 + ‖y‖ ^ (0 : ℝ)) = 2 := by simp [Real.rpow_zero, one_add_one_eq_two]
    exact hmax.trans (max_le_mul_two M2 (le_max_right _ _) y hy)

  have hf_third_growth :
      ∀ k, ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k' y,
          ‖gradient' (fun x => gradient' (fun x => gradient' (f k) x i) x j) y k'‖ ≤
            C * (1 + ‖y‖ ^ m) := by
    intro k
    rcases hf_deriv_bounds k with ⟨M1, M2, M3, hM1, hM2, hM3⟩
    refine ⟨max M3 0 + 1, 0, max_add_one_pos_of_nonneg M3 (le_max_right _ _), le_rfl, ?_⟩
    intro i j k' y
    have hmax :
        ‖gradient' (fun x => gradient' (fun x => gradient' (f k) x i) x j) y k'‖ ≤ max M3 0 :=
      (hM3 i j k' y).trans (le_max_left _ _)
    have hy : (1 + ‖y‖ ^ (0 : ℝ)) = 2 := by simp [Real.rpow_zero, one_add_one_eq_two]
    exact hmax.trans (max_le_mul_two M3 (le_max_right _ _) y hy)

  -- the smooth functional Borell inequality for each `f k`, with parameter `δ k`
  have hk_ineq :
      ∀ k, gaussianNoiseStabilityJ' n ρ (f k) (f k) ≤ borellJ (gaussianMean n (f k)) (gaussianMean n (f k)) ρ := by
    intro k
    have hkδ_pos : 0 < δ k := hδ_pos k
    have hkδ_half : δ k ≤ 1 / 2 := hδ_half k
    have hk_range : ∀ x, δ k ≤ f k x ∧ f k x ≤ 1 - δ k := hf_range k
    have hk_meas : Measurable (f k) := hf_meas k
    have hk_cont : Continuous (f k) := hf_cont k
    have hk_smooth : ContDiff ℝ 3 (f k) := hf_smooth k
    have hk_grad := hf_grad_growth k
    have hk_hess := hf_hess_growth k
    have hk_third := hf_third_growth k
    -- The mean lies in `(0,1)` since `f k ∈ [δ, 1-δ]` and `δ>0`.
    have hk_mean : 0 < gaussianMean n (f k) ∧ gaussianMean n (f k) < 1 := by
      have h_int : MeasureTheory.Integrable (f k) μn := by
        refine MeasureTheory.Integrable.of_bound (hk_meas.aestronglyMeasurable) 1 ?_
        filter_upwards with x
        have := hf_range01 k x
        simpa [Real.norm_eq_abs] using norm_01_abs_le _ this.1 this.2
      have hlower : δ k ≤ gaussianMean n (f k) := by
        have hmono : ∫ x, (δ k : ℝ) ∂μn ≤ ∫ x, f k x ∂μn := by
          have hδ_int : MeasureTheory.Integrable (fun _ : (Fin n → ℝ) => (δ k : ℝ)) μn :=
            MeasureTheory.integrable_const (δ k)
          have hδ_le : (fun x => (δ k : ℝ)) ≤ᶠ[ae μn] (f k) :=
            Filter.Eventually.of_forall (fun x => (hk_range x).1)
          have hδ_nonneg : 0 ≤ᶠ[ae μn] (fun x => (δ k : ℝ)) :=
            Filter.Eventually.of_forall (fun _ => le_of_lt hkδ_pos)
          have := MeasureTheory.integral_mono_of_nonneg hδ_nonneg h_int hδ_le
          simpa using this
        change δ k ≤ ∫ x, f k x ∂μn
        simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
      have hupper : gaussianMean n (f k) ≤ 1 - δ k := by
        have hmono : ∫ x, f k x ∂μn ≤ ∫ x, (1 - δ k : ℝ) ∂μn := by
          have hconst_int : MeasureTheory.Integrable (fun _ : (Fin n → ℝ) => (1 - δ k : ℝ)) μn :=
            MeasureTheory.integrable_const (1 - δ k)
          exact MeasureTheory.integral_mono h_int hconst_int (fun x => (hk_range x).2)
        change ∫ x, f k x ∂μn ≤ 1 - δ k
        simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
      refine ⟨lt_of_lt_of_le hkδ_pos hlower, lt_of_le_of_lt hupper ?_⟩
      linarith [hkδ_pos]

    exact noiseStability_truncated_le_borellJ (n := n) (f := f k) (δ := δ k)
      hkδ_pos hkδ_half hk_range hk_meas hk_smooth hk_cont hk_grad hk_hess hk_third ρ hρ hk_mean

  -- A uniform bound: `f k` stays within `O(δ k)` of `h k`.
  have hf_h_bound : ∀ k x, ‖f k x - h k x‖ ≤ 5 * δ k := by
    intro k x
    have hx := hh_range k x
    have hs_norm : ‖s k x - h k x‖ ≤ δ k / 2 := by
      have hs : dist (s k x) (h k x) < η k := hs_dist k x
      have hs' : dist (s k x) (h k x) ≤ η k := le_of_lt hs
      simpa [η, dist_eq_norm] using hs'
    have habs_a : |a k| ≤ 1 := by
      simpa [a] using abs_a_expr_le_one (δ k) (hδ_pos k) (hδ_half k)
    have hh_abs : |h k x| ≤ 1 := by
      have : |h k x| = h k x := abs_of_nonneg hx.1
      simpa [this] using hx.2
    have habs_a1 : |a k - 1| ≤ 3 * δ k := by
      simpa [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        abs_a_expr_sub_one_le_three_delta (δ k) (hδ_pos k)
    have hb_abs : |b k| ≤ (3 / 2) * δ k := by
      simpa [a, b] using abs_b_expr_le_three_half_delta (δ k) (hδ_pos k) (hδ_half k)
    -- expand `f k x - h k x` and use the triangle inequality
    have hdecomp :
        f k x - h k x = a k * (s k x - h k x) + (a k - 1) * h k x + b k := by
      simp [f]
      ring
    have htri :
        ‖f k x - h k x‖ ≤
          ‖a k * (s k x - h k x)‖ + ‖(a k - 1) * h k x‖ + ‖b k‖ := by
      calc
        ‖f k x - h k x‖ = ‖a k * (s k x - h k x) + ((a k - 1) * h k x + b k)‖ := by
            simp [hdecomp, add_assoc]
        _ ≤ ‖a k * (s k x - h k x)‖ + ‖(a k - 1) * h k x + b k‖ := norm_add_le _ _
        _ ≤ ‖a k * (s k x - h k x)‖ + (‖(a k - 1) * h k x‖ + ‖b k‖) := by
            gcongr
            exact norm_add_le _ _
        _ = ‖a k * (s k x - h k x)‖ + ‖(a k - 1) * h k x‖ + ‖b k‖ := by ring
    have hterm1 : ‖a k * (s k x - h k x)‖ ≤ (δ k) / 2 := by
      have : ‖a k * (s k x - h k x)‖ = |a k| * ‖s k x - h k x‖ := by
        simp [Real.norm_eq_abs]
      -- Use `|a k| ≤ 1` and `‖s-h‖ ≤ δ/2`.
      have hmul : |a k| * ‖s k x - h k x‖ ≤ 1 * (δ k / 2) := by
        have hnorm : 0 ≤ ‖s k x - h k x‖ := norm_nonneg _
        exact mul_le_mul habs_a hs_norm hnorm (by norm_num)
      simpa [this] using hmul
    have hterm2 : ‖(a k - 1) * h k x‖ ≤ 3 * δ k := by
      have : ‖(a k - 1) * h k x‖ = |a k - 1| * |h k x| := by
        simp [Real.norm_eq_abs]
      have hmul : |a k - 1| * |h k x| ≤ (3 * δ k) * 1 := by
        have hh0 : 0 ≤ |h k x| := abs_nonneg _
        have hδ0 : 0 ≤ 3 * δ k := by
          have : 0 ≤ δ k := le_of_lt (hδ_pos k)
          nlinarith
        simpa [mul_one] using (mul_le_mul habs_a1 hh_abs hh0 hδ0)
      simpa [this] using hmul
    have hterm3 : ‖b k‖ ≤ (3 / 2) * δ k := by
      simpa [Real.norm_eq_abs] using hb_abs
    have hsum : ‖a k * (s k x - h k x)‖ + ‖(a k - 1) * h k x‖ + ‖b k‖ ≤ 5 * δ k := by
      calc
        ‖a k * (s k x - h k x)‖ + ‖(a k - 1) * h k x‖ + ‖b k‖
            ≤ (δ k / 2) + (3 * δ k) + ((3 / 2) * δ k) := by gcongr
        _ = 5 * δ k := by ring
    exact le_trans htri hsum

  -- L¹ convergence of `f k` to `ind_A` under the Gaussian product measure.
  have hf_L1 : ∀ k, (∫ x, ‖ind_A x - f k x‖ ∂μn) ≤ ε k + 5 * δ k := by
    intro k
    have h_point : ∀ x, ‖ind_A x - f k x‖ ≤ ‖ind_A x - h k x‖ + ‖h k x - f k x‖ := by
      intro x
      calc ‖ind_A x - f k x‖ = ‖(ind_A x - h k x) + (h k x - f k x)‖ := by ring_nf
        _ ≤ ‖ind_A x - h k x‖ + ‖h k x - f k x‖ := norm_add_le _ _
    have h_le :
        (fun x => ‖ind_A x - f k x‖) ≤ᶠ[ae μn] (fun x => ‖ind_A x - h k x‖ + ‖h k x - f k x‖) :=
      Filter.Eventually.of_forall h_point
    have h_nonneg :
        0 ≤ᶠ[ae μn] (fun x => ‖ind_A x - h k x‖ + ‖h k x - f k x‖) :=
      Filter.Eventually.of_forall (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hh_int : MeasureTheory.Integrable (fun x => h k x) μn := by
      refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
      · exact (hh_cont k).measurable.aestronglyMeasurable
      · filter_upwards with x
        have hx := hh_range k x
        simp only [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, hx.2⟩
    have hf_int_k : MeasureTheory.Integrable (fun x => f k x) μn := by
      refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
      · exact (hf_meas k).aestronglyMeasurable
      · filter_upwards with x
        have hx := hf_range01 k x
        simp only [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, hx.2⟩
    have h_int : MeasureTheory.Integrable (fun x => ‖ind_A x - h k x‖ + ‖h k x - f k x‖) μn :=
      (hind_int.sub hh_int).norm.add (hh_int.sub hf_int_k).norm
    have h_nonneg_small : 0 ≤ᶠ[ae μn] (fun x => ‖ind_A x - f k x‖) :=
      Filter.Eventually.of_forall (fun _ => norm_nonneg _)
    have hmono := MeasureTheory.integral_mono_of_nonneg h_nonneg_small h_int h_le
    -- Split the integral and bound each part.
    have hsplit :
        (∫ x, ‖ind_A x - f k x‖ ∂μn) ≤
          (∫ x, ‖ind_A x - h k x‖ ∂μn) + (∫ x, ‖h k x - f k x‖ ∂μn) := by
      have hsum_le : (∫ x, ‖ind_A x - f k x‖ ∂μn) ≤
          ∫ x, (‖ind_A x - h k x‖ + ‖h k x - f k x‖) ∂μn := hmono
      calc (∫ x, ‖ind_A x - f k x‖ ∂μn)
          ≤ ∫ x, (‖ind_A x - h k x‖ + ‖h k x - f k x‖) ∂μn := hsum_le
        _ = (∫ x, ‖ind_A x - h k x‖ ∂μn) + (∫ x, ‖h k x - f k x‖ ∂μn) := by
          exact MeasureTheory.integral_add (hind_int.sub hh_int).norm (hh_int.sub hf_int_k).norm
    have h_second :
        (∫ x, ‖h k x - f k x‖ ∂μn) ≤ 5 * δ k := by
      have hhf_int : MeasureTheory.Integrable (fun x => h k x - f k x) μn := hh_int.sub hf_int_k
      exact bobkov_integral_norm_le_const_of_forall μn hhf_int
        (fun x => by simpa [norm_sub_rev] using hf_h_bound k x)
    calc
      (∫ x, ‖ind_A x - f k x‖ ∂μn)
          ≤ (∫ x, ‖ind_A x - h k x‖ ∂μn) + (∫ x, ‖h k x - f k x‖ ∂μn) := hsplit
      _ ≤ ε k + (5 * δ k) := by
        have h1 : (∫ x, ‖ind_A x - h k x‖ ∂μn) ≤ ε k := hh_L1 k
        have h2 : (∫ x, ‖h k x - f k x‖ ∂μn) ≤ 5 * δ k := h_second
        linarith
      _ = ε k + 5 * δ k := by ring

  -- Show `∫ ‖f k - ind_A‖ → 0`.
  have hf_L1_tendsto : Filter.Tendsto (fun k => ∫ x, ‖ind_A x - f k x‖ ∂μn) Filter.atTop (nhds 0) := by
    have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      -- `δ k ≤ ε k` and `ε k → 0`.
      have hδ_le : ∀ k, δ k ≤ ε k := by
        intro k
        simpa [δ, ε, add_comm, add_left_comm, add_assoc] using delta_seq_le_eps_seq k
      have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hε_tendsto ?_ ?_
      · intro k; exact le_of_lt (hδ_pos k)
      · intro k; exact hδ_le k
    have h_upper_tendsto :
        Filter.Tendsto (fun k => ε k + 5 * δ k) Filter.atTop (nhds 0) := by
      simpa using hε_tendsto.add (tendsto_const_nhds.mul hδ_tendsto)
    have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h_upper_tendsto ?_ ?_
    · intro k; exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _
    · intro k; exact (hf_L1 k)

  exact noiseStability_le_borellJ_of_l1_approximation
    (f₀ := ind_A) (f := f) ρ hρ hind_meas hind_range hf_meas hf_range01
    (by simpa [μn, norm_sub_rev] using hf_L1_tendsto) hk_ineq

/-- **Borell's inequality for sets.** For measurable `A ⊆ ℝⁿ` and `0 < ρ < 1`, the probability
that two `ρ`-correlated standard Gaussians both lie in `A` is at most `borellJ (γₙ A) (γₙ A) ρ`:

  `P_ρ(X ∈ A, Y ∈ A) ≤ borellJ(γₙ(A), γₙ(A), ρ)`.

The bound is attained by half-spaces. The proof writes `P(X ∈ A, Y ∈ A)` as the noise stability
`gaussianNoiseStabilityJ'` of `1_A`, using the values of `borellJ` at the corners of `[0,1]²`,
and applies `noiseStability_indicator_le_borellJ`. -/
lemma set_noise_stability_le_borellJ {n : ℕ} (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let μ2n := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    (μ2n {xy | x_coords xy ∈ A ∧ y_coords xy ∈ A}).toReal ≤
    borellJ (μn.real A) (μn.real A) ρ := by
  intro μn μ2n x_coords y_coords
  let ind_A : (Fin n → ℝ) → ℝ := Set.indicator A (fun _ => (1 : ℝ))

  -- Step 1: at the corners of `[0,1]²`, `borellJ(1_A(X), 1_A(Y), ρ) = 1_{X ∈ A ∧ Y ∈ A}`
  have h_indicator_borellJ : ∀ xy : Fin n → ℝ × ℝ,
      borellJ (ind_A (x_coords xy)) (ind_A (y_coords xy)) ρ =
      if (x_coords xy ∈ A ∧ y_coords xy ∈ A) then 1 else 0 := by
    intro xy
    by_cases hx : x_coords xy ∈ A <;> by_cases hy : y_coords xy ∈ A
    · -- X ∈ A, Y ∈ A: ind_A = 1 for both, borellJ(1,1,ρ) = 1
      simp only [ind_A, Set.indicator, hx, hy, ↓reduceIte, and_self]
      simp only [borellJ, le_refl, and_self, ↓reduceIte]
      simp_all
    · -- X ∈ A, Y ∉ A: ind_A(X) = 1, ind_A(Y) = 0, borellJ(1,0,ρ) = 0
      simp only [ind_A, Set.indicator, hx, hy, ↓reduceIte, and_false]
      simp only [borellJ, le_refl, or_true, ↓reduceIte]
    · -- X ∉ A, Y ∈ A: ind_A(X) = 0, ind_A(Y) = 1, borellJ(0,1,ρ) = 0
      simp only [ind_A, Set.indicator, hx, hy, ↓reduceIte, false_and]
      simp only [borellJ, le_refl, true_or, ↓reduceIte]
    · -- X ∉ A, Y ∉ A: ind_A = 0 for both, borellJ(0,0,ρ) = 0
      simp only [ind_A, Set.indicator, hx, hy, ↓reduceIte, false_and]
      simp only [borellJ, le_refl, true_or, ↓reduceIte]

  -- Step 2: write the left side as an integral
  have h_lhs_eq_integral :
      (μ2n {xy | x_coords xy ∈ A ∧ y_coords xy ∈ A}).toReal =
      ∫ xy, (if (x_coords xy ∈ A ∧ y_coords xy ∈ A) then (1 : ℝ) else 0) ∂μ2n := by
    have h_meas : MeasurableSet {xy : Fin n → ℝ × ℝ | x_coords xy ∈ A ∧ y_coords xy ∈ A} := by
      have heq : {xy : Fin n → ℝ × ℝ | x_coords xy ∈ A ∧ y_coords xy ∈ A} =
          x_coords ⁻¹' A ∩ y_coords ⁻¹' A := by
        ext xy
        rfl
      rw [heq]
      apply MeasurableSet.inter
      · exact hA.preimage (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
      · exact hA.preimage (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
    have h_eq : ∀ xy, (if (x_coords xy ∈ A ∧ y_coords xy ∈ A) then (1 : ℝ) else 0) =
        Set.indicator {xy | x_coords xy ∈ A ∧ y_coords xy ∈ A} 1 xy := by
      intro xy; simp [Set.indicator, Set.mem_ofPred_eq]
    simp_rw [h_eq]
    -- `∫ 1_s dμ = μ.real s = (μ s).toReal`
    rw [MeasureTheory.integral_indicator_one h_meas, MeasureTheory.Measure.real]

  rw [h_lhs_eq_integral]

  -- Step 3: by `h_indicator_borellJ`, the left side is
  -- `∫ borellJ(ind_A(X), ind_A(Y), ρ) dμ = gaussianNoiseStabilityJ' n ρ ind_A ind_A`.
  have h_eq_stability : ∫ xy, (if (x_coords xy ∈ A ∧ y_coords xy ∈ A) then (1 : ℝ) else 0) ∂μ2n =
      gaussianNoiseStabilityJ' n ρ ind_A ind_A := by
    unfold gaussianNoiseStabilityJ'
    apply MeasureTheory.integral_congr_ae
    refine ae_of_all μ2n ?_
    intro xy
    show (if x_coords xy ∈ A ∧ y_coords xy ∈ A then (1 : ℝ) else 0) =
         borellJ (ind_A (fun i => (xy i).1)) (ind_A (fun i => (xy i).2)) ρ
    have hx_eq : (fun i => (xy i).1) = x_coords xy := rfl
    have hy_eq : (fun i => (xy i).2) = y_coords xy := rfl
    rw [hx_eq, hy_eq]
    exact (h_indicator_borellJ xy).symm

  rw [h_eq_stability]

  -- Step 4: the mean of the indicator is μ(A)
  have h_mean_eq : gaussianMean n ind_A = μn.real A := by
    unfold gaussianMean ind_A
    exact MeasureTheory.integral_indicator_one hA

  -- Step 5: bound the stability of the indicator by `noiseStability_indicator_le_borellJ`
  calc gaussianNoiseStabilityJ' n ρ ind_A ind_A
      ≤ borellJ (gaussianMean n ind_A) (gaussianMean n ind_A) ρ := by
        exact noiseStability_indicator_le_borellJ A hA ρ hρ
    _ = borellJ (μn.real A) (μn.real A) ρ := by rw [h_mean_eq]

/-- Bound on the complement of a thickening by the noise stability of the complement.

For measurable `A`, `s > 0` and every `R > 0` there is `ρ₀ ∈ (0,1)` such that for all
`ρ ∈ (ρ₀, 1)`, with `p = γₙ{w : ‖w‖ < (s/2)/√(1-ρ²)} > 0` and `(X, Y)` `ρ`-correlated standard
Gaussians on `ℝⁿ`,

  `γₙ((A_s)ᶜ) ≤ γₙ{‖x‖ > R} + P(X ∈ Aᶜ, Y ∈ Aᶜ) / p`,

where `A_s = Metric.thickening s A`. The idea: if `X ∉ A_s` then `dist(X, A) ≥ s`, so
`‖Y - X‖ < s` forces `Y ∉ A`. Since `Y - X = -(1-ρ)X + √(1-ρ²)W` has a drift depending on `X`,
the argument restricts to `‖X‖ ≤ R` and takes `ρ` close to `1` so that the drift is at most
`s/2`. -/
lemma thickening_from_noise_stability {n : ℕ} (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (s : ℝ) (hs : 0 < s) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∀ R : ℝ, 0 < R →
      ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 < 1 ∧
        ∀ ρ : ℝ, ρ0 < ρ ∧ ρ < 1 →
          let μ2n := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
          let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
          let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
          let p : ℝ :=
            ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              {w : Fin n → ℝ | ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2)}).toReal
          0 < p ∧
            μn.real (Metric.thickening s A)ᶜ ≤
              μn.real {x : Fin n → ℝ | R < ‖x‖} +
                (μ2n {xy | x_coords xy ∈ Aᶜ ∧ y_coords xy ∈ Aᶜ}).toReal / p := by
  /-
  Proof.
  1. Fix `R > 0` and take `ρ` close enough to `1` that `(1-ρ) * R ≤ s/2`.
     Then for all `x` with `‖x‖ ≤ R`, the drift term in `Y - X = -(1-ρ)X + √(1-ρ²)W`
     has norm `≤ s/2`.

  2. For such `x`, `P(‖Y - X‖ < s | X = x)` is at least `P(‖W‖ < (s/2) / √(1-ρ²)) = p`.

  3. If `X ∉ thickening s A` and `‖Y-X‖ < s`, then `Y ∈ Aᶜ`. Therefore
       `{X ∉ thickening s A} ⊆ {‖X‖ > R} ∪ {‖X‖ ≤ R, X ∉ thickening s A}`, and the second
     event, intersected with `‖W‖ < (s/2)/√(1-ρ²)`, lies in `{X ∈ Aᶜ ∧ Y ∈ Aᶜ}`.

  4. Taking probabilities (with `X` and `W` independent) gives the inequality.

  In the isoperimetric proof this is combined with `set_noise_stability_le_borellJ` applied to
  `Aᶜ` and with the half-space computations (`gaussianPi_map_linearFunctional`,
  `open_halfspace_measure`), sending `R → ∞` and `ρ → 1`.
  -/
  intro μn R hR
  -- Choose `ρ₀ = max(1/2, 1 - s/(2R))`, so that `(1 - ρ) R ≤ s/2` for `ρ > ρ₀`.
  let ρ₀ : ℝ := max (1/2) (1 - s / (2 * R))
  use ρ₀
  constructor
  · -- 0 < ρ₀
    have h1 : (0 : ℝ) < 1 / 2 := by norm_num
    exact lt_max_of_lt_left h1
  constructor
  · -- ρ₀ < 1
    apply max_lt
    · norm_num
    · have h1 : 0 < s / (2 * R) := by positivity
      linarith
  intro ρ ⟨hρ_lo, hρ_hi⟩ μ2n x_coords y_coords p
  have hρ_half : (1 : ℝ) / 2 < ρ := lt_of_le_of_lt (le_max_left _ _) hρ_lo
  have hρ_pos : 0 < ρ := by linarith
  have hρ_sq_lt : ρ ^ 2 < 1 := rho_sq_lt_one_of_bounds ρ hρ_half hρ_hi
  have hρ_sq_pos : 0 < 1 - ρ ^ 2 := one_sub_rho_sq_pos ρ hρ_sq_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hρ_sq_pos
  -- The drift bound: (1 - ρ) * R ≤ s/2
  have hdrift : (1 - ρ) * R ≤ s / 2 := by
    have h1 : 1 - s / (2 * R) < ρ := lt_of_le_of_lt (le_max_right _ _) hρ_lo
    have h2 : 1 - ρ < s / (2 * R) := by linarith
    have h3 : (1 - ρ) * R < (s / (2 * R)) * R := by nlinarith
    have h4 : (s / (2 * R)) * R = s / 2 := by field_simp
    linarith [h3, h4]
  constructor
  · -- p > 0
    simp only [p]
    exact gaussianPi_real_ball_norm_lt_pos (n := n) (r := (s / 2) / Real.sqrt (1 - ρ ^ 2))
      (by positivity)
  ·
    -- The key geometric fact: if dist(x, A) ≥ s and ‖y - x‖ < s, then y ∈ Aᶜ.
    -- Proof: For any a ∈ A, dist(y, a) ≥ dist(x, a) - dist(y, x) > dist(x, A) - s ≥ 0.
    have hgeom : ∀ x y : Fin n → ℝ,
        Metric.infDist x A ≥ s → dist y x < s → y ∈ Aᶜ := by
      intro x y hxdist hydist
      rw [Set.mem_compl_iff]
      intro hy_in_A
      have : Metric.infDist x A ≤ dist x y := Metric.infDist_le_dist_of_mem hy_in_A
      have hdist_sym : dist x y = dist y x := dist_comm x y
      linarith [this, hdist_sym]
    -- (thickening s A)ᶜ ⊆ Aᶜ
    have hthick_sub : (Metric.thickening s A)ᶜ ⊆ Aᶜ := by
      intro x hx
      rw [Set.mem_compl_iff] at hx ⊢
      intro hxa
      apply hx
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hxa, by simp; exact hs⟩
    -- Drift: if ‖X‖ ≤ R and ‖W‖ < (s/2)/√(1-ρ²), then ‖Y - X‖ < s,
    -- where Y = ρX + √(1-ρ²)W coordinatewise.
    have hdrift_impl : ∀ (x w : Fin n → ℝ),
        ‖x‖ ≤ R → ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2) →
        let y := fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * w i
        ‖y - x‖ < s := by
      intro x w hx hw y
      -- y - x = (ρ - 1) * x + √(1-ρ²) * w coordinatewise
      have hy_sub : y - x = fun i => (ρ - 1) * x i + Real.sqrt (1 - ρ ^ 2) * w i := by
        ext i
        simp only [y, Pi.sub_apply]
        ring
      rw [hy_sub]
      -- triangle inequality: ‖(ρ-1)x + √(1-ρ²)w‖ ≤ |ρ-1|‖x‖ + √(1-ρ²)‖w‖
      have h1 : ‖fun i => (ρ - 1) * x i + Real.sqrt (1 - ρ ^ 2) * w i‖ ≤
          ‖fun i => (ρ - 1) * x i‖ + ‖fun i => Real.sqrt (1 - ρ ^ 2) * w i‖ :=
        norm_add_le _ _
      have h2 : ‖fun i => (ρ - 1) * x i‖ = |ρ - 1| * ‖x‖ := by
        have : (fun i => (ρ - 1) * x i) = (ρ - 1) • x := by ext i; simp [smul_eq_mul]
        rw [this, norm_smul, Real.norm_eq_abs]
      have h3 : ‖fun i => Real.sqrt (1 - ρ ^ 2) * w i‖ = Real.sqrt (1 - ρ ^ 2) * ‖w‖ := by
        have : (fun i => Real.sqrt (1 - ρ ^ 2) * w i) = Real.sqrt (1 - ρ ^ 2) • w := by
          ext i; simp [smul_eq_mul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
      have h4 : |ρ - 1| = 1 - ρ := by
        rw [abs_of_nonpos (by linarith : ρ - 1 ≤ 0)]
        ring
      calc ‖fun i => (ρ - 1) * x i + Real.sqrt (1 - ρ ^ 2) * w i‖
          ≤ |ρ - 1| * ‖x‖ + Real.sqrt (1 - ρ ^ 2) * ‖w‖ := by linarith [h1, h2, h3]
        _ = (1 - ρ) * ‖x‖ + Real.sqrt (1 - ρ ^ 2) * ‖w‖ := by rw [h4]
        _ ≤ (1 - ρ) * R + Real.sqrt (1 - ρ ^ 2) * ‖w‖ := by nlinarith [hρ_hi]
        _ < (1 - ρ) * R + Real.sqrt (1 - ρ ^ 2) * ((s / 2) / Real.sqrt (1 - ρ ^ 2)) := by nlinarith [hsqrt_pos]
        _ = (1 - ρ) * R + s / 2 := by field_simp
        _ ≤ s / 2 + s / 2 := by linarith [hdrift]
        _ = s := by ring
    -- For x ∈ {‖x‖ ≤ R} ∩ (thickening s A)ᶜ and ‖w‖ < (s/2)/√(1-ρ²), the pair (x, y) has
    -- - x ∈ Aᶜ (by hthick_sub)
    -- - y ∈ Aᶜ (by geometric fact + drift bound)
    have hset_incl : ∀ (x w : Fin n → ℝ),
        ‖x‖ ≤ R → x ∈ (Metric.thickening s A)ᶜ →
        ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2) →
        let y := fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * w i
        x ∈ Aᶜ ∧ y ∈ Aᶜ := by
      intro x w hxnorm hxthick hw y
      constructor
      · exact hthick_sub hxthick
      · by_cases hAne : A.Nonempty
        · -- A nonempty: the geometric fact and the drift bound
          have hdist : ‖y - x‖ < s := hdrift_impl x w hxnorm hw
          have hxdist : Metric.infDist x A ≥ s := by
            rw [Set.mem_compl_iff, Metric.mem_thickening_iff] at hxthick
            push Not at hxthick
            rw [ge_iff_le, Metric.le_infDist hAne]
            exact hxthick
          have hdist' : dist y x < s := by rwa [dist_eq_norm]
          exact hgeom x y hxdist hdist'
        · -- A empty: Aᶜ = univ
          simp only [Set.not_nonempty_iff_eq_empty] at hAne
          simp [hAne]
    -- The measure inequality, via the coupling (X, W) ↦ (X, ρX + √(1-ρ²)W)
    let B := {x : Fin n → ℝ | ‖x‖ ≤ R} ∩ (Metric.thickening s A)ᶜ
    let Ball := {w : Fin n → ℝ | ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2)}
    let S := {xy : Fin n → ℝ × ℝ | x_coords xy ∈ Aᶜ ∧ y_coords xy ∈ Aᶜ}

    have hp_eq : p = μn.real Ball := by
      simp only [p, Ball, MeasureTheory.Measure.real, μn]

    have hp_pos : 0 < p := by
      simp only [p]
      exact bobkov_gaussianPi_real_ball_norm_lt_pos (n := n) (r := (s / 2) / Real.sqrt (1 - ρ ^ 2))
        (by positivity)

    -- Split: (thickening s A)ᶜ ⊆ {‖x‖ > R} ∪ B
    have hsplit : (Metric.thickening s A)ᶜ ⊆ {x | R < ‖x‖} ∪ B := by
      simpa [B] using thickening_compl_split_subset (n := n) A s R

    have hB_meas : MeasurableSet B := by
      apply MeasurableSet.inter
      · exact measurableSet_le measurable_norm measurable_const
      · exact (Metric.isOpen_thickening.measurableSet).compl
    have hBall_meas : MeasurableSet Ball := by
      exact isOpen_lt continuous_norm continuous_const |>.measurableSet
    have hS_meas : MeasurableSet S := by
      have hx_meas : Measurable x_coords := Measurable.of_eval (fun i =>
            measurable_fst.comp (measurable_pi_apply i))
      have hy_meas : Measurable y_coords := Measurable.of_eval (fun i =>
            measurable_snd.comp (measurable_pi_apply i))
      simpa [S] using measurableSet_pair_coords_mem (n := n) (A := Aᶜ) hA.compl x_coords y_coords hx_meas hy_meas

    -- coupling representation of `μ2n`
    let γ := ProbabilityTheory.gaussianReal 0 1
    let baseμ := MeasureTheory.Measure.pi (fun _ : Fin n => γ.prod γ)

    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)

    let coupling_n : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
      fun zw => fun i => gaussianCoupling ρ (zw i)

    have hcoupling_n_meas : Measurable coupling_n := by
      refine Measurable.of_eval (fun i => ?_)
      exact (gaussianCoupling ρ).measurable.comp (measurable_pi_apply i)

    have hμ2n_eq : μ2n = baseμ.map coupling_n := by
      simp only [μ2n, baseμ, bivariateGaussian, γ, coupling_n]
      rw [MeasureTheory.Measure.pi_map_pi (fun _ => (gaussianCoupling ρ).measurable.aemeasurable)]

    -- baseμ = (μn.prod μn).map e.symm by measurePreserving_arrowProdEquivProdArrow
    have : ∀ i : Fin n, MeasureTheory.SigmaFinite γ := fun _ => inferInstance
    have hbaseμ_eq : baseμ = (μn.prod μn).map e.symm := by
      have hmp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ : Fin n => γ) (fun _ : Fin n => γ)
      symm
      calc (μn.prod μn).map e.symm
          = (baseμ.map e).map e.symm := by rw [hmp.map_eq]
        _ = baseμ.map (e.symm ∘ e) := by
            rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
        _ = baseμ.map id := by rw [MeasurableEquiv.symm_comp_self]
        _ = baseμ := MeasureTheory.Measure.map_id

    -- So μ2n = (μn.prod μn).map (coupling_n ∘ e.symm)
    have hμ2n_prod : μ2n = (μn.prod μn).map (coupling_n ∘ e.symm) := by
      rw [hμ2n_eq, hbaseμ_eq, MeasureTheory.Measure.map_map hcoupling_n_meas e.symm.measurable]

    -- By hset_incl, B × Ball ⊆ (coupling_n ∘ e.symm)⁻¹(S)
    have hBBall_subset : B ×ˢ Ball ⊆ (coupling_n ∘ e.symm) ⁻¹' S := by
      intro ⟨x, w⟩ ⟨hxB, hwBall⟩
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, S, coupling_n]
      -- coupling_n (e.symm (x, w)) i = gaussianCoupling ρ (x i, w i)
      --   = (x i, ρ * x i + sqrt(1-ρ²) * w i)
      have hcoupled : (fun i => gaussianCoupling ρ (e.symm (x, w) i)) =
          fun i => (x i, ρ * x i + Real.sqrt (1 - ρ^2) * w i) := by
        funext i
        have he_symm_i : e.symm (x, w) i = (x i, w i) := rfl
        rw [he_symm_i, gaussianCoupling_apply]
      rw [hcoupled]
      have hx_eq : x_coords (fun i => (x i, ρ * x i + Real.sqrt (1 - ρ^2) * w i)) = x := by
        ext i; simp [x_coords]
      have hy_eq : y_coords (fun i => (x i, ρ * x i + Real.sqrt (1 - ρ^2) * w i)) =
          fun i => ρ * x i + Real.sqrt (1 - ρ^2) * w i := by
        ext i; simp [y_coords]
      rw [hx_eq, hy_eq]
      have hxB_left : ‖x‖ ≤ R := hxB.1
      have hxB_right : x ∈ (Metric.thickening s A)ᶜ := hxB.2
      have hwBall_mem : ‖w‖ < (s / 2) / Real.sqrt (1 - ρ^2) := hwBall
      exact hset_incl x w hxB_left hxB_right hwBall_mem

    have hprod_le : (μn.prod μn) (B ×ˢ Ball) ≤ μ2n S := by
      rw [hμ2n_prod, MeasureTheory.Measure.map_apply (hcoupling_n_meas.comp e.symm.measurable) hS_meas]
      exact MeasureTheory.measure_mono hBBall_subset

    have hprod_eq : μn B * μn Ball = (μn.prod μn) (B ×ˢ Ball) := by
      exact (MeasureTheory.Measure.prod_prod B Ball).symm

    have hS_lt_top : μ2n S < ⊤ := MeasureTheory.measure_lt_top _ _

    have hreal_ineq : μn.real B * p ≤ (μ2n S).toReal := by
      rw [hp_eq, MeasureTheory.Measure.real, MeasureTheory.Measure.real]
      have h1 : (μn B).toReal * (μn Ball).toReal = (μn B * μn Ball).toReal := by
        rw [ENNReal.toReal_mul]
      rw [h1, hprod_eq]
      exact ENNReal.toReal_mono (ne_top_of_lt hS_lt_top) hprod_le

    have hR_set := {x : Fin n → ℝ | R < ‖x‖}

    have hB_bound : μn.real B ≤ (μ2n S).toReal / p := by
      have h1 : μn.real B * p ≤ (μ2n S).toReal := hreal_ineq
      exact (le_div_iff₀ hp_pos).mpr h1

    -- (thickening s A)ᶜ ⊆ {‖x‖ > R} ∪ B, so measure of LHS ≤ measure of RHS
    have hthick_le : μn (Metric.thickening s A)ᶜ ≤ μn ({x | R < ‖x‖} ∪ B) :=
      MeasureTheory.measure_mono hsplit

    have hunion_le : μn ({x | R < ‖x‖} ∪ B) ≤ μn {x | R < ‖x‖} + μn B :=
      MeasureTheory.measure_union_le _ _

    have hfin2 : μn ({x | R < ‖x‖} ∪ B) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have hfin3 : μn {x | R < ‖x‖} + μn B ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨MeasureTheory.measure_ne_top _ _, MeasureTheory.measure_ne_top _ _⟩

    calc μn.real (Metric.thickening s A)ᶜ
        = (μn (Metric.thickening s A)ᶜ).toReal := rfl
      _ ≤ (μn ({x | R < ‖x‖} ∪ B)).toReal := ENNReal.toReal_mono hfin2 hthick_le
      _ ≤ (μn {x | R < ‖x‖} + μn B).toReal := ENNReal.toReal_mono hfin3 hunion_le
      _ = (μn {x | R < ‖x‖}).toReal + (μn B).toReal := by
          rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)]
      _ = μn.real {x | R < ‖x‖} + μn.real B := rfl
      _ ≤ μn.real {x | R < ‖x‖} + (μ2n S).toReal / p := by linarith [hB_bound]




end Gaussian
