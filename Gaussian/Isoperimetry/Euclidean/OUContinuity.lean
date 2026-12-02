import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.Isoperimetry.L1IndicatorApprox
import Gaussian.Isoperimetry.L1SetTransfer
import Gaussian.Isoperimetry.HelperLemmas
import Gaussian.NoiseOp.Limits
open Finset

/-!
# Limits of the Euclidean Ornstein–Uhlenbeck semigroup at `t = 0` and `t = ∞`

The Ornstein–Uhlenbeck (OU) semigroup preserves absolute-value bounds, and for bounded measurable
`f` it converges to `f` in `L¹(γ)` as `t → 0⁺` (`ornsteinUhlenbeckEuc_tendsto_L1_at_zero`). For
bounded continuous `f` it converges in `L¹(γ)` to the mean `E[f]` as `t → ∞`
(`ornsteinUhlenbeck'_tendsto_mean_L1`, `ornsteinUhlenbeckEuc_tendsto_mean_L1`). The definition is
in `Gaussian.Isoperimetry.Euclidean.OU`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- The Gaussian mean of a function bounded by `M` is bounded by `M`:
`|E[f]| = |∫ f dγⁿ| ≤ ∫ |f| dγⁿ ≤ M`, since `γⁿ` is a probability measure. -/
lemma abs_gaussianMean_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y, |f y| ≤ M) : |gaussianMean n f| ≤ M := by
  unfold gaussianMean
  exact abs_integral_le_of_bound hM hf

/-- The Ornstein–Uhlenbeck semigroup preserves absolute value bounds.
Since `P_t f(x) = ∫ f(ρx + σz) dγⁿ(z)` is an integral over a probability measure,
if `|f| ≤ M` everywhere, then `|P_t f| ≤ M`. -/
lemma abs_ornsteinUhlenbeck'_le {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) :
    |ornsteinUhlenbeck' n t f x| ≤ M := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  exact abs_integral_le_of_bound hM (fun z => hf _)

/-- For bounded measurable `f` on `GaussianSpaceEuc n`, `P_t f → f` in `L¹(γ)` as `t → 0⁺`. -/
lemma ornsteinUhlenbeckEuc_tendsto_L1_at_zero {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    Filter.Tendsto (fun t : ℝ => ∫ x, ‖ornsteinUhlenbeckEuc n t f x - f x‖ ∂gaussianMeasureEuc n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (euclideanToCoord n y)
  have hg_meas : Measurable g := hf_meas.comp (euclideanToCoord n).measurable
  have hg_bdd : ∃ M, ∀ x, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact ⟨M, fun x => hM (euclideanToCoord n x)⟩
  have h_eq : ∀ t, ∫ x, ‖ornsteinUhlenbeckEuc n t f x - f x‖ ∂gaussianMeasureEuc n =
      ∫ y, ‖ornsteinUhlenbeck' n t g y - g y‖ ∂coordinateGaussian n := by
    intro t
    rw [gaussianMeasureEuc_eq_map]
    simp only [MeasureTheory.integral_map_equiv (euclideanToCoord n), ornsteinUhlenbeckEuc, g]
    rfl
  simp only [h_eq]
  exact ornsteinUhlenbeck'_tendsto_L1_at_zero g hg_meas hg_bdd

/-- Ergodicity of the OU semigroup: for bounded, continuous, measurable `f`, `P_t f → E[f]` in
`L¹(γⁿ)` as `t → ∞`. This follows from pointwise convergence (`ornsteinUhlenbeck'_tendsto_mean`)
and dominated convergence. -/
lemma ornsteinUhlenbeck'_tendsto_mean_L1 {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_bounded : ∃ M : ℝ, ∀ y, |f y| ≤ M)
    (hf_cont : Continuous f) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Filter.Tendsto (fun t => ∫ x, |ornsteinUhlenbeck' n t f x - gaussianMean n f| ∂μn)
      Filter.atTop (nhds 0) := by
  intro μn
  obtain ⟨M, hM⟩ := hf_bounded
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hf_int : MeasureTheory.Integrable f μn := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    refine MeasureTheory.HasFiniteIntegral.of_bounded (C := M) ?_
    filter_upwards with x using hM x
  have h_ptwise : ∀ x, Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f x)
      Filter.atTop (nhds (gaussianMean n f)) := by
    intro x
    exact ornsteinUhlenbeck'_tendsto_mean f x hf_int hf_meas ⟨M, hM⟩ hf_cont
  have h_ptwise_zero : ∀ x, Filter.Tendsto (fun t => |ornsteinUhlenbeck' n t f x - gaussianMean n f|)
      Filter.atTop (nhds 0) := by
    intro x
    have hsub : Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f x - gaussianMean n f)
        Filter.atTop (nhds (gaussianMean n f - gaussianMean n f)) :=
      (h_ptwise x).sub tendsto_const_nhds
    simp only [sub_self] at hsub
    have hcomp := (continuous_abs.tendsto 0).comp hsub
    simp only [abs_zero, Function.comp_def] at hcomp
    exact hcomp
  have hOU_bound : ∀ t x, |ornsteinUhlenbeck' n t f x| ≤ M := by
    intro t x
    exact abs_ornsteinUhlenbeck'_le hM' hM
  have hMean_bound : |gaussianMean n f| ≤ M := abs_gaussianMean_le hM' hM
  have h_bound : ∀ t x, |ornsteinUhlenbeck' n t f x - gaussianMean n f| ≤ 2 * M := by
    intro t x
    calc |ornsteinUhlenbeck' n t f x - gaussianMean n f|
        ≤ |ornsteinUhlenbeck' n t f x| + |gaussianMean n f| := abs_sub _ _
      _ ≤ M + M := add_le_add (hOU_bound t x) hMean_bound
      _ = 2 * M := by ring
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t x => |ornsteinUhlenbeck' n t f x - gaussianMean n f|
  have hF_meas : ∀ t, Measurable (F t) := by
    intro t
    have hsub : Measurable (fun x : Fin n → ℝ =>
        ornsteinUhlenbeck' n t f x - gaussianMean n f) := by
      apply Measurable.sub
      · change Measurable (gaussianNoiseOp n (Real.exp (-t)) f)
        exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf_meas).measurable
      · exact measurable_const
    simpa only [F, Real.norm_eq_abs] using hsub.norm
  have hF_aemeas : ∀ᶠ t in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F t) μn := by
    apply Filter.Eventually.of_forall
    intro t
    exact (hF_meas t).aestronglyMeasurable
  have hF_bound : ∃ C, ∀ᶠ t in Filter.atTop, ∀ᵐ x ∂μn, ‖F t x‖ ≤ C := by
    use 2 * M
    apply Filter.Eventually.of_forall
    intro t
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_abs]
    exact h_bound t x
  have hF_lim : ∀ᵐ x ∂μn, Filter.Tendsto (fun t => F t x) Filter.atTop (nhds 0) := by
    apply Filter.Eventually.of_forall
    intro x
    exact h_ptwise_zero x
  have h_conv := MeasureTheory.tendsto_integral_filter_of_norm_le_const hF_aemeas hF_bound hF_lim
  simp only [MeasureTheory.integral_zero] at h_conv
  exact h_conv

/-- Ergodicity on `GaussianSpaceEuc`: for bounded, continuous, measurable `f`, `P_t f → E[f]` in
`L¹(γ)` as `t → ∞`. -/
lemma ornsteinUhlenbeckEuc_tendsto_mean_L1 {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_meas : Measurable f)
    (hf_bounded : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hf_cont : Continuous f) :
    Filter.Tendsto (fun t => ∫ x, |ornsteinUhlenbeckEuc n t f x -
        ∫ y, f y ∂gaussianMeasureEuc n| ∂gaussianMeasureEuc n)
      Filter.atTop (nhds 0) := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (euclideanToCoord n y)
  have hg_meas : Measurable g := hf_meas.comp (euclideanToCoord n).measurable
  have hg_bounded : ∃ M : ℝ, ∀ y, |g y| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bounded
    exact ⟨M, fun y => hM (euclideanToCoord n y)⟩
  have he_cont : Continuous (euclideanToCoord n) := PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
  have hg_cont : Continuous g := hf_cont.comp he_cont
  have h_mean_eq : ∫ y, f y ∂gaussianMeasureEuc n = gaussianMean n g := by
    simp only [gaussianMeasureEuc_eq_map, MeasureTheory.integral_map_equiv (euclideanToCoord n),
      Gaussian.gaussianMean, _root_.gaussianMean, coordinateGaussian, g]
  have h_eq : ∀ t, ∫ x, |ornsteinUhlenbeckEuc n t f x -
        ∫ y, f y ∂gaussianMeasureEuc n| ∂gaussianMeasureEuc n =
      ∫ y, |ornsteinUhlenbeck' n t g y - gaussianMean n g| ∂coordinateGaussian n := by
    intro t
    simp only [gaussianMeasureEuc_eq_map, MeasureTheory.integral_map_equiv (euclideanToCoord n),
      ornsteinUhlenbeckEuc, g, gaussianMean]
    rfl
  simp only [h_eq]
  exact ornsteinUhlenbeck'_tendsto_mean_L1 g hg_meas hg_bounded hg_cont

end Gaussian
