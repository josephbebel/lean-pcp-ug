import Gaussian.OU.KernelDensity.Basic
import Gaussian.OU.KernelDensity.FirstDeriv
import Gaussian.OU.KernelDensity.SecondDerivContinuity
import Gaussian.OU.KernelDensity.SecondDerivNorms
import Gaussian.OU.KernelDensity.SecondDeriv
import Gaussian.OU.KernelDensity.ThirdCurriedNorm
import Gaussian.OU.KernelDensity.ThirdDeriv
import Gaussian.OU.KernelDensity.PolynomialBounds
import Gaussian.OU.KernelDensity.ThirdDerivBounds
import Gaussian.OU.KernelDensity.Domination
import Gaussian.OU.Smoothness.Basic
import Gaussian.OU.Smoothness.Higher
import Gaussian.OU.Smoothness.GradGrowth
import Gaussian.OU.Smoothness.HessGrowth
import Gaussian.OU.Smoothness.ThirdGrowth
import Gaussian.OU.Regularization.Growth
import Gaussian.Isoperimetry.L1IndicatorApprox
import Gaussian.Isoperimetry.L1SetTransfer

/-!
# `L¹` approximation by the regularization `P_t (ε + (1-2ε) f)`

For a measurable `f` with values in `[0,1]`, the regularization
`regularize ε t f = P_t (epsPerturb ε f)`, with `epsPerturb ε f = ε + (1-2ε) f`, is close to `f`
in `L¹` of the standard Gaussian measure when `ε` and `t` are small:
`epsPerturb ε f` is within `ε` of `f` (`epsPerturb_L1_dist_le`), and `P_t g → g` in `L¹` as
`t → 0⁺` for bounded measurable `g`. The main results are `regularize_close_L1` (both parameters
chosen) and `regularize_close_L1_of_fixed_eps` (`ε` fixed, `t` chosen).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-! ## `L¹` approximation: `regularize ε t f` is close to `f` for small `ε` and `t` -/
/-- For `0 ≤ f ≤ 1` and `ε ≥ 0`, the `L¹` distance between `epsPerturb ε f` and `f` under the
standard Gaussian measure is at most `ε`, since `|epsPerturb ε f - f| = |ε(1-2f)| ≤ ε`. -/
lemma epsPerturb_L1_dist_le
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∫ x, ‖KernelInterior.epsPerturb (n := n) ε f x - f x‖
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ ε := by
  set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hprob : IsProbabilityMeasure γn := inferInstance
  -- epsPerturb ε f - f = ε + (1-2ε)f - f = ε(1 - 2f)
  have heq : ∀ x, epsPerturb (n := n) ε f x - f x = ε * (1 - 2 * f x) := fun x => by
    unfold epsPerturb; ring
  simp_rw [heq]
  -- |ε(1-2f)| ≤ ε when 0 ≤ f ≤ 1
  have hbound : ∀ x, ‖ε * (1 - 2 * f x)‖ ≤ ε := fun x => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hε]
    have hf0 : 0 ≤ f x := (hf_range x).1
    have hf1 : f x ≤ 1 := (hf_range x).2
    have h1 : -1 ≤ 1 - 2 * f x := by linarith
    have h2 : 1 - 2 * f x ≤ 1 := by linarith
    have h3 : |1 - 2 * f x| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
    calc ε * ‖1 - 2 * f x‖ = ε * |1 - 2 * f x| := by rw [Real.norm_eq_abs]
      _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  calc ∫ x, ‖ε * (1 - 2 * f x)‖ ∂γn
      ≤ ∫ _, ε ∂γn := integral_mono_of_nonneg
          (ae_of_all _ (fun _ => norm_nonneg _))
          (integrable_const ε)
          (ae_of_all _ hbound)
    _ = ε := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

lemma epsPerturb_tendsto_L1_at_zero
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Filter.Tendsto
      (fun ε => ∫ x, ‖KernelInterior.epsPerturb (n := n) ε f x - f x‖
        ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
      (nhdsWithin 0 (Set.Ici 0))
      (nhds 0) := by
  -- The L¹ distance is bounded by ε, so it tends to 0 as ε → 0⁺
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rw [Filter.eventually_iff_exists_mem]
  use Set.Ico 0 δ ∩ Set.Ici 0
  constructor
  · -- This set is in nhdsWithin
    apply Filter.inter_mem
    · exact Ico_mem_nhdsGE hδ
    · exact self_mem_nhdsWithin
  · intro ε hε
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ici] at hε
    rw [Real.dist_eq, sub_zero]
    have hint : 0 ≤ ∫ x, ‖epsPerturb (n := n) ε f x - f x‖
        ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [abs_of_nonneg hint]
    calc ∫ x, ‖epsPerturb (n := n) ε f x - f x‖
          ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))
        ≤ ε := epsPerturb_L1_dist_le f hf_range ε hε.1.1
      _ < δ := hε.1.2

/-- For bounded measurable `f` and any `ε`, `regularize ε t f → epsPerturb ε f` in `L¹` of the
standard Gaussian measure as `t → 0⁺`.

This is `ornsteinUhlenbeck'_tendsto_L1_at_zero` applied to the bounded function `epsPerturb ε f`. -/
lemma regularize_tendsto_L1_at_zero_of_bdd
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (ε : ℝ) :
    Filter.Tendsto
      (fun t => ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖
        ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  -- regularize ε t f = P_t (epsPerturb ε f)
  -- Use ornsteinUhlenbeck'_tendsto_L1_at_zero on epsPerturb ε f
  have heps_meas : Measurable (epsPerturb (n := n) ε f) := by
    unfold epsPerturb
    exact measurable_const.add (measurable_const.mul hf_meas)
  obtain ⟨M, hM⟩ := hf_bdd
  have heps_bdd : ∃ M', ∀ x, |epsPerturb (n := n) ε f x| ≤ M' := by
    use |ε| + |1 - 2 * ε| * M
    intro x
    unfold epsPerturb
    calc |ε + (1 - 2 * ε) * f x|
        ≤ |ε| + |(1 - 2 * ε) * f x| := abs_add_le _ _
      _ = |ε| + |1 - 2 * ε| * |f x| := by rw [abs_mul]
      _ ≤ |ε| + |1 - 2 * ε| * M := by gcongr; exact hM x
  have key := ornsteinUhlenbeck'_tendsto_L1_at_zero (epsPerturb (n := n) ε f) heps_meas heps_bdd
  simp only [regularize] at key ⊢
  convert key using 2

/-- For measurable `f` with values in `[0,1]` and every `η > 0`, there are `ε ∈ (0, 1/2)` and
`t > 0` such that `∫ |regularize ε t f - f| dγⁿ ≤ η`. -/
lemma regularize_close_L1
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ η : ℝ, 0 < η →
      ∃ ε t : ℝ, (0 < ε ∧ ε < (1 / 2 : ℝ)) ∧ 0 < t ∧
        ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η := by
  intro η hη
  set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  -- Step 1: Choose ε = min(η/2, 1/4) so that ε < 1/2 and ∫ ‖epsPerturb ε f - f‖ ≤ ε ≤ η/2
  set ε := min (η / 2) (1 / 4) with hε_def
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le_η2 : ε ≤ η / 2 := min_le_left _ _
  -- Step 2: Use strong continuity of P_t to find t > 0 with small L¹ distance
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    use 1
    intro x
    rw [abs_le]
    exact ⟨by linarith [(hf_range x).1], (hf_range x).2⟩
  have htendsto := regularize_tendsto_L1_at_zero_of_bdd f hf_meas hf_bdd ε
  rw [Metric.tendsto_nhds] at htendsto
  specialize htendsto (η / 2) (by linarith)
  rw [Filter.eventually_iff_exists_mem] at htendsto
  obtain ⟨S, hS_mem, hS_prop⟩ := htendsto
  -- S is in nhdsWithin 0 (Ioi 0), so it contains some (0, δ)
  rw [mem_nhdsWithin] at hS_mem
  obtain ⟨U, hU_open, h0_mem, hU_sub⟩ := hS_mem
  rw [Metric.isOpen_iff] at hU_open
  specialize hU_open 0 h0_mem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hU_open
  -- Choose t = δ/2 > 0
  set t := δ / 2 with ht_def
  have ht_pos : 0 < t := by linarith
  have ht_mem_S : t ∈ S := by
    apply hU_sub
    constructor
    · apply hδ_ball
      have ht_pos' : 0 < (δ / 2 : ℝ) := by linarith [hδ_pos]
      have hδ2 : (δ / 2 : ℝ) < δ := by linarith [hδ_pos]
      have : dist t 0 < δ := by
        rw [Real.dist_eq, ht_def, sub_zero, abs_of_pos ht_pos']
        simpa using hδ2
      simpa [Metric.mem_ball] using this
    · simp only [Set.mem_Ioi]
      exact ht_pos
  have hL1_reg_eps : dist (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) 0 < η / 2 :=
    hS_prop t ht_mem_S
  rw [Real.dist_eq, sub_zero] at hL1_reg_eps
  have hL1_reg_eps' : ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn < η / 2 := by
    have h_nonneg : 0 ≤ ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn :=
      integral_nonneg (fun _ => norm_nonneg _)
    rwa [abs_of_nonneg h_nonneg] at hL1_reg_eps
  -- Step 3: Triangle inequality
  have hL1_eps_f : ∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn ≤ ε :=
    epsPerturb_L1_dist_le f hf_range ε (le_of_lt hε_pos)
  -- Now combine: ‖reg - f‖ ≤ ‖reg - eps‖ + ‖eps - f‖ ≤ η/2 + η/2 = η
  use ε, t
  refine ⟨⟨hε_pos, hε_lt_half⟩, ht_pos, ?_⟩
  have htri : ∀ x, ‖regularize (n := n) ε t f x - f x‖ ≤
      ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
      ‖epsPerturb (n := n) ε f x - f x‖ := fun x => by
    calc ‖regularize (n := n) ε t f x - f x‖
        = ‖(regularize (n := n) ε t f x - epsPerturb (n := n) ε f x) +
            (epsPerturb (n := n) ε f x - f x)‖ := by ring_nf
      _ ≤ ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
            ‖epsPerturb (n := n) ε f x - f x‖ := norm_add_le _ _
  have heps_meas : Measurable (epsPerturb (n := n) ε f) := by
    unfold epsPerturb
    exact measurable_const.add (measurable_const.mul hf_meas)
  have hreg_meas : Measurable (regularize (n := n) ε t f) := by
    unfold regularize
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (epsPerturb (n := n) ε f) heps_meas).measurable
  have hdiff1_meas : AEStronglyMeasurable (fun x => regularize (n := n) ε t f x - epsPerturb (n := n) ε f x) γn :=
    (hreg_meas.sub heps_meas).aestronglyMeasurable
  have hdiff2_meas : AEStronglyMeasurable (fun x => epsPerturb (n := n) ε f x - f x) γn :=
    (heps_meas.sub hf_meas).aestronglyMeasurable
  have hbound1 : ∀ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ≤ 2 := fun x => by
    have h1 := regularize_uniform_interior hf_meas hf_range ⟨hε_pos, hε_lt_half⟩ (t := t) x
    have h2 := epsPerturb_interior hf_range ⟨hε_pos, hε_lt_half⟩ x
    rw [Real.norm_eq_abs, abs_le]
    -- Both values are in [ε, 1-ε], so their difference is in [-(1-2ε), 1-2ε] ⊆ [-2, 2]
    constructor
    · linarith [h1.1, h2.2]  -- regularize ≥ ε and epsPerturb ≤ 1-ε implies diff ≥ ε - (1-ε) = 2ε - 1 ≥ -1 ≥ -2
    · linarith [h1.2, h2.1]  -- regularize ≤ 1-ε and epsPerturb ≥ ε implies diff ≤ 1-ε - ε = 1-2ε ≤ 1 ≤ 2
  -- `epsPerturb ε f - f = ε(1 - 2f)`, of absolute value at most 1
  have hbound2 : ∀ x, ‖epsPerturb (n := n) ε f x - f x‖ ≤ 1 := fun x => by
    have hfr := hf_range x
    rw [Real.norm_eq_abs]
    unfold epsPerturb
    -- ε + (1 - 2*ε) * f x - f x = ε + f x - 2*ε*f x - f x = ε - 2*ε*f x = ε * (1 - 2*f x)
    have heq : ε + (1 - 2 * ε) * f x - f x = ε * (1 - 2 * f x) := by ring
    rw [heq, abs_mul]
    -- |ε| = ε since ε > 0, and |1 - 2*f x| ≤ 1 for 0 ≤ f x ≤ 1
    have hε_abs : |ε| = ε := abs_of_pos hε_pos
    have h12f : |1 - 2 * f x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hfr.1, hfr.2]
    calc |ε| * |1 - 2 * f x| = ε * |1 - 2 * f x| := by rw [hε_abs]
      _ ≤ ε * 1 := by apply mul_le_mul_of_nonneg_left h12f (le_of_lt hε_pos)
      _ = ε := by ring
      _ ≤ 1 := by linarith
  calc ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn
      ≤ ∫ x, (‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
          ‖epsPerturb (n := n) ε f x - f x‖) ∂γn := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => norm_nonneg _)
        · apply Integrable.add
          · exact (Integrable.of_bound hdiff1_meas 2 (ae_of_all _ hbound1)).norm
          · exact (Integrable.of_bound hdiff2_meas 1 (ae_of_all _ hbound2)).norm
        · exact ae_of_all _ htri
    _ = (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) +
        (∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn) := by
      apply integral_add
      · exact (Integrable.of_bound hdiff1_meas 2 (ae_of_all _ hbound1)).norm
      · exact (Integrable.of_bound hdiff2_meas 1 (ae_of_all _ hbound2)).norm
    _ ≤ η / 2 + ε := by linarith [hL1_reg_eps']
    _ ≤ η / 2 + η / 2 := by linarith
    _ = η := by ring

/-- For a fixed `ε ∈ (0, 1/2)` and every `η > ε`, there is `t > 0` such that
`∫ |regularize ε t f - f| dγⁿ ≤ η`, for measurable `f` with values in `[0,1]`. -/
lemma regularize_close_L1_of_fixed_eps
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε ∧ ε < (1 / 2 : ℝ)) :
    ∀ η : ℝ, ε < η →
      ∃ t : ℝ, 0 < t ∧
        ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤ η := by
  intro η hεη
  set γn := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    rw [abs_le]
    exact ⟨by linarith [(hf_range x).1], (hf_range x).2⟩

  have hη' : 0 < η - ε := by linarith [hεη, hε.1]
  have htendsto := regularize_tendsto_L1_at_zero_of_bdd (n := n) f hf_meas hf_bdd ε
  rw [Metric.tendsto_nhds] at htendsto
  specialize htendsto (η - ε) hη'
  rw [Filter.eventually_iff_exists_mem] at htendsto
  obtain ⟨S, hS_mem, hS_prop⟩ := htendsto
  -- S is in nhdsWithin 0 (Ioi 0), so it contains some (0, δ)
  rw [mem_nhdsWithin] at hS_mem
  obtain ⟨U, hU_open, h0_mem, hU_sub⟩ := hS_mem
  rw [Metric.isOpen_iff] at hU_open
  specialize hU_open 0 h0_mem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hU_open
  -- Choose t = δ/2 > 0
  set t := δ / 2 with ht_def
  have ht_pos : 0 < t := by linarith
  have ht_mem_S : t ∈ S := by
    apply hU_sub
    constructor
    · apply hδ_ball
      have ht_pos' : 0 < (δ / 2 : ℝ) := by linarith [hδ_pos]
      have hδ2 : (δ / 2 : ℝ) < δ := by linarith [hδ_pos]
      have : dist t 0 < δ := by
        rw [Real.dist_eq, ht_def, sub_zero, abs_of_pos ht_pos']
        simpa using hδ2
      simpa [Metric.mem_ball] using this
    · exact ht_pos

  have hL1_reg_eps_dist :
      dist (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) 0 < η - ε :=
    hS_prop t ht_mem_S
  rw [Real.dist_eq, sub_zero] at hL1_reg_eps_dist
  have hL1_reg_eps_lt :
      ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn < η - ε := by
    have h_nonneg :
        0 ≤ ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn :=
      integral_nonneg (fun _ => norm_nonneg _)
    have h_nonneg' :
        0 ≤ ∫ x, |regularize (n := n) ε t f x - epsPerturb (n := n) ε f x| ∂γn := by
      simpa [Real.norm_eq_abs] using h_nonneg
    simpa [Real.norm_eq_abs, abs_of_nonneg h_nonneg'] using hL1_reg_eps_dist

  have hL1_eps_f : ∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn ≤ ε :=
    epsPerturb_L1_dist_le f hf_range ε (le_of_lt hε.1)

  -- Triangle inequality for the integrand
  have htri : ∀ x, ‖regularize (n := n) ε t f x - f x‖ ≤
      ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
      ‖epsPerturb (n := n) ε f x - f x‖ := fun x => by
    calc ‖regularize (n := n) ε t f x - f x‖
        = ‖(regularize (n := n) ε t f x - epsPerturb (n := n) ε f x) +
            (epsPerturb (n := n) ε f x - f x)‖ := by ring_nf
      _ ≤ ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
            ‖epsPerturb (n := n) ε f x - f x‖ := norm_add_le _ _

  have heps_meas : Measurable (epsPerturb (n := n) ε f) := by
    unfold epsPerturb
    exact measurable_const.add (measurable_const.mul hf_meas)
  have hreg_meas : Measurable (regularize (n := n) ε t f) := by
    unfold regularize
    exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (epsPerturb (n := n) ε f) heps_meas).measurable
  have hdiff1_meas :
      AEStronglyMeasurable (fun x => regularize (n := n) ε t f x - epsPerturb (n := n) ε f x) γn :=
    (hreg_meas.sub heps_meas).aestronglyMeasurable
  have hdiff2_meas :
      AEStronglyMeasurable (fun x => epsPerturb (n := n) ε f x - f x) γn :=
    (heps_meas.sub hf_meas).aestronglyMeasurable

  -- The same crude bounds as in `regularize_close_L1`.
  have hbound1 : ∀ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ≤ 2 := fun x => by
    have h1 := regularize_uniform_interior hf_meas hf_range hε (t := t) x
    have h2 := epsPerturb_interior hf_range hε x
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  have hbound2 : ∀ x, ‖epsPerturb (n := n) ε f x - f x‖ ≤ 1 := fun x => by
    have hfr := hf_range x
    rw [Real.norm_eq_abs]
    unfold epsPerturb
    have heq : ε + (1 - 2 * ε) * f x - f x = ε * (1 - 2 * f x) := by ring
    rw [heq, abs_mul]
    have hε_abs : |ε| = ε := abs_of_pos hε.1
    have h12f : |1 - 2 * f x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hfr.1, hfr.2]
    calc |ε| * |1 - 2 * f x| = ε * |1 - 2 * f x| := by rw [hε_abs]
      _ ≤ ε * 1 := by
        exact mul_le_mul_of_nonneg_left h12f (le_of_lt hε.1)
      _ = ε := by ring
      _ ≤ 1 := by linarith [hε.2]

  have hmain :
      ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn ≤
        (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) +
          ∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn := by
    calc ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn
        ≤ ∫ x, (‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ +
            ‖epsPerturb (n := n) ε f x - f x‖) ∂γn := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ (fun _ => norm_nonneg _)
          · apply Integrable.add
            · exact (Integrable.of_bound hdiff1_meas 2 (ae_of_all _ hbound1)).norm
            · exact (Integrable.of_bound hdiff2_meas 1 (ae_of_all _ hbound2)).norm
          · exact ae_of_all _ htri
      _ = (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) +
          (∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn) := by
        apply integral_add
        · exact (Integrable.of_bound hdiff1_meas 2 (ae_of_all _ hbound1)).norm
        · exact (Integrable.of_bound hdiff2_meas 1 (ae_of_all _ hbound2)).norm

  refine ⟨t, ht_pos, ?_⟩
  have hL1_reg_eps : ∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn ≤ η - ε :=
    le_of_lt hL1_reg_eps_lt
  have hsum : (η - ε) + ε = η := by ring
  calc
    ∫ x, ‖regularize (n := n) ε t f x - f x‖ ∂γn
        ≤ (∫ x, ‖regularize (n := n) ε t f x - epsPerturb (n := n) ε f x‖ ∂γn) +
            ∫ x, ‖epsPerturb (n := n) ε f x - f x‖ ∂γn := hmain
    _ ≤ (η - ε) + ε := by
      exact add_le_add hL1_reg_eps hL1_eps_f
    _ = η := hsum

end Regularization
end
end Gaussian
