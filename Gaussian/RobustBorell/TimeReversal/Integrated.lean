import Gaussian.RobustBorell.TimeReversal.Crossflow.Reversal
import Gaussian.Measure.Range01.Distance
import Gaussian.Perimeter.Coarea.LayerCake

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Integrated time reversal and layer cake

Time reversal for a bounded function `f : ℝⁿ → [0,1]` from an *integrated* per-level bound.
Writing `δ(u) = ‖P_t 1_{f ≥ u} - P_t 1_B‖₁` for a halfspace `B`, the time-reversal inequality
holds at every level `u`, and `‖f - 1_B‖₁ = ∫_0^1 γ({f ≥ u} △ B) du` by the layer-cake formula.
Integrating over `u ∈ (0,1]` uses

`∫ max(δ(u), D * √(δ(u))) ≤ ∫ δ(u) + D * ∫ √(δ(u))`

and controls `∫ √(δ(u))` by Cauchy–Schwarz on the unit interval.

## Main results

* `time_reversal_finish_of_integral_perlevel_l1Dist`: if `∫_0^1 δ(u) du ≤ η`, then
  `‖f - 1_B‖₁ ≤ C · max η ((e^{2t} - 1)^{1/4} √η)` for some `C > 0`.
* `time_reversal_finish_of_integral_perlevel_l2Dist`: the same conclusion from the integrated
  `L²` distances, via `L¹ ≤ L²`.

## Implementation notes

The a.e.-measurability of `u ↦ δ(u)` is a hypothesis of the lemmas rather than proved here.
-/

/-! ## Cauchy–Schwarz on `(0,1]` -/

lemma integrable_of_aesm_norm_le_const
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f : α → ℝ}
    [MeasureTheory.IsFiniteMeasure μ]
    (hf : MeasureTheory.AEStronglyMeasurable f μ)
    (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MeasureTheory.Integrable f μ :=
  MeasureTheory.Integrable.of_bound hf C hC

/-- Cauchy–Schwarz on `(0,1]`: for a.e.-measurable `δ` with `0 ≤ δ ≤ 1` a.e.,
`∫_{(0,1]} √δ ≤ √(∫_{(0,1]} δ)`. -/
lemma integral_sqrt_le_sqrt_integral_Ioc01
    (δ : ℝ → ℝ)
    (hδ_meas :
      MeasureTheory.AEStronglyMeasurable δ (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hδ_nonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] δ)
    (hδ_le_one :
      (∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), δ u ≤ 1)) :
    (∫ u in Set.Ioc (0 : ℝ) 1, Real.sqrt (δ u)) ≤
      Real.sqrt (∫ u in Set.Ioc (0 : ℝ) 1, δ u) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨by simp [μ]⟩
  have hδ_nonneg' : 0 ≤ᵐ[μ] δ := by
    simpa [μ] using hδ_nonneg
  have hδ_le_one' : ∀ᵐ u ∂μ, δ u ≤ 1 := by
    simpa [μ] using hδ_le_one
  have h_sqrt_meas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => Real.sqrt (δ u)) μ := by
    simpa [μ] using (Real.continuous_sqrt.comp_aestronglyMeasurable hδ_meas)
  have h_sqrt_bdd : ∀ᵐ u ∂μ, |Real.sqrt (δ u)| ≤ 1 := by
    filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
    have hsqrt_le : Real.sqrt (δ u) ≤ 1 := by
      exact sqrt_le_one_of_nonneg_of_le_one hu0 hu1
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt_le
  have h_sq :
      (∫ u, Real.sqrt (δ u) ∂μ) ^ 2 ≤ ∫ u, (Real.sqrt (δ u)) ^ 2 ∂μ := by
    exact sq_integral_le_integral_sq_of_abs_le_one_ae μ (fun u => Real.sqrt (δ u))
      h_sqrt_meas h_sqrt_bdd
  have h_sqrt_sq :
      (∫ u : ℝ, (Real.sqrt (δ u)) ^ 2 ∂μ) = ∫ u : ℝ, δ u ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hδ_nonneg'] with u hu
    simpa using (Real.sq_sqrt hu)
  have h_rhs_nonneg : 0 ≤ ∫ u : ℝ, δ u ∂μ := by
    exact MeasureTheory.integral_nonneg_of_ae hδ_nonneg'
  have h_lhs_nonneg : 0 ≤ ∫ u : ℝ, Real.sqrt (δ u) ∂μ := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [hδ_nonneg'] with u hu
    exact Real.sqrt_nonneg (δ u)
  have h_sq' :
      (∫ u, Real.sqrt (δ u) ∂μ) ^ 2 ≤ (Real.sqrt (∫ u : ℝ, δ u ∂μ)) ^ 2 := by
    simpa [h_sqrt_sq, Real.sq_sqrt h_rhs_nonneg] using h_sq
  have hle_abs :
      |∫ u, Real.sqrt (δ u) ∂μ| ≤ |Real.sqrt (∫ u : ℝ, δ u ∂μ)| :=
    sq_le_sq.1 h_sq'
  have hle : (∫ u, Real.sqrt (δ u) ∂μ) ≤ Real.sqrt (∫ u : ℝ, δ u ∂μ) := by
    simpa [abs_of_nonneg h_lhs_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)] using hle_abs
  simpa [μ] using hle

/-! ## Integrated time reversal and layer cake -/

/-- Integrated time reversal in `L¹`. Let `f` be measurable with values in `[0,1]`, `t > 0`, and
`δ(u) = ‖P_t 1_{f ≥ u} - P_t 1_B‖₁` for `u ∈ (0,1]` and the halfspace `B = {⟨a, x⟩ ≥ b}`, with
`δ` a.e.-measurable and a.e. in `[0,1]`. If `∫_{(0,1]} δ ≤ η`, then there is `C > 0` (the
proof gives `C = 16`) with `‖f - 1_B‖₁ ≤ C · max η ((e^{2t} - 1)^{1/4} √η)`. -/
lemma time_reversal_finish_of_integral_perlevel_l1Dist
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (ht : 0 < t)
    (η : ℝ)
    (δ : ℝ → ℝ)
    (hδ_meas :
      MeasureTheory.AEStronglyMeasurable δ (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hδ_nonneg :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)] δ)
    (hδ_le_one :
      (∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), δ u ≤ 1))
    (hδ_spec :
      ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        δ u =
          l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
    (hδ_int : (∫ u in Set.Ioc (0 : ℝ) 1, δ u) ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        C * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB : IsHalfspace (n := n) B := ⟨a, b, rfl⟩

  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

  have h_ind_eq : gaussianHalfspaceIndicator' n a b = gaussianIndicator B := by
    funext x
    simp [gaussianHalfspaceIndicator', gaussianIndicator, setIndicator', B]

  have h_layer :
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) =
        ∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
    simpa [h_ind_eq, B] using
      (Gaussian.gaussianL1Distance'_eq_integral_superlevel_symmDiff_indicator (n := n)
        (f := f) (B := B) hf_meas hf_range hB_meas)

  set s : Set ℝ := Set.Ioc (0 : ℝ) 1
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s with hμ
  have hδ_meas' : MeasureTheory.AEStronglyMeasurable δ μ := by
    simpa [μ, s] using hδ_meas
  have hδ_nonneg' : 0 ≤ᵐ[μ] δ := by
    simpa [μ, s] using hδ_nonneg
  have hδ_le_one' : (∀ᵐ u ∂μ, δ u ≤ 1) := by
    simpa [μ, s] using hδ_le_one
  have hδ_int' : (∫ u, δ u ∂μ) ≤ η := by
    simpa [μ, s] using hδ_int

  have hs_mem : ∀ᵐ u ∂μ, u ∈ s := by
    simpa [μ, s] using
      (MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (s := s) (measurableSet_Ioc : MeasurableSet s))

  have hD_nonneg : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) := by
    have hbase_nonneg : 0 ≤ Real.exp (2 * t) - 1 := by
      have h2t_pos : 0 < 2 * t := by nlinarith [ht]
      have h_exp_gt_one : 1 < Real.exp (2 * t) := by
        simpa using (Real.one_lt_exp_iff.mpr h2t_pos)
      linarith
    exact Real.rpow_nonneg hbase_nonneg _
  let D : ℝ := (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)

  have h_pointwise :
      ∀ u ∈ s,
        gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ≤
          8 * max (δ u) (D * Real.sqrt (δ u)) := by
    intro u hu
    have hAu_meas : MeasurableSet (Gaussian.superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf_meas u
    have hTR :=
      time_reversal_l1_C8 (n := n) (A := Gaussian.superlevelSet (n := n) f u) (B := B)
        hAu_meas hB t ht
    have hδu :
        l1Dist (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator B)) = δ u := by
      simpa [B, s, D] using (hδ_spec u hu).symm
    simpa [D, hδu] using hTR

  -- First, integrate the pointwise time-reversal bound.
  have h_tr_integral :
      (∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ∂μ) ≤
        ∫ u, 8 * max (δ u) (D * Real.sqrt (δ u)) ∂μ := by
    have h_nonneg :
        0 ≤ᵐ[μ] fun u : ℝ =>
          gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) := by
      filter_upwards with u
      simp [gaussianMeasure']
    have hfg :
        (fun u : ℝ => gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤ᵐ[μ]
          fun u : ℝ => 8 * max (δ u) (D * Real.sqrt (δ u)) := by
      filter_upwards [hs_mem] with u hu
      exact h_pointwise u hu
    have h_rhs_aesm :
        MeasureTheory.AEStronglyMeasurable (fun u : ℝ => 8 * max (δ u) (D * Real.sqrt (δ u))) μ := by
      have h_sqrt : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => Real.sqrt (δ u)) μ :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hδ_meas'
      have hDterm : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => D * Real.sqrt (δ u)) μ :=
        MeasureTheory.aestronglyMeasurable_const.mul h_sqrt
      have hmax :
          MeasureTheory.AEStronglyMeasurable (fun u : ℝ => max (δ u) (D * Real.sqrt (δ u))) μ := by
        simpa using (continuous_max.comp_aestronglyMeasurable (hδ_meas'.prodMk hDterm))
      exact MeasureTheory.aestronglyMeasurable_const.mul hmax
    have h_rhs_int :
        MeasureTheory.Integrable (fun u : ℝ => 8 * max (δ u) (D * Real.sqrt (δ u))) μ := by
      classical
      have : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨by simp [μ, s]⟩
      have h_bdd :
          (∀ᵐ u ∂μ, ‖8 * max (δ u) (D * Real.sqrt (δ u))‖ ≤ 8 * (1 + D)) := by
        filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
        have hsqrt1 : Real.sqrt (δ u) ≤ 1 := by
          exact sqrt_le_one_of_nonneg_of_le_one hu0 hu1
        have hDterm_le : D * Real.sqrt (δ u) ≤ D := by
          have : D * Real.sqrt (δ u) ≤ D * 1 := mul_le_mul_of_nonneg_left hsqrt1 hD_nonneg
          simpa [mul_one] using this
        have hmax_le : max (δ u) (D * Real.sqrt (δ u)) ≤ 1 + D := by
          have hmax_le' : max (δ u) (D * Real.sqrt (δ u)) ≤ max 1 D :=
            max_le_max hu1 hDterm_le
          have hmax_le'' : max 1 D ≤ 1 + D := by
            have h1 : (1 : ℝ) ≤ 1 + D := by linarith
            have h2 : D ≤ 1 + D := by linarith
            exact max_le_iff.2 ⟨h1, h2⟩
          exact le_trans hmax_le' hmax_le''
        have h0 : 0 ≤ 8 * max (δ u) (D * Real.sqrt (δ u)) := by
          have : 0 ≤ max (δ u) (D * Real.sqrt (δ u)) := le_trans hu0 (le_max_left _ _)
          nlinarith [this]
        have hmain : 8 * max (δ u) (D * Real.sqrt (δ u)) ≤ 8 * (1 + D) :=
          mul_le_mul_of_nonneg_left hmax_le (by norm_num : (0 : ℝ) ≤ 8)
        have hn :
            ‖8 * max (δ u) (D * Real.sqrt (δ u))‖ =
              8 * max (δ u) (D * Real.sqrt (δ u)) :=
          Real.norm_of_nonneg h0
        simpa [hn] using hmain
      exact integrable_of_aesm_norm_le_const h_rhs_aesm _ h_bdd
    exact MeasureTheory.integral_mono_of_nonneg (μ := μ) h_nonneg h_rhs_int hfg

  -- Next, bound `∫ max(δ, D√δ)` by `η + D√η`.
  have h_sqrt_int :
      (∫ u, Real.sqrt (δ u) ∂μ) ≤ Real.sqrt (∫ u, δ u ∂μ) := by
    simpa [μ, s] using
      (integral_sqrt_le_sqrt_integral_Ioc01 (δ := δ) (hδ_meas := by simpa [μ, s] using hδ_meas)
        (hδ_nonneg := by simpa [μ, s] using hδ_nonneg)
        (hδ_le_one := by simpa [μ, s] using hδ_le_one))

  have h_sqrt_eta :
      (∫ u, Real.sqrt (δ u) ∂μ) ≤ Real.sqrt η := by
    have : Real.sqrt (∫ u, δ u ∂μ) ≤ Real.sqrt η := Real.sqrt_le_sqrt hδ_int'
    exact le_trans h_sqrt_int this

  have h_integral_max :
      (∫ u, max (δ u) (D * Real.sqrt (δ u)) ∂μ) ≤
        η + D * Real.sqrt η := by
    have h_nonneg_max : 0 ≤ᵐ[μ] fun u : ℝ => max (δ u) (D * Real.sqrt (δ u)) := by
      filter_upwards [hδ_nonneg'] with u hu
      exact le_trans hu (le_max_left _ _)
    have hmax_le_sum :
        (fun u : ℝ => max (δ u) (D * Real.sqrt (δ u))) ≤ᵐ[μ]
          fun u : ℝ => δ u + D * Real.sqrt (δ u) := by
      filter_upwards [hδ_nonneg'] with u hu
      have hDterm_nonneg : 0 ≤ D * Real.sqrt (δ u) :=
        mul_nonneg hD_nonneg (Real.sqrt_nonneg (δ u))
      -- For nonnegative `a,b`: `max a b ≤ a + b`.
      exact max_le_iff.2 ⟨le_add_of_nonneg_right hDterm_nonneg, le_add_of_nonneg_left hu⟩
    have h_rhs_aesm :
        MeasureTheory.AEStronglyMeasurable (fun u : ℝ => δ u + D * Real.sqrt (δ u)) μ := by
      have h_sqrt : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => Real.sqrt (δ u)) μ :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hδ_meas'
      exact hδ_meas'.add (MeasureTheory.aestronglyMeasurable_const.mul h_sqrt)
    have h_rhs_int : MeasureTheory.Integrable (fun u : ℝ => δ u + D * Real.sqrt (δ u)) μ := by
      classical
      have : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨by simp [μ, s]⟩
      have h_bdd :
          (∀ᵐ u ∂μ, ‖δ u + D * Real.sqrt (δ u)‖ ≤ (1 : ℝ) + D) := by
        filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
        have hsqrt1 : Real.sqrt (δ u) ≤ 1 := by
          exact sqrt_le_one_of_nonneg_of_le_one hu0 hu1
        have hDterm : D * Real.sqrt (δ u) ≤ D := by
          have : D * Real.sqrt (δ u) ≤ D * 1 := mul_le_mul_of_nonneg_left hsqrt1 hD_nonneg
          simpa [mul_one] using this
        have hsum_le : δ u + D * Real.sqrt (δ u) ≤ (1 : ℝ) + D := by
          nlinarith [hu1, hDterm]
        have hsum_nonneg : 0 ≤ δ u + D * Real.sqrt (δ u) := by
          exact add_nonneg hu0 (mul_nonneg hD_nonneg (Real.sqrt_nonneg (δ u)))
        simpa [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg] using hsum_le
      exact integrable_of_aesm_norm_le_const h_rhs_aesm _ h_bdd

    have h_int_le :
        (∫ u, max (δ u) (D * Real.sqrt (δ u)) ∂μ) ≤ ∫ u, (δ u + D * Real.sqrt (δ u)) ∂μ :=
      MeasureTheory.integral_mono_of_nonneg (μ := μ) h_nonneg_max h_rhs_int hmax_le_sum

    have h_split :
        (∫ u, (δ u + D * Real.sqrt (δ u)) ∂μ) =
          (∫ u, δ u ∂μ) + D * (∫ u, Real.sqrt (δ u) ∂μ) := by
      have hδ_intg : MeasureTheory.Integrable δ μ := by
        have h_bdd :
            (∀ᵐ u ∂μ, ‖δ u‖ ≤ (1 : ℝ)) := by
          filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
          simpa [Real.norm_eq_abs, abs_of_nonneg hu0] using hu1
        classical
        have : MeasureTheory.IsFiniteMeasure μ := by
          refine ⟨by simp [μ, s]⟩
        exact integrable_of_aesm_norm_le_const hδ_meas' 1 h_bdd
      have hsqrt_intg : MeasureTheory.Integrable (fun u : ℝ => Real.sqrt (δ u)) μ := by
        classical
        have : MeasureTheory.IsFiniteMeasure μ := by
          refine ⟨by simp [μ, s]⟩
        have h_sqrt : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => Real.sqrt (δ u)) μ :=
          Real.continuous_sqrt.comp_aestronglyMeasurable hδ_meas'
        have h_bdd :
            (∀ᵐ u ∂μ, ‖Real.sqrt (δ u)‖ ≤ (1 : ℝ)) := by
          filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
          have : Real.sqrt (δ u) ≤ 1 := by
            exact sqrt_le_one_of_nonneg_of_le_one hu0 hu1
          simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using this
        exact integrable_of_aesm_norm_le_const h_sqrt 1 h_bdd
      have hDsqrt_intg : MeasureTheory.Integrable (fun u : ℝ => D * Real.sqrt (δ u)) μ := by
        -- bounded by `D`
        have h_sqrt : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => Real.sqrt (δ u)) μ :=
          Real.continuous_sqrt.comp_aestronglyMeasurable hδ_meas'
        have hDsqrt_aesm : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => D * Real.sqrt (δ u)) μ :=
          MeasureTheory.aestronglyMeasurable_const.mul h_sqrt
        have h_bdd :
            (∀ᵐ u ∂μ, ‖D * Real.sqrt (δ u)‖ ≤ D) := by
          filter_upwards [hδ_nonneg', hδ_le_one'] with u hu0 hu1
          have hsqrt1 : Real.sqrt (δ u) ≤ 1 := by
            exact sqrt_le_one_of_nonneg_of_le_one hu0 hu1
          have h0 : 0 ≤ D * Real.sqrt (δ u) :=
            mul_nonneg hD_nonneg (Real.sqrt_nonneg (δ u))
          have hle : D * Real.sqrt (δ u) ≤ D := by
            have : D * Real.sqrt (δ u) ≤ D * 1 := mul_le_mul_of_nonneg_left hsqrt1 hD_nonneg
            simpa [mul_one] using this
          have hn : ‖D * Real.sqrt (δ u)‖ = D * Real.sqrt (δ u) := Real.norm_of_nonneg h0
          simpa [hn] using hle
        classical
        have : MeasureTheory.IsFiniteMeasure μ := by
          refine ⟨by simp [μ, s]⟩
        exact integrable_of_aesm_norm_le_const hDsqrt_aesm D h_bdd

      have hadd :
          (∫ u, (δ u + D * Real.sqrt (δ u)) ∂μ) =
            (∫ u, δ u ∂μ) + ∫ u, (D * Real.sqrt (δ u)) ∂μ := by
        simpa using (MeasureTheory.integral_add hδ_intg hDsqrt_intg)
      have hconst :
          (∫ u, (D * Real.sqrt (δ u)) ∂μ) = D * (∫ u, Real.sqrt (δ u) ∂μ) := by
        simpa [mul_assoc] using
          (MeasureTheory.integral_const_mul (μ := μ) (r := D) (f := fun u : ℝ => Real.sqrt (δ u)))
      simp [hadd, hconst]

    calc
      (∫ u, max (δ u) (D * Real.sqrt (δ u)) ∂μ)
          ≤ ∫ u, (δ u + D * Real.sqrt (δ u)) ∂μ := h_int_le
      _ = (∫ u, δ u ∂μ) + D * (∫ u, Real.sqrt (δ u) ∂μ) := h_split
      _ ≤ η + D * Real.sqrt η := by
        have hmul : D * (∫ u, Real.sqrt (δ u) ∂μ) ≤ D * Real.sqrt η :=
          mul_le_mul_of_nonneg_left h_sqrt_eta hD_nonneg
        nlinarith [hδ_int', hmul]

  -- Finish the main estimate.
  have h_main :
      (∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ∂μ) ≤
        8 * (η + D * Real.sqrt η) := by
    have hmax_mul :
        (∫ u, 8 * max (δ u) (D * Real.sqrt (δ u)) ∂μ) =
          8 * (∫ u, max (δ u) (D * Real.sqrt (δ u)) ∂μ) := by
      simpa using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (8 : ℝ))
          (f := fun u : ℝ => max (δ u) (D * Real.sqrt (δ u))))
    calc
      (∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ∂μ)
          ≤ ∫ u, 8 * max (δ u) (D * Real.sqrt (δ u)) ∂μ := h_tr_integral
      _ = 8 * (∫ u, max (δ u) (D * Real.sqrt (δ u)) ∂μ) := hmax_mul
      _ ≤ 8 * (η + D * Real.sqrt η) := by
        exact mul_le_mul_of_nonneg_left h_integral_max (by norm_num : (0 : ℝ) ≤ 8)

  have h_add_le_two_max :
      η + D * Real.sqrt η ≤ 2 * max η (D * Real.sqrt η) := by
    have h1 : η ≤ max η (D * Real.sqrt η) := le_max_left _ _
    have h2 : D * Real.sqrt η ≤ max η (D * Real.sqrt η) := le_max_right _ _
    nlinarith [h1, h2]
  have h8_add_le :
      8 * (η + D * Real.sqrt η) ≤ 16 * max η (D * Real.sqrt η) := by
    nlinarith [h_add_le_two_max]

  refine ⟨16, by norm_num, ?_⟩
  -- Replace `D` back and use layer-cake.
  rw [h_layer]
  have : (∫ u in s, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) =
      (∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ∂μ) := by
    simp only [μ, s]
  have h_final :
      (∫ u in s, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B)) ≤
        16 * max η (D * Real.sqrt η) := by
    have hμ_form :
        (∫ u, gaussianMeasure' n (symmDiff (Gaussian.superlevelSet (n := n) f u) B) ∂μ) ≤
          16 * max η (D * Real.sqrt η) :=
      le_trans h_main h8_add_le
    simpa [this] using hμ_form
  simpa [D] using h_final

/-- The version of `time_reversal_finish_of_integral_perlevel_l1Dist` with the integrated `L²`
distances: if `u ↦ ‖P_t 1_{f ≥ u} - P_t 1_B‖₂` (and its `L¹` analogue) is a.e.-measurable on
`(0,1]` and `∫_{(0,1]} ‖P_t 1_{f ≥ u} - P_t 1_B‖₂ du ≤ η`, then there is `C > 0` with
`‖f - 1_B‖₁ ≤ C · max η ((e^{2t} - 1)^{1/4} √η)`. -/
lemma time_reversal_finish_of_integral_perlevel_l2Dist
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (ht : 0 < t)
    (η : ℝ)
    (hδ1_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hδ2_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ =>
          l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hδ2_int :
      (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        C * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := by
  set s : Set ℝ := Set.Ioc (0 : ℝ) 1
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s

  -- Pointwise `L¹ ≤ L²` for the smoothed indicators.
  have hδ_le : (fun u : ℝ =>
        l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤
      fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
    intro u
    -- Range facts for OU-smoothed indicators.
    have hPtA_range :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ≤ 1 := by
      intro x
      exact ornsteinUhlenbeck'_range_01 (n := n)
        (f := gaussianIndicator (Gaussian.superlevelSet (n := n) f u))
        (hf := fun y => setIndicator'_bounded (Gaussian.superlevelSet (n := n) f u) y) t x
    have hPtB_range :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ≤ 1 := by
      intro x
      exact ornsteinUhlenbeck'_range_01 (n := n)
        (f := gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
        (hf := fun y => setIndicator'_bounded ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) y) t x

    have hPtA_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u))) := by
      refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
        (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) ?_).measurable
      exact (measurable_const.indicator (measurableSet_superlevelSet (n := n) hf_meas u))
    have hPtB_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
      have hB_meas : MeasurableSet ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
        apply measurableSet_le measurable_const
        exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
        (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ?_).measurable
      exact (measurable_const.indicator hB_meas)

    simpa [l1Dist, l2Dist] using
      (gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (h := ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
        hPtA_range hPtB_range hPtA_meas hPtB_meas)

  -- Deduce the integrated `L¹` bound from the integrated `L²` bound.
  have hδ1_int :
      (∫ u in s,
        l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η := by
    have hδ1_nonneg :
        0 ≤ᵐ[μ]
          (fun u : ℝ =>
            l1Dist
              (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
              (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) := by
      filter_upwards with u
      exact gaussianL1Distance'_nonneg n _ _
    -- Show the `L²` integrand is integrable by boundedness on the finite interval.
    have hδ2_intg : MeasureTheory.Integrable (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) μ := by
      have : MeasureTheory.IsFiniteMeasure μ := by
        refine ⟨by simp [μ, s]⟩
      have h_bdd :
          ∀ᵐ u ∂μ, ‖l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))‖ ≤ 1 := by
        filter_upwards with u
        have h0 : 0 ≤ l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) := by
          simp [l2Dist, gaussianL2Distance']
        -- `l2Dist ≤ 1` since OU-smoothed indicators are `[0,1]`-valued.
        have hPtA_range :
            ∀ x,
              0 ≤
                  ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ∧
                ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ≤ 1 := by
          intro x
          exact ornsteinUhlenbeck'_range_01 (n := n)
            (f := gaussianIndicator (Gaussian.superlevelSet (n := n) f u))
            (hf := fun y => setIndicator'_bounded (Gaussian.superlevelSet (n := n) f u) y) t x
        have hPtB_range :
            ∀ x,
              0 ≤
                  ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ∧
                ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ≤ 1 := by
          intro x
          exact ornsteinUhlenbeck'_range_01 (n := n)
            (f := gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
            (hf := fun y =>
              setIndicator'_bounded ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) y) t x
        have hPtA_meas :
            Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u))) := by
          refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
            (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) ?_).measurable
          exact (measurable_const.indicator (measurableSet_superlevelSet (n := n) hf_meas u))
        have hPtB_meas :
            Measurable (ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
          have hB_meas : MeasurableSet ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
            apply measurableSet_le measurable_const
            exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
          refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
            (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ?_).measurable
          exact (measurable_const.indicator hB_meas)
        have hle : l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ 1 := by
          simpa [l2Dist] using
            (gaussianL2Distance'_le_one_of_range01 (n := n)
              (g := ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
              (h := ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
              hPtA_range hPtB_range hPtA_meas hPtB_meas)
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle
      exact integrable_of_aesm_norm_le_const (by simpa [μ, s] using hδ2_meas) 1 h_bdd

    have hδ1_le_ae :
        (fun u : ℝ =>
          l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ᵐ[μ]
          (fun u : ℝ =>
            l2Dist
              (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
              (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) := by
      exact Filter.Eventually.of_forall hδ_le

    have hmono :
        (∫ u, l1Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ∂μ) ≤
          ∫ u, l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ∂μ :=
      MeasureTheory.integral_mono_of_nonneg (μ := μ) hδ1_nonneg hδ2_intg hδ1_le_ae

    have hδ2_int' :
        (∫ u, l2Dist
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ∂μ) ≤ η := by
      simpa [μ, s] using hδ2_int

    have : (∫ u in s, l1Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) ≤ η := by
      simpa [μ, s] using le_trans hmono hδ2_int'
    simpa [s] using this

  -- Finish with the integrated `L¹` version above.
  refine time_reversal_finish_of_integral_perlevel_l1Dist (n := n)
    (f := f) hf_meas hf_range a b t ht η
    (δ := fun u : ℝ =>
      l1Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
    hδ1_meas
    (by
      -- nonneg a.e.
      filter_upwards with u
      exact gaussianL1Distance'_nonneg n _ _)
    (by
      -- ≤ 1 a.e.
      filter_upwards with u
      -- `l1Dist ≤ 1` since OU-smoothed indicators are `[0,1]`-valued.
      have hPtA_range :
          ∀ x,
            0 ≤
                ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ∧
              ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x ≤ 1 := by
        intro x
        exact ornsteinUhlenbeck'_range_01 (n := n)
          (f := gaussianIndicator (Gaussian.superlevelSet (n := n) f u))
          (hf := fun y => setIndicator'_bounded (Gaussian.superlevelSet (n := n) f u) y) t x
      have hPtB_range :
          ∀ x,
            0 ≤
                ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ∧
              ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x ≤ 1 := by
        intro x
        exact ornsteinUhlenbeck'_range_01 (n := n)
          (f := gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
          (hf := fun y =>
            setIndicator'_bounded ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) y) t x
      have hPtA_meas :
          Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u))) := by
        refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
          (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) ?_).measurable
        exact (measurable_const.indicator (measurableSet_superlevelSet (n := n) hf_meas u))
      have hPtB_meas :
          Measurable (ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
        have hB_meas : MeasurableSet ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
          apply measurableSet_le measurable_const
          exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
        refine (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
          (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) ?_).measurable
        exact (measurable_const.indicator hB_meas)
      have hle : l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ 1 := by
        simpa [l1Dist] using
          (gaussianL1Distance'_le_one_of_range01 (n := n)
            (g := ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
            (h := ornsteinUhlenbeck' n t (gaussianIndicator ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))
            hPtA_range hPtB_range hPtA_meas hPtB_meas)
      exact hle)
    (by
      intro u hu
      rfl)
    hδ1_int

end Gaussian.RobustBorell
