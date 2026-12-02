import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The standard normal density and one-dimensional rearrangement

The density `stdNormalPDF x = (2π)^{-1/2} exp(-x²/2)` with its positivity, bounds, log form,
derivative `φ' = -x φ` and continuity, and the one-dimensional rearrangement inequality: among
sets of given Gaussian measure, the upper halfspace `{z ≥ t}` maximizes `∫_A z dγ` and the lower
halfspace `{z ≤ s}` minimizes it.
-/

namespace Gaussian
open Real ProbabilityTheory _root_.MeasureTheory

/-- The standard normal density `φ(x) = (2π)^{-1/2} exp(-x²/2)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x^2) / 2)

/-- The standard normal PDF is positive everywhere. -/
lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  unfold stdNormalPDF
  apply mul_pos
  · apply inv_pos_of_pos
    apply Real.sqrt_pos_of_pos
    positivity
  · exact Real.exp_pos _

/-- The standard normal PDF is nonnegative everywhere. -/
lemma stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  le_of_lt (stdNormalPDF_pos x)

/-- The standard normal PDF is at most `1`: its maximum is `φ(0) = (2π)^{-1/2} < 1`. -/
lemma stdNormalPDF_le_one (x : ℝ) : stdNormalPDF x ≤ 1 := by
  unfold stdNormalPDF
  have h2π : (2 : ℝ) * π > 2 := by
    have hπ : π > 1 := by linarith [Real.pi_gt_three]
    linarith
  have hsqrt : Real.sqrt (2 * π) > Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) h2π
  have hsqrt2 : Real.sqrt 2 > 1 := Real.one_lt_sqrt_two
  have hsqrt_bound : Real.sqrt (2 * π) > 1 := lt_trans hsqrt2 hsqrt
  have hinv : (Real.sqrt (2 * π))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_bound
  have hinv_nn : 0 ≤ (Real.sqrt (2 * π))⁻¹ := by positivity
  have hexp : Real.exp (-(x^2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x^2 := sq_nonneg x
    linarith
  calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x^2) / 2)
      ≤ (Real.sqrt (2 * π))⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left hexp hinv_nn
    _ = (Real.sqrt (2 * π))⁻¹ := mul_one _
    _ ≤ 1 := le_of_lt hinv

/-- The logarithm of the standard normal density, `log φ(x) = -log √(2π) - x²/2`. -/
noncomputable def logStdNormalPDF (x : ℝ) : ℝ :=
  -Real.log (Real.sqrt (2 * Real.pi)) - x^2 / 2

/-- `φ(x) = exp(log φ(x))`, with `log φ` given by `logStdNormalPDF`. -/
lemma stdNormalPDF_eq_exp_log (x : ℝ) :
    stdNormalPDF x = Real.exp (logStdNormalPDF x) := by
  unfold stdNormalPDF logStdNormalPDF
  have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos (by positivity)
  rw [Real.exp_sub, Real.exp_neg, Real.exp_log h_sqrt_pos]
  rw [div_eq_mul_inv]
  ring_nf
  rw [← Real.exp_neg]
  ring_nf

/-- The derivative of the standard normal density: `φ'(x) = -x φ(x)`. -/
lemma stdNormalPDF_hasDerivAt (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  unfold stdNormalPDF
  -- `φ(x) = c exp(-x²/2)` with `c = (√(2π))⁻¹`, so `φ'(x) = c exp(-x²/2) (-x) = -x φ(x)`.
  have h1 : HasDerivAt (fun y => -(y^2) / 2) (-x) x := by
    have h2 : HasDerivAt (fun y => y^2) (2 * x) x := by
      have hid : HasDerivAt id 1 x := hasDerivAt_id x
      have hmul : HasDerivAt (fun y => y * y) (1 * x + x * 1) x := HasDerivAt.mul hid hid
      simp only [one_mul, mul_one] at hmul
      have hsq : ∀ y : ℝ, y^2 = y * y := fun y => sq y
      simp only [hsq]
      convert hmul using 1
      ring
    have h3 : HasDerivAt (fun y => -(y^2)) (-(2 * x)) x := h2.neg
    have h4 : HasDerivAt (fun y => -(y^2) / 2) (-(2 * x) / 2) x := h3.div_const 2
    convert h4 using 1
    linarith
  have h5 : HasDerivAt (fun y => Real.exp (-(y^2) / 2)) (Real.exp (-(x^2) / 2) * (-x)) x := by
    exact HasDerivAt.exp h1
  have h6 : HasDerivAt (fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y^2) / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x^2) / 2) * (-x))) x := by
    exact HasDerivAt.const_mul (Real.sqrt (2 * Real.pi))⁻¹ h5
  convert h6 using 1
  ring


/-- The identity function is integrable under the standard Gaussian. -/
lemma integrable_id_gaussianReal01 : Integrable id (gaussianReal 0 1) := by
  have h := ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) (p := 1) ENNReal.one_ne_top
  exact memLp_one_iff_integrable.mp h

/-- `z · 1_A(z)` is integrable under the standard Gaussian for every measurable set `A`. -/
lemma integrable_id_mul_indicator (A : Set ℝ) (hA : MeasurableSet A) :
    Integrable (fun z => z * A.indicator (1 : ℝ → ℝ) z) (gaussianReal 0 1) := by
  have h_bdd : ∀ z, ‖z * A.indicator (1 : ℝ → ℝ) z‖ ≤ ‖z‖ := by
    intro z
    simp only [Set.indicator, Pi.one_apply, norm_eq_abs]
    split_ifs with h
    · simp only [mul_one, le_refl]
    · simp only [mul_zero, abs_zero, abs_nonneg]
  have h_meas : AEStronglyMeasurable (fun z => z * A.indicator (1 : ℝ → ℝ) z)
      (gaussianReal 0 1) := by
    apply AEStronglyMeasurable.mul
    · exact measurable_id.aestronglyMeasurable
    · exact (measurable_one.indicator hA).aestronglyMeasurable
  have h_id_int : Integrable (fun z => z) (gaussianReal 0 1) := integrable_id_gaussianReal01
  exact h_id_int.mono h_meas (Filter.Eventually.of_forall h_bdd)

/-- For a measurable set `B ⊆ {z < t}`, `∫_B z dγ ≤ t · γ(B)`, since `z ≤ t` on `B`. -/
lemma integral_id_indicator_le_mul_measureReal_of_subset_Iio
    (B : Set ℝ) (hB : MeasurableSet B) (t : ℝ) (hBt : B ⊆ Set.Iio t) :
    ∫ z, z * B.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
    t * (gaussianReal 0 1).real B := by
  have h_bound : ∀ z ∈ B, z ≤ t := fun z hz => le_of_lt (hBt hz)
  have h_eq : ∫ z, z * B.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z in B, z ∂(gaussianReal 0 1) := by
    rw [← MeasureTheory.integral_indicator hB]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    simp only [Set.indicator, Pi.one_apply]
    split_ifs with h <;> ring
  rw [h_eq]
  calc ∫ z in B, z ∂(gaussianReal 0 1)
      ≤ ∫ _ in B, t ∂(gaussianReal 0 1) := by
        apply MeasureTheory.setIntegral_mono_on integrable_id_gaussianReal01.integrableOn
          MeasureTheory.integrableOn_const hB h_bound
    _ = t * (gaussianReal 0 1).real B := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-- For a measurable set `B ⊆ {z ≥ t}`, `t · γ(B) ≤ ∫_B z dγ`, since `z ≥ t` on `B`. -/
lemma mul_measureReal_le_integral_id_indicator_of_subset_Ici
    (B : Set ℝ) (hB : MeasurableSet B) (t : ℝ) (hBt : B ⊆ Set.Ici t) :
    t * (gaussianReal 0 1).real B ≤
    ∫ z, z * B.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
  have h_bound : ∀ z ∈ B, t ≤ z := fun z hz => hBt hz
  have h_eq : ∫ z, z * B.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z in B, z ∂(gaussianReal 0 1) := by
    rw [← MeasureTheory.integral_indicator hB]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    simp only [Set.indicator, Pi.one_apply]
    split_ifs with h <;> ring
  rw [h_eq]
  calc t * (gaussianReal 0 1).real B
      = ∫ _ in B, t ∂(gaussianReal 0 1) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in B, z ∂(gaussianReal 0 1) := by
        apply MeasureTheory.setIntegral_mono_on MeasureTheory.integrableOn_const
          integrable_id_gaussianReal01.integrableOn hB h_bound

/-- If `γ(A) = γ(H)` for measurable `A, H`, then `γ(A \ H) = γ(H \ A)`. -/
lemma measureReal_sdiff_eq_of_measureReal_eq
    (A H : Set ℝ) (hA : MeasurableSet A) (hH : MeasurableSet H)
    (h_eq : (gaussianReal 0 1).real A = (gaussianReal 0 1).real H) :
    (gaussianReal 0 1).real (A \ H) = (gaussianReal 0 1).real (H \ A) := by
  -- `γ(A ∩ H) + γ(A \ H) = γ(A)` and `γ(H ∩ A) + γ(H \ A) = γ(H)`.
  have h1 : (gaussianReal 0 1).real (A ∩ H) + (gaussianReal 0 1).real (A \ H) =
      (gaussianReal 0 1).real A :=
    MeasureTheory.measureReal_inter_add_sdiff hH (MeasureTheory.measure_ne_top _ _)
  have h2 : (gaussianReal 0 1).real (H ∩ A) + (gaussianReal 0 1).real (H \ A) =
      (gaussianReal 0 1).real H :=
    MeasureTheory.measureReal_inter_add_sdiff hA (MeasureTheory.measure_ne_top _ _)
  have h_inter_comm : (gaussianReal 0 1).real (A ∩ H) = (gaussianReal 0 1).real (H ∩ A) := by
    congr 1
    exact Set.inter_comm A H
  linarith

/-- The one-dimensional rearrangement inequality: if a measurable `A` has the same Gaussian
measure as the halfspace `H = {z ≥ t}`, then `∫_A z dγ ≤ ∫_H z dγ`. -/
lemma integral_id_indicator_le_integral_halfspace
    (A : Set ℝ) (hA : MeasurableSet A) (t : ℝ)
    (h_eq : (gaussianReal 0 1).real A = (gaussianReal 0 1).real (Set.Ici t)) :
    ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
    ∫ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
  set H := Set.Ici t with hH_def
  have hH : MeasurableSet H := measurableSet_Ici
  have hAcap : MeasurableSet (A ∩ H) := hA.inter hH
  have hAdiff : MeasurableSet (A \ H) := hA.diff hH
  have hHdiff : MeasurableSet (H \ A) := hH.diff hA
  -- Split `A = (A ∩ H) ∪ (A \ H)` and `H = (A ∩ H) ∪ (H \ A)`.
  have h_A_split : ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z, z * (A ∩ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) +
      ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    have h_ind : ∀ z, A.indicator (1 : ℝ → ℝ) z =
        (A ∩ H).indicator (1 : ℝ → ℝ) z + (A \ H).indicator (1 : ℝ → ℝ) z := by
      intro z
      simp only [Set.indicator, Pi.one_apply, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hzA : z ∈ A <;> by_cases hzH : z ∈ H <;> simp [hzA, hzH]
    simp_rw [h_ind, mul_add]
    rw [MeasureTheory.integral_add]
    · exact integrable_id_mul_indicator _ hAcap
    · exact integrable_id_mul_indicator _ hAdiff
  have h_H_split : ∫ z, z * H.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z, z * (A ∩ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) +
      ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    have h_ind : ∀ z, H.indicator (1 : ℝ → ℝ) z =
        (A ∩ H).indicator (1 : ℝ → ℝ) z + (H \ A).indicator (1 : ℝ → ℝ) z := by
      intro z
      simp only [Set.indicator, Pi.one_apply, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hzA : z ∈ A <;> by_cases hzH : z ∈ H <;> simp [hzA, hzH]
    simp_rw [h_ind, mul_add]
    rw [MeasureTheory.integral_add]
    · exact integrable_id_mul_indicator _ hAcap
    · exact integrable_id_mul_indicator _ hHdiff
  -- The `A ∩ H` terms cancel.
  rw [h_A_split, h_H_split]
  suffices h_key : ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
      ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) by
    linarith
  -- `A \ H ⊆ {z < t}`, `H \ A ⊆ {z ≥ t}`, and `γ(A \ H) = γ(H \ A)`.
  have h_Adiff_subset : A \ H ⊆ Set.Iio t := by
    intro z ⟨_, hznotH⟩
    simp only [hH_def, Set.mem_Ici, not_le] at hznotH
    exact hznotH
  have h_Hdiff_subset : H \ A ⊆ Set.Ici t := by
    intro z ⟨hzH, _⟩
    exact hzH
  have h_sdiff_eq : (gaussianReal 0 1).real (A \ H) = (gaussianReal 0 1).real (H \ A) :=
    measureReal_sdiff_eq_of_measureReal_eq A H hA hH h_eq
  -- `∫_{A \ H} z dγ ≤ t γ(A \ H) = t γ(H \ A) ≤ ∫_{H \ A} z dγ`.
  calc ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1)
      ≤ t * (gaussianReal 0 1).real (A \ H) :=
        integral_id_indicator_le_mul_measureReal_of_subset_Iio _ hAdiff t h_Adiff_subset
    _ = t * (gaussianReal 0 1).real (H \ A) := by rw [h_sdiff_eq]
    _ ≤ ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) :=
        mul_measureReal_le_integral_id_indicator_of_subset_Ici _ hHdiff t h_Hdiff_subset

/-- The one-dimensional rearrangement inequality, lower version: if a measurable `A` has the
same Gaussian measure as the halfspace `H = {z ≤ s}`, then `∫_H z dγ ≤ ∫_A z dγ`. -/
lemma integral_halfspace_le_integral_id_indicator
    (A : Set ℝ) (hA : MeasurableSet A) (s : ℝ)
    (h_eq : (gaussianReal 0 1).real A = (gaussianReal 0 1).real (Set.Iic s)) :
    ∫ z, z * (Set.Iic s).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
    ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
  set H := Set.Iic s with hH_def
  have hH : MeasurableSet H := measurableSet_Iic
  have hAcap : MeasurableSet (A ∩ H) := hA.inter hH
  have hAdiff : MeasurableSet (A \ H) := hA.diff hH
  have hHdiff : MeasurableSet (H \ A) := hH.diff hA
  -- Split `A = (A ∩ H) ∪ (A \ H)` and `H = (A ∩ H) ∪ (H \ A)`.
  have h_A_split : ∫ z, z * A.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z, z * (A ∩ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) +
      ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    have h_ind : ∀ z, A.indicator (1 : ℝ → ℝ) z =
        (A ∩ H).indicator (1 : ℝ → ℝ) z + (A \ H).indicator (1 : ℝ → ℝ) z := by
      intro z
      simp only [Set.indicator, Pi.one_apply, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hzA : z ∈ A <;> by_cases hzH : z ∈ H <;> simp [hzA, hzH]
    simp_rw [h_ind, mul_add]
    rw [MeasureTheory.integral_add]
    · exact integrable_id_mul_indicator _ hAcap
    · exact integrable_id_mul_indicator _ hAdiff
  have h_H_split : ∫ z, z * H.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z, z * (A ∩ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) +
      ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    have h_ind : ∀ z, H.indicator (1 : ℝ → ℝ) z =
        (A ∩ H).indicator (1 : ℝ → ℝ) z + (H \ A).indicator (1 : ℝ → ℝ) z := by
      intro z
      simp only [Set.indicator, Pi.one_apply, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hzA : z ∈ A <;> by_cases hzH : z ∈ H <;> simp [hzA, hzH]
    simp_rw [h_ind, mul_add]
    rw [MeasureTheory.integral_add]
    · exact integrable_id_mul_indicator _ hAcap
    · exact integrable_id_mul_indicator _ hHdiff
  rw [h_A_split, h_H_split]
  -- The `A ∩ H` terms cancel.
  suffices h_key : ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
      ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) by
    linarith
  -- `H \ A ⊆ {z ≤ s}`, `A \ H ⊆ {z > s}`, and `γ(A \ H) = γ(H \ A)`.
  have h_Hdiff_subset : H \ A ⊆ Set.Iic s := by
    intro z ⟨hzH, _⟩
    exact hzH
  have h_Adiff_subset : A \ H ⊆ Set.Ioi s := by
    intro z ⟨_, hznotH⟩
    simp only [hH_def, Set.mem_Iic, not_le] at hznotH
    exact hznotH
  have h_sdiff_eq : (gaussianReal 0 1).real (A \ H) = (gaussianReal 0 1).real (H \ A) :=
    measureReal_sdiff_eq_of_measureReal_eq A H hA hH h_eq
  -- `∫_{H \ A} z dγ ≤ s γ(H \ A) = s γ(A \ H) ≤ ∫_{A \ H} z dγ`.
  have h_Hdiff_le : ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) ≤
      s * (gaussianReal 0 1).real (H \ A) := by
    have h_bound : ∀ z ∈ H \ A, z ≤ s := fun z hz => h_Hdiff_subset hz
    have h_eq_int : ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
        ∫ z in H \ A, z ∂(gaussianReal 0 1) := by
      rw [← MeasureTheory.integral_indicator hHdiff]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      simp only [Set.indicator, Pi.one_apply]
      split_ifs with h <;> ring
    rw [h_eq_int]
    calc ∫ z in H \ A, z ∂(gaussianReal 0 1)
        ≤ ∫ _ in H \ A, s ∂(gaussianReal 0 1) := by
          apply MeasureTheory.setIntegral_mono_on integrable_id_gaussianReal01.integrableOn
            MeasureTheory.integrableOn_const hHdiff h_bound
      _ = s * (gaussianReal 0 1).real (H \ A) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have h_Adiff_ge : s * (gaussianReal 0 1).real (A \ H) ≤
      ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    have h_bound : ∀ z ∈ A \ H, s < z := fun z hz => h_Adiff_subset hz
    have h_eq_int : ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
        ∫ z in A \ H, z ∂(gaussianReal 0 1) := by
      rw [← MeasureTheory.integral_indicator hAdiff]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z
      simp only [Set.indicator, Pi.one_apply]
      split_ifs with h <;> ring
    rw [h_eq_int]
    calc s * (gaussianReal 0 1).real (A \ H)
        = ∫ _ in A \ H, s ∂(gaussianReal 0 1) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A \ H, z ∂(gaussianReal 0 1) := by
          apply MeasureTheory.setIntegral_mono_on MeasureTheory.integrableOn_const
            integrable_id_gaussianReal01.integrableOn hAdiff
          intro z hz
          exact le_of_lt (h_bound z hz)
  calc ∫ z, z * (H \ A).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1)
      ≤ s * (gaussianReal 0 1).real (H \ A) := h_Hdiff_le
    _ = s * (gaussianReal 0 1).real (A \ H) := by rw [← h_sdiff_eq]
    _ ≤ ∫ z, z * (A \ H).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := h_Adiff_ge

/-- The standard normal density is continuous. -/
lemma stdNormalPDF_continuous : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  apply Continuous.mul
  · exact continuous_const
  · apply Continuous.comp continuous_exp
    apply Continuous.div_const
    exact ((continuous_pow 2).neg)
end Gaussian
