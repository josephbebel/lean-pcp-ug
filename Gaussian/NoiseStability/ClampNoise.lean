import Gaussian.NoiseStability.Clamped
open Finset

namespace Gaussian

open BigOperators Real MeasureTheory Classical

variable {n : ℕ}

/-!
# Clamping preserves Gaussian noise stability

If `f` lies outside `[0, 1]` with Gaussian probability at most `ε` and is within `1` of its
clamp, then clamping `f` to `[0, 1]` changes its Gaussian noise stability by at most `4ε`
(equation (3) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*). The proof
reduces to `gaussian_clamp_preserves_noise_L1`.
-/

/-- **Clamping preserves Gaussian noise stability**, equation (3) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*. Let `0 < ρ < 1`, `ε > 0` and `f` measurable with
`|f - clamp f| ≤ 1` everywhere (equivalently `f ∈ [-1, 2]`) and `Pr[f ∉ [0, 1]] ≤ ε`. Then
`|Stab_ρ(f) - Stab_ρ(clamp f)| ≤ 4ε`.

Proof. The error `h = f - clamp f` vanishes where `f ∈ [0, 1]` and has `|h| ≤ 1`, so
`E[|h|] ≤ ε` and `E[h²] ≤ E[|h|] ≤ ε`. `gaussian_clamp_preserves_noise_L1` then bounds the
difference by `ε + 2ε = 3ε ≤ 4ε`. -/
theorem gaussian_clamp_preserves_noise
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ρ ε : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 < ε)
    (hf_meas : Measurable f)
    (hf_bdd : ∀ x, |f x - clampFunction f x| ≤ 1)
    (h_nearly_bounded : gaussianMean n (fun x => if f x < 0 ∨ f x > 1 then 1 else 0) ≤ ε) :
    |gaussianNoiseStability n ρ f - gaussianNoiseStability n ρ (clampFunction f)| ≤ 4 * ε := by
  -- `h = f - clamp f` is the clamping error.
  let h := fun x => f x - clampFunction f x
  let g := clampFunction f
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hg_meas : Measurable g := by
    unfold g clampFunction clamp01
    exact measurable_const.max (hf_meas.min measurable_const)
  have hh_meas : Measurable h := hf_meas.sub hg_meas

  have clamp01_of_mem_Icc : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → clamp01 y = y := fun y hy0 hy1 => by
    unfold clamp01
    rw [min_eq_left hy1, max_eq_right hy0]

  -- `h` vanishes where `f ∈ [0, 1]` and `|h| ≤ 1`, so `1_{f ∉ [0,1]}` dominates `|h|`.
  have h_indicator_bound : ∀ x, |h x| ≤ (if f x < 0 ∨ f x > 1 then (1 : ℝ) else 0) := fun x => by
    by_cases hbad : f x < 0 ∨ f x > 1
    · simp only [hbad, ↓reduceIte]
      exact hf_bdd x
    · -- f x ∈ [0,1], so h x = 0
      push Not at hbad
      have hclamp : clampFunction f x = f x := by
        unfold clampFunction
        exact clamp01_of_mem_Icc (f x) hbad.1 hbad.2
      simp only [h, hclamp, sub_self, abs_zero]
      have hcond_false : ¬(f x < 0 ∨ f x > 1) := by
        push Not; exact ⟨hbad.1, hbad.2⟩
      simp only [hcond_false, ↓reduceIte, le_refl]

  -- L¹ bound: E[|h|] ≤ E[1_{bad}] ≤ ε (using integral monotonicity)
  have hL1 : gaussianMean n (fun x => |h x|) ≤ ε := by
    have hmono : gaussianMean n (fun x => |h x|) ≤
        gaussianMean n (fun x => if f x < 0 ∨ f x > 1 then (1 : ℝ) else 0) := by
      unfold gaussianMean
      apply MeasureTheory.integral_mono
      · -- |h| is integrable (bounded by 1)
        apply MeasureTheory.Integrable.of_bound (C := 1)
        · simpa only [Real.norm_eq_abs] using hh_meas.norm.aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x; simp only [Real.norm_eq_abs, abs_abs]; exact hf_bdd x
      · -- indicator is integrable (bounded by 1)
        apply MeasureTheory.Integrable.of_bound (C := 1)
        · apply Measurable.aestronglyMeasurable
          apply Measurable.ite
          · exact MeasurableSet.union (hf_meas (measurableSet_Iio (a := (0 : ℝ))))
              (hf_meas (measurableSet_Ioi (a := (1 : ℝ))))
          · exact measurable_const
          · exact measurable_const
        · apply Filter.Eventually.of_forall
          intro x; simp only [Real.norm_eq_abs]
          split_ifs <;> simp
      · exact h_indicator_bound
    linarith [hmono, h_nearly_bounded]

  -- `L²` bound: `E[h²] ≤ E[|h|] ≤ ε`, since `|h| ≤ 1` implies `h² ≤ |h|`.
  have h_sq_le_abs : ∀ x, (h x)^2 ≤ |h x| := fun x => by
    have hbdd := hf_bdd x
    have habs_le_1 : |h x| ≤ 1 := hbdd
    calc (h x)^2 = |h x|^2 := by rw [sq_abs]
      _ = |h x| * |h x| := sq (|h x|)
      _ ≤ |h x| * 1 := mul_le_mul_of_nonneg_left habs_le_1 (abs_nonneg _)
      _ = |h x| := mul_one _

  have hL2 : gaussianMean n (fun x => (h x)^2) ≤ ε := by
    have hmono : gaussianMean n (fun x => (h x)^2) ≤ gaussianMean n (fun x => |h x|) := by
      unfold gaussianMean
      apply MeasureTheory.integral_mono
      · -- h² is integrable (bounded by 1)
        apply MeasureTheory.Integrable.of_bound (C := 1)
        · exact (hh_meas.pow_const 2).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x; simp only [Real.norm_eq_abs]
          calc |h x ^ 2| = (h x)^2 := abs_sq (h x)
            _ ≤ |h x| := h_sq_le_abs x
            _ ≤ 1 := hf_bdd x
      · -- |h| is integrable
        apply MeasureTheory.Integrable.of_bound (C := 1)
        · simpa only [Real.norm_eq_abs] using hh_meas.norm.aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x; simp only [Real.norm_eq_abs, abs_abs]; exact hf_bdd x
      · exact h_sq_le_abs
    linarith [hmono, hL1]

  -- Integrability: bounded measurable functions are integrable for a probability measure.
  have hh_int : MeasureTheory.Integrable h γn := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact hh_meas.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      simp only [Real.norm_eq_abs]
      exact hf_bdd x

  have hh_L2 : MeasureTheory.Integrable (fun x => (h x)^2) γn := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact (hh_meas.pow_const 2).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      simp only [Real.norm_eq_abs]
      calc |h x ^ 2| = (h x)^2 := abs_sq (h x)
        _ ≤ |h x| := h_sq_le_abs x
        _ ≤ 1 := hf_bdd x

  have hmain := gaussian_clamp_preserves_noise_L1 n f ρ hρ hf_meas ε hL1 ε hL2 hh_int hh_L2
  calc |gaussianNoiseStability n ρ f - gaussianNoiseStability n ρ g|
      ≤ ε + 2 * ε := hmain
    _ = 3 * ε := by ring
    _ ≤ 4 * ε := by linarith

end Gaussian
