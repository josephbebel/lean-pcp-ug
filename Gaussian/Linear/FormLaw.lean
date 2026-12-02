import Gaussian.Linear.Form
import Gaussian.Measure.Mean

/-!
# The law of an affine function of a Gaussian linear form

The Gaussian mean of `Ψ (t + ⟨a, x⟩)` depends on the coefficient vector `a` only through
`‖a‖² = ∑ aᵢ²`, since `⟨a, x⟩` is a centered Gaussian of variance `‖a‖²`.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

/-- If `∑ aᵢ² = ∑ bⱼ²`, then for measurable `Ψ` the Gaussian means of
`x ↦ Ψ (t + ∑ aᵢ xᵢ)` on `ℝᵐ` and `y ↦ Ψ (t + ∑ bⱼ yⱼ)` on `ℝⁿ` agree: both linear forms have the
law `gaussianReal 0 (∑ aᵢ²)`. -/
theorem gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
    {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ)
    (t : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ)
    (hvar : ∑ i : Fin m, (a i) ^ 2 = ∑ j : Fin n, (b j) ^ 2) :
    Gaussian.gaussianMean m (fun x => Ψ (t + ∑ i : Fin m, a i * x i))
      =
    Gaussian.gaussianMean n (fun y => Ψ (t + ∑ j : Fin n, b j * y j)) := by
  let γm : Measure (Fin m → ℝ) :=
    Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
  let γn : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let La : (Fin m → ℝ) → ℝ := fun x => ∑ i : Fin m, a i * x i
  let Lb : (Fin n → ℝ) → ℝ := fun y => ∑ j : Fin n, b j * y j
  let σa : NNReal := ⟨∑ i : Fin m, (a i) ^ 2, Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩
  let σb : NNReal := ⟨∑ j : Fin n, (b j) ^ 2, Finset.sum_nonneg (fun j _ => sq_nonneg (b j))⟩
  let F : ℝ → ℝ := fun s => Ψ (t + s)
  have hLa_meas : Measurable La := by
    refine Finset.measurable_sum _ ?_
    intro i hi
    exact measurable_const.mul (measurable_pi_apply i)
  have hLb_meas : Measurable Lb := by
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact measurable_const.mul (measurable_pi_apply j)
  have hF_meas : Measurable F := by
    exact hΨ.comp (measurable_const.add measurable_id)
  have hσ : σa = σb := by
    ext
    exact hvar
  calc
    Gaussian.gaussianMean m (fun x => Ψ (t + ∑ i : Fin m, a i * x i))
      = ∫ s : ℝ, F s ∂(γm.map La) := by
          simp [Gaussian.gaussianMean, _root_.gaussianMean, γm, La, F]
          rw [← integral_map hLa_meas.aemeasurable hF_meas.aestronglyMeasurable]
    _ = ∫ s : ℝ, F s ∂(ProbabilityTheory.gaussianReal 0 σa) := by
          rw [gaussianReal_map_linearForm]
          congr 2
    _ = ∫ s : ℝ, F s ∂(ProbabilityTheory.gaussianReal 0 σb) := by
          rw [hσ]
    _ = ∫ s : ℝ, F s ∂(γn.map Lb) := by
          rw [gaussianReal_map_linearForm]
          congr 2
    _ = Gaussian.gaussianMean n (fun y => Ψ (t + ∑ j : Fin n, b j * y j)) := by
          simp [Gaussian.gaussianMean, _root_.gaussianMean, γn, Lb, F]
          rw [← integral_map hLb_meas.aemeasurable hF_meas.aestronglyMeasurable]

end

end Gaussian
