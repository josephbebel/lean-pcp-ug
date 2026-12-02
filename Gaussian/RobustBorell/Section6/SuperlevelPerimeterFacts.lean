import Gaussian.RobustBorell.Epigraph.LevelSetMeasurability
import Gaussian.Perimeter.Coarea.Basic
import Gaussian.Perimeter.Coarea.Strict

/-!
# The perimeter of strict superlevel sets

`section6SuperlevelPerimeterTerm f u` is the Gaussian perimeter of the strict superlevel set
`{f > u}`, as a real number. For a `C¹` function `f` with values in `[0,1]` and `‖∇f‖` integrable,
it is integrable in `u` over `(0,1]`, finite for almost every `u`, and its integral over `(0,1]` is
at most `E‖∇f‖` (coarea formula).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- The function `u ↦ Per_γ({f > u})`, the Gaussian perimeter of the strict superlevel set of `f`
at level `u`, converted to a real number (an infinite perimeter becomes `0`). -/
def section6SuperlevelPerimeterTerm
    (f : (Fin n → ℝ) → ℝ) : ℝ → ℝ :=
  fun u : ℝ => (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)).toReal

lemma section6SuperlevelPerimeterTerm_integrableOn_of_contDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n)) :
    MeasureTheory.IntegrableOn
      (section6SuperlevelPerimeterTerm (n := n) f) (Set.Ioc (0 : ℝ) 1) := by
  have hlin_strict :
      (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_of_contDiff
      (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
  have hmeas_strict :
      Measurable (fun u : ℝ =>
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
  change MeasureTheory.Integrable
    (fun t => (gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f t)).toReal)
    (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
  simpa [MeasureTheory.IntegrableOn, section6SuperlevelPerimeterTerm] using
    (integrable_toReal_gaussianPerimeter_superlevel_of_lintegral_ne_top
      (n := n) (u := f) hmeas_strict hlin_strict)

lemma section6SuperlevelPerimeterTerm_ae_ne_top_of_contDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n)) :
    ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
      gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u) ≠ ⊤ := by
  have hlin_strict :
      (∫⁻ u in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) ≠ ⊤ :=
    strictCoareaIoc_hlin_strict_of_contDiff
      (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
  have hmeas_strict :
      Measurable (fun u : ℝ =>
        gaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) :=
    strictCoareaIoc_hmeas_strict_of_contDiff
      (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int
  exact ae_gaussianPerimeter_superlevel_ne_top_of_lintegral_ne_top
    (n := n) (u := f) hmeas_strict hlin_strict

/-- Coarea inequality: for a `C¹` function `f` with values in `[0,1]` and integrable `‖∇f‖`,
`∫_{(0,1]} Per_γ({f > u}) du ≤ E‖∇f‖`. -/
lemma section6SuperlevelPerimeterTerm_integral_le_grad_of_contDiff
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 1 f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => l2Norm (n := n) (fun i => gradient' f x i))
        (gaussianPi n)) :
    (∫ u in Set.Ioc (0 : ℝ) 1, section6SuperlevelPerimeterTerm (n := n) f u) ≤
      ∫ x : Fin n → ℝ, l2Norm (n := n) (fun i => gradient' f x i) ∂(gaussianPi n) := by
  simpa [section6SuperlevelPerimeterTerm] using
    (strictCoareaIoc_integral
      (n := n) (u := f) hf_meas hf_smooth hf01 hf_grad_int)

end

end Gaussian.RobustBorell
