import ForMathlib.MeasureTheory.FiniteMoments
import Gaussian.Measure.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Finite moments for Gaussian polynomials

The coordinates of a standard Gaussian vector have all finite moments. This gives the same
property for any polynomial in those coordinates, with real or complex coefficients.
-/
namespace Gaussian

open MeasureTheory ProbabilityTheory

open scoped ENNReal

theorem coord_mem_finiteMomentSubalgebra_gaussianPi {n : ℕ} (i : Fin n) :
    (fun z : Fin n → ℝ => z i) ∈ finiteMomentSubalgebra (gaussianPi n) := by
  intro p hp
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i)

theorem complexCoord_mem_finiteMomentSubalgebra_gaussianPi {n : ℕ} (i : Fin n) :
    (fun z : Fin n → ℝ => (z i : ℂ)) ∈ finiteMomentSubalgebra (gaussianPi n) := by
  intro p hp
  refine (coord_mem_finiteMomentSubalgebra_gaussianPi i p hp).of_le
    (Complex.continuous_ofReal.comp (continuous_apply i)).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by simp

/-- A real polynomial in standard Gaussian coordinates is in every finite `Lᵖ`. -/
theorem memLp_eval_mvPolynomial_gaussianPi {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : Fin n → ℝ => P.eval z) p (gaussianPi n) :=
  eval_mem_finiteMomentSubalgebra coord_mem_finiteMomentSubalgebra_gaussianPi P p hp

/-- The same finite-moment bound for polynomials with complex coefficients. -/
theorem memLp_eval_complexMvPolynomial_gaussianPi {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : Fin n → ℝ => P.eval (fun i => (z i : ℂ))) p (gaussianPi n) :=
  eval_mem_finiteMomentSubalgebra complexCoord_mem_finiteMomentSubalgebra_gaussianPi P p hp

end Gaussian
