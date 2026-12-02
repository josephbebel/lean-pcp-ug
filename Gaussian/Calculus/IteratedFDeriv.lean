import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Third iterated Fréchet derivatives

Evaluation of `iteratedFDeriv ℝ 3` as a nested third Fréchet derivative.
-/

namespace Gaussian

/-- Evaluate the third iterated derivative as the nested third Fréchet derivative. -/
lemma iteratedFDeriv_three_apply_generic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (z : E) (m : Fin 3 → E) :
    iteratedFDeriv ℝ 3 f z m =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (m 0) (m 1) (m 2) := by
  simp [iteratedFDeriv_succ_apply_right, Fin.init, Fin.last]

/-- Coordinate-space specialization of `iteratedFDeriv_three_apply_generic`, with the three
directions given as `![v₀, v₁, v₂]`. -/
lemma iteratedFDeriv_three_apply {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (v₀ v₁ v₂ : Fin n → ℝ) :
    iteratedFDeriv ℝ 3 g x ![v₀, v₁, v₂] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v₀ v₁ v₂ := by
  simpa using
    (iteratedFDeriv_three_apply_generic
      (f := g) (z := x) (m := ![v₀, v₁, v₂]))

end Gaussian
