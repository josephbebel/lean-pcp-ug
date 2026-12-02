import Gaussian.NoiseStability.BorellDefs

/-!
# Gaussian measure of `univ` and `∅`

The standard Gaussian measure `gaussianMeasure'` gives the whole space measure `1` and the empty
set measure `0`.
-/

namespace Gaussian

/-- The Gaussian measure of the full space is one. -/
lemma gaussianMeasure'_univ (n : ℕ) : gaussianMeasure' n (Set.univ : Set (Fin n → ℝ)) = 1 := by
  simp [gaussianMeasure']

/-- The Gaussian measure of the empty set is zero. -/
lemma gaussianMeasure'_empty (n : ℕ) : gaussianMeasure' n (∅ : Set (Fin n → ℝ)) = 0 := by
  simp [gaussianMeasure']

end Gaussian
