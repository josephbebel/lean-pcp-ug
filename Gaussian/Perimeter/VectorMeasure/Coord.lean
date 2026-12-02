import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Vector measures from coordinate signed measures

This file assembles an `ℝⁿ`-valued vector measure from `n` coordinate signed measures
(`ofCoordSignedMeasures`). It is used in `Gaussian.Perimeter.GaussGreenFromCoord` to build the
vector measure `Dχ_A` from its coordinate measures before taking its polar decomposition.
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory

noncomputable section

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}

namespace VectorMeasure

/-!
## Assemble a vector measure from coordinate signed measures
-/

/-- The vector measure `t ↦ (s i t)ᵢ` on `α` with values in `ℝⁿ`, assembled from the coordinate
signed measures `s i`. -/
def ofCoordSignedMeasures (s : Fin n → SignedMeasure α) : VectorMeasure α (Fin n → ℝ) where
  measureOf' t := fun i => s i t
  empty' := by
    funext i
    simp
  not_measurable' := by
    intro t ht
    funext i
    simpa using (s i).not_measurable ht
  m_iUnion' := by
    intro f hf₁ hf₂
    -- Coordinatewise σ-additivity; `HasSum` in `Fin n → ℝ` is pointwise.
    rw [Pi.hasSum]
    intro i
    simpa using (s i).m_iUnion hf₁ hf₂

@[simp] lemma ofCoordSignedMeasures_apply (s : Fin n → SignedMeasure α) (t : Set α) (i : Fin n) :
    ofCoordSignedMeasures (n := n) s t i = s i t := rfl

@[simp] lemma ofCoordSignedMeasures_empty (s : Fin n → SignedMeasure α) :
    ofCoordSignedMeasures (n := n) s ∅ = 0 := by
  ext i
  simp [ofCoordSignedMeasures]

end VectorMeasure

end

end Gaussian
