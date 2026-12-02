import Grassmann.BilinearForms.Fano.Affine.PlaneCrossStructure
import Grassmann.BilinearForms.Fano.OverlapAgreement

/-!
# Agreement of the selected affine Fano-plane crosses

This file turns the synchronized point labels into agreement estimates for the seven fixed
`Cross 2 q` descriptions, one per Fano plane. The triangle inequality gives pairwise consistency
on every common Fano overlap, and the finite Fano medoid decoder
(`fanoPlanePointSketchDecodingError_le_pairwise`) then produces one row sketch per Fano point.
Both errors are at most `1200 * √√(42 * highRankTail g)` for suitable local crosses.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The overlap sketch that the fixed selected cross of plane `n` assigns to its point `x`; as `x`
ranges over the three points of `n`, these are the plane's three overlap sketches. -/
def fanoAffineSelectedOverlapFamily {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : FanoRowSketch q :=
  fanoAffineSelectedPlaneOverlapSketch localCross n x

/-- Pairwise disagreement of the fixed selected plane crosses is at most
twice their average distance to the synchronized point labels. -/
theorem fanoAffineSelectedOverlapPairwiseDisagreement_le {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAveragePairwiseSketchDisagreement
        (fanoAffineSelectedOverlapFamily localCross) ≤
      2 * fanoAffineSelectedPlanePointSketchError localCross := by
  unfold fanoAveragePairwiseSketchDisagreement
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        fanoPointPairwiseSketchDisagreement
          (fanoAffineSelectedOverlapFamily localCross) x) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            hammingDistance
              (fanoLocalLabelAtPoint
                (fanoAffineSelectedOverlapFamily localCross) x n)
              (fanoAffineSynchronizedPointSketch localCross x))) := by
      apply Probability.avg_le_avg
      intro x
      exact fanoPoint_pairwiseSketchDisagreement_le_anchor
        (fanoAffineSelectedOverlapFamily localCross) x
        (fanoAffineSynchronizedPointSketch localCross x)
    _ = 2 * Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            hammingDistance
              (fanoLocalLabelAtPoint
                (fanoAffineSelectedOverlapFamily localCross) x n)
              (fanoAffineSynchronizedPointSketch localCross x))) := by
      rw [Probability.avg_mul_left]
    _ = 2 * fanoAffineSelectedPlanePointSketchError localCross := by
      unfold fanoAffineSelectedPlanePointSketchError
        fanoAffineSelectedOverlapFamily fanoLocalLabelAtPoint
      rw [avg_avg_fanoIncidence_comm]

/-- The finite Fano medoid decoder applied to the fixed plane crosses loses at
most a factor of two relative to their synchronized point-label error. -/
theorem fanoAffineSelectedOverlapDecodingError_le {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoPlanePointSketchDecodingError
        (fanoAffineSelectedOverlapFamily localCross) ≤
      2 * fanoAffineSelectedPlanePointSketchError localCross := by
  exact (fanoPlanePointSketchDecodingError_le_pairwise
    (fanoAffineSelectedOverlapFamily localCross)).trans
      (fanoAffineSelectedOverlapPairwiseDisagreement_le localCross)

/-- There are local crosses whose seven fixed selected crosses have average pairwise overlap
disagreement at most `1200 * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_selectedOverlapPairwiseDisagreement_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAveragePairwiseSketchDisagreement
          (fanoAffineSelectedOverlapFamily localCross) ≤
        1200 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_selectedPlanePointSketchError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAveragePairwiseSketchDisagreement
        (fanoAffineSelectedOverlapFamily localCross) ≤
        2 * fanoAffineSelectedPlanePointSketchError localCross :=
      fanoAffineSelectedOverlapPairwiseDisagreement_le localCross
    _ ≤ 2 * (600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left herror (by norm_num)
    _ = 1200 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

/-- There are local crosses for which the medoid decoding error of the seven fixed selected
crosses is at most `1200 * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_selectedOverlapDecodingError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoPlanePointSketchDecodingError
          (fanoAffineSelectedOverlapFamily localCross) ≤
        1200 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_selectedPlanePointSketchError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoPlanePointSketchDecodingError
        (fanoAffineSelectedOverlapFamily localCross) ≤
        2 * fanoAffineSelectedPlanePointSketchError localCross :=
      fanoAffineSelectedOverlapDecodingError_le localCross
    _ ≤ 2 * (600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left herror (by norm_num)
    _ = 1200 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

end
end Grassmann.BilinearForms
