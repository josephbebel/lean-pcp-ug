import Grassmann.BilinearForms.Fano.PlaneIncidence
import Grassmann.BilinearForms.Localization.RowSliceRobustness
import Grassmann.BilinearForms.Localization.TwoPlaneProjection
import Probability.Average.Pointwise

/-!
# Affine two-row coordinates for the seven Fano planes

For `p = 3` the argument works with the seven two-dimensional subspaces `fanoPlane n = n^⊥` of
`F₂³`, one for each nonzero normal `n`. This file fixes an injective two-row frame
`fanoPlaneFrame n : F₂^{3×2}` with image `fanoPlane n` for each of them, and specializes the
two-row robustness bound `generalizedCrossDistance_rowAffineRestriction_le` to the resulting
seven families of affine `2 × q` restrictions `X ↦ g (T₀ + U X)`. The main result
`fanoAverageAffineGeneralizedCrossDistance_le` bounds the average distance of these restrictions
to generalized crosses by `300 · (42 · highRankTail g)^{1/4}`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



noncomputable instance : Nonempty (NonzeroVector 3) :=
  Fintype.card_pos_iff.mp (by
    rw [card_nonzeroVector_three]
    norm_num)

/-- A linear isomorphism `F₂² ≃ fanoPlane n`, giving coordinates on a Fano plane. -/
def fanoPlaneCoordinateEquiv (n : NonzeroVector 3) :
    (Fin 2 → F2) ≃ₗ[F2] fanoPlane n := by
  let instFanoPlaneAddCommGroup : AddCommGroup (fanoPlane n) :=
    Module.addCommMonoidToAddCommGroup F2
  let instFanoPlaneFree : Module.Free F2 (fanoPlane n) :=
    Module.Free.of_divisionRing F2 (fanoPlane n)
  apply LinearEquiv.ofFinrankEq
  rw [Module.finrank_fintype_fun_eq_card, finrank_fanoPlane]
  simp

/-- The coordinate inclusion of a Fano plane into the ambient three-row
space. -/
def fanoPlaneCoordinateEmbedding (n : NonzeroVector 3) :
    (Fin 2 → F2) →ₗ[F2] (Fin 3 → F2) :=
  (fanoPlane n).subtype.comp (fanoPlaneCoordinateEquiv n).toLinearMap

/-- Fano-plane coordinate inclusion is injective. -/
theorem fanoPlaneCoordinateEmbedding_injective (n : NonzeroVector 3) :
    Function.Injective (fanoPlaneCoordinateEmbedding n) :=
  (fanoPlane n).injective_subtype.comp (fanoPlaneCoordinateEquiv n).injective

/-- The `3 × 2` matrix of the coordinate inclusion `fanoPlaneCoordinateEmbedding n`. -/
def fanoPlaneFrameMatrix (n : NonzeroVector 3) : MatrixSpace 3 2 :=
  LinearMap.toMatrix' (fanoPlaneCoordinateEmbedding n)

/-- The injective two-row frame of the Fano plane with normal `n`: the matrix
`fanoPlaneFrameMatrix n` together with the injectivity of `z ↦ U z`. -/
def fanoPlaneFrame (n : NonzeroVector 3) : InjectiveTwoRowMap 3 := by
  refine ⟨fanoPlaneFrameMatrix n, ?_⟩
  intro x y hxy
  apply fanoPlaneCoordinateEmbedding_injective n
  rw [← LinearMap.toMatrix'_mulVec (fanoPlaneCoordinateEmbedding n) x]
  rw [← LinearMap.toMatrix'_mulVec (fanoPlaneCoordinateEmbedding n) y]
  exact hxy

/-- Lifting local row coordinates through the chosen frame is exactly the
coordinate inclusion into the Fano plane. -/
theorem twoRowVectorLift_fanoPlaneFrame (n : NonzeroVector 3)
    (z : Fin 2 → F2) :
    twoRowVectorLift (fanoPlaneFrame n) z =
      fanoPlaneCoordinateEmbedding n z := by
  unfold twoRowVectorLift fanoPlaneFrame fanoPlaneFrameMatrix columnReadout
  exact LinearMap.toMatrix'_mulVec (fanoPlaneCoordinateEmbedding n) z

/-- Every vector lifted through the chosen frame lies in its Fano plane. -/
theorem twoRowVectorLift_fanoPlaneFrame_mem (n : NonzeroVector 3)
    (z : Fin 2 → F2) :
    twoRowVectorLift (fanoPlaneFrame n) z ∈ fanoPlane n := by
  rw [twoRowVectorLift_fanoPlaneFrame]
  exact (fanoPlaneCoordinateEquiv n z).property

/-- The coordinate inclusion has image exactly the Fano plane with normal `n`. -/
theorem range_fanoPlaneCoordinateEmbedding (n : NonzeroVector 3) :
    LinearMap.range (fanoPlaneCoordinateEmbedding n) = fanoPlane n := by
  apply le_antisymm
  · intro y hy
    obtain ⟨z, rfl⟩ := hy
    exact (fanoPlaneCoordinateEquiv n z).property
  · intro y hy
    let yPlane : fanoPlane n := ⟨y, hy⟩
    refine ⟨(fanoPlaneCoordinateEquiv n).symm yPlane, ?_⟩
    change ((fanoPlaneCoordinateEquiv n)
      ((fanoPlaneCoordinateEquiv n).symm yPlane) : Fin 3 → F2) = y
    simp [yPlane]

/-- The image of the frame matrix `fanoPlaneFrame n` is the Fano plane with normal `n`. -/
theorem range_fanoPlaneFrame (n : NonzeroVector 3) :
    LinearMap.range (fanoPlaneFrame n).1.mulVecLin = fanoPlane n := by
  rw [show (fanoPlaneFrame n).1.mulVecLin =
      fanoPlaneCoordinateEmbedding n by
    apply LinearMap.ext
    intro z
    exact twoRowVectorLift_fanoPlaneFrame n z]
  exact range_fanoPlaneCoordinateEmbedding n

/-- Average, over the seven Fano planes `n` and all base points `T₀`, of the distance from the
affine restriction `X ↦ g (T₀ + U X)`, `U = fanoPlaneFrame n`, to the generalized crosses on
`F₂^{2×q}`. -/
def fanoAverageAffineGeneralizedCrossDistance {q : ℕ}
    (g : MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun T₀ : MatrixSpace 3 q ↦
      generalizedCrossDistance
        (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)))

/-- The Fano-plane affine-local distance is nonnegative. -/
theorem fanoAverageAffineGeneralizedCrossDistance_nonneg {q : ℕ}
    (g : MatrixSpace 3 q → Sign) :
    0 ≤ fanoAverageAffineGeneralizedCrossDistance g := by
  unfold fanoAverageAffineGeneralizedCrossDistance
  apply Probability.avg_nonneg
  intro n
  apply Probability.avg_nonneg
  intro T₀
  exact generalizedCrossDistance_nonneg _

/-- Average, over the seven Fano planes `n` and all base points `T₀`, of the rank-at-least-two
Fourier mass of the affine restriction `X ↦ g (T₀ + U X)`, `U = fanoPlaneFrame n`. -/
def fanoAverageAffineLocalTail {q : ℕ}
    (g : MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun T₀ : MatrixSpace 3 q ↦
      rowAffineLocalTail g T₀ (fanoPlaneFrame n).1))

/-- The average affine Fano-plane tail is nonnegative. -/
theorem fanoAverageAffineLocalTail_nonneg {q : ℕ}
    (g : MatrixSpace 3 q → Sign) :
    0 ≤ fanoAverageAffineLocalTail g := by
  unfold fanoAverageAffineLocalTail
  apply Probability.avg_nonneg
  intro n
  apply Probability.avg_nonneg
  intro T₀
  unfold rowAffineLocalTail
  exact highRankTail_nonneg _

/-- Selecting one frame for each Fano plane from the forty-two ordered
injective two-row maps loses at most a factor `42` in average local tail. -/
theorem fanoAverageAffineLocalTail_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign) :
    fanoAverageAffineLocalTail g ≤
      42 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let : Nonempty (InjectiveTwoRowMap 3) :=
    nonempty_injectiveTwoRowMap 3 (by norm_num)
  let frameTail : InjectiveTwoRowMap 3 → ℝ := fun U ↦
    Probability.avg (fun T₀ : MatrixSpace 3 q ↦ rowAffineLocalTail g T₀ U.1)
  have hframeNonneg : ∀ U, 0 ≤ frameTail U := by
    intro U
    unfold frameTail
    apply Probability.avg_nonneg
    intro T₀
    unfold rowAffineLocalTail
    exact highRankTail_nonneg _
  have hglobal := avg_avg_rowAffineLocalTail_le g (by norm_num : 2 ≤ 3)
  have hcard : Fintype.card (InjectiveTwoRowMap 3) = 42 := by
    rw [card_injectiveTwoRowMap 3 (by norm_num)]
    norm_num
  have hframe : ∀ n : NonzeroVector 3,
      frameTail (fanoPlaneFrame n) ≤ 42 * Probability.avg frameTail := by
    intro n
    have hselect := Probability.value_le_card_mul_avg_of_nonneg
      frameTail hframeNonneg (fanoPlaneFrame n)
    rw [hcard] at hselect
    norm_num at hselect ⊢
    exact hselect
  unfold fanoAverageAffineLocalTail
  change Probability.avg (fun n : NonzeroVector 3 ↦
    frameTail (fanoPlaneFrame n)) ≤ _
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        frameTail (fanoPlaneFrame n)) ≤
        Probability.avg (fun _n : NonzeroVector 3 ↦ 42 * Probability.avg frameTail) := by
      apply Probability.avg_le_avg
      exact hframe
    _ = 42 * Probability.avg frameTail := Probability.avg_const _
    _ ≤ 42 * highRankTail (fun T ↦ (g T : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hglobal (by norm_num)

/-- The two-row robustness bound averaged over the seven Fano-plane frames: the average distance
of the affine restrictions to generalized crosses is at most `300 · (42 · highRankTail g)^{1/4}`.
The factor `42` from choosing one frame per plane appears inside the fourth root. -/
theorem fanoAverageAffineGeneralizedCrossDistance_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign) :
    fanoAverageAffineGeneralizedCrossDistance g ≤
      300 * Real.sqrt (Real.sqrt
        (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  let localTail : NonzeroVector 3 → MatrixSpace 3 q → ℝ := fun n T₀ ↦
    rowAffineLocalTail g T₀ (fanoPlaneFrame n).1
  have hlocalTailNonneg : ∀ n T₀, 0 ≤ localTail n T₀ := by
    intro n T₀
    unfold localTail rowAffineLocalTail
    exact highRankTail_nonneg _
  have hJensen := avg_avg_sqrt_sqrt_le_sqrt_sqrt_avg_avg
    localTail hlocalTailNonneg
  have htail := fanoAverageAffineLocalTail_le g
  calc
    fanoAverageAffineGeneralizedCrossDistance g ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun T₀ : MatrixSpace 3 q ↦
            300 * Real.sqrt (Real.sqrt (localTail n T₀)))) := by
      unfold fanoAverageAffineGeneralizedCrossDistance
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro T₀
      exact generalizedCrossDistance_rowAffineRestriction_le
        g T₀ (fanoPlaneFrame n).1
    _ = 300 * Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun T₀ : MatrixSpace 3 q ↦
          Real.sqrt (Real.sqrt (localTail n T₀)))) := by
      simp_rw [Probability.avg_mul_left]
    _ ≤ 300 * Real.sqrt (Real.sqrt
        (Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (localTail n)))) := by
      exact mul_le_mul_of_nonneg_left hJensen (by norm_num)
    _ ≤ 300 * Real.sqrt (Real.sqrt
        (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      apply Real.sqrt_le_sqrt
      change fanoAverageAffineLocalTail g ≤ _
      exact htail

end
end Grassmann.BilinearForms
