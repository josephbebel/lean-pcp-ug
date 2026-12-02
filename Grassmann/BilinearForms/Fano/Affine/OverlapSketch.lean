import Grassmann.BilinearForms.Fano.Affine.Overlap

/-!
# One-row sketches extracted from affine Fano overlaps

For a Fano point `x` in a plane `n`, the coordinate of `x` in the chosen two-row frame is a
nonzero local direction. Translating the ambient point `T` by `x zᵀ` and the local coordinate by
the matching local rank-one matrix leaves the affine base point `T + U X` fixed, so one local
`Cross 2 q` induces a sign function of `z ∈ F₂^q`, its overlap sketch along `x`
(`fanoAffineOverlapSketch`). The average Hamming disagreement between the overlap sketches of two
planes through `x` equals their pairwise prediction disagreement, and so is bounded by
`600 · (42 · highRankTail g)^{1/4}` on average over the Fano points
(`exists_fanoAffineLocalCrosses_pairwiseOverlapSketchDisagreement_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Coordinate of a nonzero Fano-plane point in the chosen two-row frame. -/
def fanoPlanePointCoordinate (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    NonzeroVector 2 := by
  let xPlane : fanoPlane n := ⟨x.1.1, x.2⟩
  refine ⟨(fanoPlaneCoordinateEquiv n).symm xPlane, ?_⟩
  intro hzero
  have himage := congrArg
    (fun z ↦ ((fanoPlaneCoordinateEquiv n z : fanoPlane n) : Fin 3 → F2)) hzero
  have hxzero : x.1.1 = 0 := by
    simpa [xPlane] using himage
  exact x.1.2 hxzero

/-- The local coordinate of a Fano point lifts back to that point. -/
theorem twoRowVectorLift_fanoPlanePointCoordinate
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    twoRowVectorLift (fanoPlaneFrame n) (fanoPlanePointCoordinate n x).1 = x.1.1 := by
  rw [twoRowVectorLift_fanoPlaneFrame]
  unfold fanoPlanePointCoordinate fanoPlaneCoordinateEmbedding
  simp

/-- Left multiplication carries a rank-one local row matrix to the rank-one
ambient matrix in the lifted row direction. -/
theorem mul_outerProduct_eq_outerProduct_columnReadout {p q : ℕ}
    (U : MatrixSpace p 2) (u : Fin 2 → F2) (z : Fin q → F2) :
    U * outerProduct u z = outerProduct (columnReadout U u) z := by
  ext i j
  change (∑ k, U i k * (u k * z j)) = (∑ k, U i k * u k) * z j
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [mul_assoc]

/-- The chosen frame sends the local rank-one line through a Fano point to
the corresponding ambient rank-one line. -/
theorem fanoPlaneFrame_mul_pointOuterProduct {q : ℕ}
    (n : NonzeroVector 3) (x : FanoPlanePoint n) (z : Fin q → F2) :
    (fanoPlaneFrame n).1 * outerProduct (fanoPlanePointCoordinate n x).1 z =
      outerProduct x.1.1 z := by
  rw [mul_outerProduct_eq_outerProduct_columnReadout]
  change outerProduct
    (twoRowVectorLift (fanoPlaneFrame n) (fanoPlanePointCoordinate n x).1) z = _
  rw [twoRowVectorLift_fanoPlanePointCoordinate]

/-- The overlap sketch of the local cross of plane `n` along the Fano point `x`: the function
`z ↦` prediction at `T + x zᵀ` from local coordinate `X + x' zᵀ`, where `x'` is the coordinate of
`x` in the frame of `n`. -/
def fanoAffineOverlapSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x)
    (T : MatrixSpace 3 q) (X : MatrixSpace 2 q) : FanoRowSketch q :=
  fun z ↦ fanoAffinePrediction localCross n.1
    (T + outerProduct x.1 z)
    (X + outerProduct
      (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩).1 z)

/-- Along the overlap sketch the affine base point `T + U X` stays fixed and only the local
coordinate of one cross varies. -/
theorem fanoAffineOverlapSketch_eq_localCross {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x)
    (T : MatrixSpace 3 q) (X : MatrixSpace 2 q) (z : Fin q → F2) :
    fanoAffineOverlapSketch localCross x n T X z =
      localCross n.1 (T + (fanoPlaneFrame n.1).1 * X)
        (X + outerProduct
          (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩).1 z) := by
  unfold fanoAffineOverlapSketch fanoAffinePrediction
  rw [Matrix.mul_add]
  rw [fanoPlaneFrame_mul_pointOuterProduct n.1 ⟨x, n.2⟩ z]
  let line := outerProduct x.1 z
  have hline : line + line = 0 := by
    ext i j
    simp [line, f2_add_self]
  rw [show T + line + ((fanoPlaneFrame n.1).1 * X + line) =
      T + (fanoPlaneFrame n.1).1 * X by
    calc
      T + line + ((fanoPlaneFrame n.1).1 * X + line) =
          T + (fanoPlaneFrame n.1).1 * X + (line + line) := by
        abel
      _ = T + (fanoPlaneFrame n.1).1 * X := by
        rw [hline, add_zero]]

/-- Joint parameter space `(T, X, Y)` for the overlap sketches of two planes. -/
abbrev FanoAffineOverlapParameters (q : ℕ) :=
  (MatrixSpace 3 q × MatrixSpace 2 q) × MatrixSpace 2 q

/-- Translation of the ambient point and both local coordinates along the same Fano overlap
direction `x zᵀ`. -/
def fanoAffineOverlapParameterShiftEquiv {q : ℕ}
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (z : Fin q → F2) :
    FanoAffineOverlapParameters q ≃ FanoAffineOverlapParameters q :=
  Equiv.prodCongr
    (Equiv.prodCongr
      (matrixAddEquiv (outerProduct x.1 z))
      (matrixAddEquiv (outerProduct
        (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩).1 z)))
    (matrixAddEquiv (outerProduct
      (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩).1 z))

/-- Average Hamming disagreement between the overlap sketches along `x` of two independently
sampled planes through `x`. -/
def fanoAffinePointPairwiseOverlapSketchDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : FanoPlanesThroughPoint x ↦
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun Y : MatrixSpace 2 q ↦
            hammingDistance
              (fanoAffineOverlapSketch localCross x n T X)
              (fanoAffineOverlapSketch localCross x m T Y))))))

/-- For fixed planes `n, m` through `x`, the average Hamming distance between the two overlap
sketches equals the average disagreement of the point predictions. -/
theorem avg_fanoAffineOverlapSketch_hammingDistance_eq_predictionDisagreement
    {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    Probability.avg (fun T : MatrixSpace 3 q ↦
      Probability.avg (fun X : MatrixSpace 2 q ↦
        Probability.avg (fun Y : MatrixSpace 2 q ↦
          hammingDistance
            (fanoAffineOverlapSketch localCross x n T X)
            (fanoAffineOverlapSketch localCross x m T Y)))) =
      Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun Y : MatrixSpace 2 q ↦
            if fanoAffinePrediction localCross n.1 T X =
                fanoAffinePrediction localCross m.1 T Y then 0 else 1))) := by
  let disagreement : FanoAffineOverlapParameters q → ℝ := fun input ↦
    if fanoAffinePrediction localCross n.1 input.1.1 input.1.2 =
        fanoAffinePrediction localCross m.1 input.1.1 input.2 then 0 else 1
  calc
    Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun Y : MatrixSpace 2 q ↦
            hammingDistance
              (fanoAffineOverlapSketch localCross x n T X)
              (fanoAffineOverlapSketch localCross x m T Y)))) =
        Probability.avg (fun input : FanoAffineOverlapParameters q ↦
          Probability.avg (fun z : Fin q → F2 ↦
            if fanoAffineOverlapSketch localCross x n input.1.1 input.1.2 z =
                fanoAffineOverlapSketch localCross x m input.1.1 input.2 z
              then 0 else 1)) := by
      simp_rw [hammingDistance]
      rw [← Probability.avg_prod_eq_avg_avg]
      rw [← Probability.avg_prod_eq_avg_avg]
    _ = Probability.avg (fun z : Fin q → F2 ↦
        Probability.avg (fun input : FanoAffineOverlapParameters q ↦
          disagreement (fanoAffineOverlapParameterShiftEquiv x n m z input))) := by
      rw [Probability.avg_avg_comm]
      apply Probability.avg_eq_of_const
      intro z
      apply Probability.avg_eq_of_const
      rintro ⟨⟨T, X⟩, Y⟩
      rfl
    _ = Probability.avg (fun z : Fin q → F2 ↦
        Probability.avg disagreement) := by
      apply Probability.avg_eq_of_const
      intro z
      exact Probability.avg_equiv (fanoAffineOverlapParameterShiftEquiv x n m z) disagreement
    _ = Probability.avg disagreement := Probability.avg_const _
    _ = Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun Y : MatrixSpace 2 q ↦
            if fanoAffinePrediction localCross n.1 T X =
                fanoAffinePrediction localCross m.1 T Y then 0 else 1))) := by
      calc
        Probability.avg disagreement =
            Probability.avg (fun pair : MatrixSpace 3 q × MatrixSpace 2 q ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                if fanoAffinePrediction localCross n.1 pair.1 pair.2 =
                    fanoAffinePrediction localCross m.1 pair.1 Y then 0 else 1)) := by
          unfold disagreement
          exact Probability.avg_prod_eq_avg_avg
            (fun (pair : MatrixSpace 3 q × MatrixSpace 2 q)
              (Y : MatrixSpace 2 q) ↦
              if fanoAffinePrediction localCross n.1 pair.1 pair.2 =
                  fanoAffinePrediction localCross m.1 pair.1 Y then 0 else 1)
        _ = Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fun X : MatrixSpace 2 q ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                if fanoAffinePrediction localCross n.1 T X =
                    fanoAffinePrediction localCross m.1 T Y then 0 else 1))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun (T : MatrixSpace 3 q) (X : MatrixSpace 2 q) ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                if fanoAffinePrediction localCross n.1 T X =
                    fanoAffinePrediction localCross m.1 T Y then 0 else 1))

/-- At each Fano point, the overlap-sketch disagreement equals the pairwise prediction
disagreement `fanoAffinePointPairwisePredictionDisagreement`. -/
theorem fanoAffinePointPairwiseOverlapSketchDisagreement_eq_prediction {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    fanoAffinePointPairwiseOverlapSketchDisagreement localCross x =
      fanoAffinePointPairwisePredictionDisagreement localCross x := by
  unfold fanoAffinePointPairwiseOverlapSketchDisagreement
    fanoAffinePointPairwisePredictionDisagreement
  apply Probability.avg_eq_of_const
  intro n
  apply Probability.avg_eq_of_const
  intro m
  exact avg_fanoAffineOverlapSketch_hammingDistance_eq_predictionDisagreement
    localCross x n m

/-- Average pairwise disagreement of the extracted one-row overlap sketches
over all seven Fano points. -/
def fanoAffineAveragePairwiseOverlapSketchDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fanoAffinePointPairwiseOverlapSketchDisagreement localCross)

/-- The average overlap-sketch disagreement is at most twice the average local error
`fanoAffineLocalCrossAverageError g localCross`. -/
theorem fanoAffineAveragePairwiseOverlapSketchDisagreement_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineAveragePairwiseOverlapSketchDisagreement localCross ≤
      2 * fanoAffineLocalCrossAverageError g localCross := by
  calc
    fanoAffineAveragePairwiseOverlapSketchDisagreement localCross =
        fanoAffineAveragePairwisePredictionDisagreement localCross := by
      unfold fanoAffineAveragePairwiseOverlapSketchDisagreement
        fanoAffineAveragePairwisePredictionDisagreement
      apply Probability.avg_eq_of_const
      intro x
      exact fanoAffinePointPairwiseOverlapSketchDisagreement_eq_prediction localCross x
    _ ≤ 2 * fanoAffineLocalCrossAverageError g localCross :=
      fanoAffineAveragePairwisePredictionDisagreement_le g localCross

/-- There is a family of affine-local crosses whose average overlap-sketch disagreement is at
most `600 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_pairwiseOverlapSketchDisagreement_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineAveragePairwiseOverlapSketchDisagreement localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hlocal⟩ := exists_fanoAffineLocalCrosses g
  refine ⟨localCross, ?_⟩
  apply le_trans (fanoAffineAveragePairwiseOverlapSketchDisagreement_le g localCross)
  calc
    2 * fanoAffineLocalCrossAverageError g localCross ≤
        2 * (300 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left hlocal (by norm_num)
    _ = 600 * Real.sqrt (Real.sqrt
        (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

end
end Grassmann.BilinearForms
