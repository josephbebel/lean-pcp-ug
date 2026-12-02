import Grassmann.BilinearForms.PhaseType.Main
import Grassmann.BilinearForms.Stage24.TwoRowDecomposition

/-!
# Row width two: the master derivative bound

For a sign function `g` on `F₂^{2×q}`, the additive model
`H = E g + A(T 0) + B(T 1) + C(T 0 + T 1)`, with `A`, `B`, `C` the three row-ruling marginals,
has squared `L²` distance from `g` equal to the high-rank tail `ε(g)`. Translating the rows of
`T` by `t` in a pattern that fixes one of the three readouts `T 0`, `T 1`, `T 0 + T 1` changes
`H` by the sum of two ruling derivatives, e.g. `D_t A(T 0) + D_t B(T 1)` when both rows move.
The corresponding change of `g` is a difference of two signs, which lies in `{-2, 0, 2}`, so the
sum of the two derivatives has mean squared distance at most `4 ε(g)` from `{-2, 0, 2}`
(`stage24_masterDerivativeBounds`). This is the hypothesis of `phaseTypeLemma` for each pair of
ruling components.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A difference of two signs belongs to the trit alphabet `{-2, 0, 2}`. -/
theorem sign_sub_mem_phaseTypeTritSet (s t : Sign) :
    (s : ℝ) - (t : ℝ) ∈ phaseTypeTritSet := by
  rcases s.2 with hs | hs <;> rcases t.2 with ht | ht <;>
    norm_num [phaseTypeTritSet, hs, ht]

/-- For a permutation `e`, the mean of `(E (e x) - E x)²` is at most four times the mean of
`E²`. -/
theorem avg_sq_sub_comp_equiv_le_four_mul_avg_sq
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (e : alpha ≃ alpha) (E : alpha → ℝ) :
    Probability.avg (fun x ↦ (E (e x) - E x) ^ 2) ≤
      4 * Probability.avg (fun x ↦ E x ^ 2) := by
  calc
    Probability.avg (fun x ↦ (E (e x) - E x) ^ 2) ≤
        Probability.avg (fun x ↦ 2 * E (e x) ^ 2 + 2 * E x ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      nlinarith [sq_nonneg (E (e x) + E x)]
    _ = 2 * Probability.avg (fun x ↦ E (e x) ^ 2) +
        2 * Probability.avg (fun x ↦ E x ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    _ = 4 * Probability.avg (fun x ↦ E x ^ 2) := by
      rw [Probability.avg_equiv e (fun x ↦ E x ^ 2)]
      ring

/-- If `H` is a real approximation of a sign function `g`, then for every permutation `e` the mean
squared distance of `H (e x) - H x` to `{-2, 0, 2}` is at most four times the mean squared error
of `H`. -/
theorem avg_sq_phaseTypeTritDistance_modelDifference_le
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (g : alpha → Sign) (H : alpha → ℝ) (e : alpha ≃ alpha) :
    Probability.avg (fun x ↦ phaseTypeTritDistance (H (e x) - H x) ^ 2) ≤
      4 * Probability.avg (fun x ↦ ((g x : ℝ) - H x) ^ 2) := by
  let residual : alpha → ℝ := fun x ↦ (g x : ℝ) - H x
  have hpointwise : ∀ x,
      phaseTypeTritDistance (H (e x) - H x) ^ 2 ≤
        (residual (e x) - residual x) ^ 2 := by
    intro x
    have hmem : ((g (e x) : ℝ) - (g x : ℝ)) ∈ phaseTypeTritSet :=
      sign_sub_mem_phaseTypeTritSet _ _
    have hdist : phaseTypeTritDistance (H (e x) - H x) ≤
        dist (H (e x) - H x) ((g (e x) : ℝ) - (g x : ℝ)) :=
      Metric.infDist_le_dist_of_mem hmem
    have hdifference :
        H (e x) - H x - ((g (e x) : ℝ) - (g x : ℝ)) =
          -(residual (e x) - residual x) := by
      dsimp [residual]
      ring
    rw [Real.dist_eq, hdifference, abs_neg] at hdist
    have hnonneg : 0 ≤ phaseTypeTritDistance (H (e x) - H x) :=
      Metric.infDist_nonneg
    nlinarith [sq_abs (residual (e x) - residual x)]
  calc
    Probability.avg (fun x ↦ phaseTypeTritDistance (H (e x) - H x) ^ 2) ≤
        Probability.avg (fun x ↦ (residual (e x) - residual x) ^ 2) :=
      Probability.avg_le_avg hpointwise
    _ ≤ 4 * Probability.avg (fun x ↦ residual x ^ 2) :=
      avg_sq_sub_comp_equiv_le_four_mul_avg_sq e residual
    _ = 4 * Probability.avg (fun x ↦ ((g x : ℝ) - H x) ^ 2) := rfl

/-- Master derivative bound for the first and second ruling components: for every `t`, the mean over
independent `x`, `y` of the squared distance of `D_t A x + D_t B y` to `{-2, 0, 2}` is at most
`4 ε(g)`. -/
theorem avg_sq_phaseTypeTritDistance_first_second_derivatives_le
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (t : Fin q → F2) :
    Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
      phaseTypeTritDistance
        (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) rows.1 +
          additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) rows.2) ^ 2) ≤
      4 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let A := rowRulingMarginal f twoRowFirst
  let B := rowRulingMarginal f twoRowSecond
  let H := stage24TwoRowAdditiveModel f
  let gPair : ((Fin q → F2) × (Fin q → F2)) → Sign :=
    fun rows ↦ g ((twoRowMatrixEquiv q).symm rows)
  let residual : ((Fin q → F2) × (Fin q → F2)) → ℝ :=
    fun rows ↦ (gPair rows : ℝ) - H rows
  let shift : ((Fin q → F2) × (Fin q → F2)) ≃
      ((Fin q → F2) × (Fin q → F2)) :=
    { toFun := fun rows ↦ (rows.1 + t, rows.2 + t)
      invFun := fun rows ↦ (rows.1 + t, rows.2 + t)
      left_inv := by
        intro rows
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc]
      right_inv := by
        intro rows
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc] }
  have hmodel : ∀ rows,
      H (shift rows) - H rows =
        additiveDerivative t A rows.1 + additiveDerivative t B rows.2 := by
    intro rows
    have hdiag :
        (fun j ↦ (shift rows).1 j + (shift rows).2 j) =
          (fun j ↦ rows.1 j + rows.2 j) := by
      funext j
      dsimp [shift]
      rw [show rows.1 j + t j + (rows.2 j + t j) =
          t j + (t j + (rows.1 j + rows.2 j)) by abel]
      rw [← add_assoc, f2_add_self, zero_add]
    dsimp [H, stage24TwoRowAdditiveModel]
    rw [hdiag]
    dsimp [shift, A, B, additiveDerivative]
    ring
  have hpointwise : ∀ rows,
      phaseTypeTritDistance
          (additiveDerivative t A rows.1 + additiveDerivative t B rows.2) ^ 2 ≤
        (residual (shift rows) - residual rows) ^ 2 := by
    intro rows
    have hmem : ((gPair (shift rows) : ℝ) - (gPair rows : ℝ)) ∈
        phaseTypeTritSet := sign_sub_mem_phaseTypeTritSet _ _
    have hdist : phaseTypeTritDistance
        (additiveDerivative t A rows.1 + additiveDerivative t B rows.2) ≤
        dist (additiveDerivative t A rows.1 + additiveDerivative t B rows.2)
          ((gPair (shift rows) : ℝ) - (gPair rows : ℝ)) := by
      exact Metric.infDist_le_dist_of_mem hmem
    have hdifference :
        additiveDerivative t A rows.1 + additiveDerivative t B rows.2 -
            ((gPair (shift rows) : ℝ) - (gPair rows : ℝ)) =
          -(residual (shift rows) - residual rows) := by
      rw [← hmodel]
      dsimp [residual]
      ring
    rw [Real.dist_eq, hdifference, abs_neg] at hdist
    have hnonneg : 0 ≤ phaseTypeTritDistance
        (additiveDerivative t A rows.1 + additiveDerivative t B rows.2) :=
      Metric.infDist_nonneg
    nlinarith [sq_abs (residual (shift rows) - residual rows)]
  calc
    Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
        phaseTypeTritDistance
          (additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) rows.1 +
            additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) rows.2) ^ 2) ≤
        Probability.avg (fun rows ↦ (residual (shift rows) - residual rows) ^ 2) := by
      apply Probability.avg_le_avg
      intro rows
      exact hpointwise rows
    _ ≤ 4 * Probability.avg (fun rows ↦ residual rows ^ 2) :=
      avg_sq_sub_comp_equiv_le_four_mul_avg_sq shift residual
    _ = 4 * highRankTail (fun T ↦ (g T : ℝ)) := by
      congr 1
      change Probability.avg (fun rows ↦
        ((g ((twoRowMatrixEquiv q).symm rows) : ℝ) -
          stage24TwoRowAdditiveModel f rows) ^ 2) = highRankTail f
      exact avg_sq_sub_stage24TwoRowAdditiveModel_eq_highRankTail f

/-- Master derivative bound for the first and diagonal ruling components: for every `t`, the mean of
the squared distance of `D_t A x + D_t C y` to `{-2, 0, 2}` is at most `4 ε(g)`. -/
theorem avg_sq_phaseTypeTritDistance_first_diagonal_derivatives_le
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (t : Fin q → F2) :
    Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
      phaseTypeTritDistance
        (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst) coordinates.1 +
          additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
              coordinates.2) ^ 2) ≤
      4 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let A := rowRulingMarginal f twoRowFirst
  let C := rowRulingMarginal f twoRowDiagonal
  let H := stage24TwoRowAdditiveModel f
  let gPair : ((Fin q → F2) × (Fin q → F2)) → Sign :=
    fun rows ↦ g ((twoRowMatrixEquiv q).symm rows)
  let coordinateG := fun coordinates ↦ gPair (twoRowFirstDiagonalEquiv q coordinates)
  let coordinateH := fun coordinates ↦ H (twoRowFirstDiagonalEquiv q coordinates)
  let shift : ((Fin q → F2) × (Fin q → F2)) ≃
      ((Fin q → F2) × (Fin q → F2)) :=
    { toFun := fun coordinates ↦ (coordinates.1 + t, coordinates.2 + t)
      invFun := fun coordinates ↦ (coordinates.1 + t, coordinates.2 + t)
      left_inv := by
        intro coordinates
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc]
      right_inv := by
        intro coordinates
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc] }
  have hmodel : ∀ coordinates,
      coordinateH (shift coordinates) - coordinateH coordinates =
        additiveDerivative t A coordinates.1 +
          additiveDerivative t C coordinates.2 := by
    intro coordinates
    dsimp [coordinateH, H]
    rw [stage24TwoRowAdditiveModel_firstDiagonal,
      stage24TwoRowAdditiveModel_firstDiagonal]
    have hsum :
        (fun j ↦ (shift coordinates).1 j + (shift coordinates).2 j) =
          (fun j ↦ coordinates.1 j + coordinates.2 j) := by
      funext j
      dsimp [shift]
      rw [show coordinates.1 j + t j + (coordinates.2 j + t j) =
          t j + (t j + (coordinates.1 j + coordinates.2 j)) by abel]
      rw [← add_assoc, f2_add_self, zero_add]
    rw [hsum]
    dsimp [shift, A, C, additiveDerivative]
    ring
  have htransfer := avg_sq_phaseTypeTritDistance_modelDifference_le
    coordinateG coordinateH shift
  calc
    Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
        phaseTypeTritDistance
          (additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst)
                coordinates.1 +
            additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
                coordinates.2) ^ 2) =
        Probability.avg (fun coordinates ↦
          phaseTypeTritDistance
            (coordinateH (shift coordinates) - coordinateH coordinates) ^ 2) := by
      apply congrArg Probability.avg
      funext coordinates
      rw [hmodel]
    _ ≤ 4 * Probability.avg (fun coordinates ↦
        ((coordinateG coordinates : ℝ) - coordinateH coordinates) ^ 2) :=
      htransfer
    _ = 4 * highRankTail (fun T ↦ (g T : ℝ)) := by
      congr 1
      calc
        Probability.avg (fun coordinates ↦
            ((coordinateG coordinates : ℝ) - coordinateH coordinates) ^ 2) =
            Probability.avg (fun rows ↦ ((gPair rows : ℝ) - H rows) ^ 2) := by
          exact Probability.avg_equiv (twoRowFirstDiagonalEquiv q)
            (fun rows ↦ ((gPair rows : ℝ) - H rows) ^ 2)
        _ = highRankTail f := by
          change Probability.avg (fun rows ↦
            ((g ((twoRowMatrixEquiv q).symm rows) : ℝ) -
              stage24TwoRowAdditiveModel f rows) ^ 2) = highRankTail f
          exact avg_sq_sub_stage24TwoRowAdditiveModel_eq_highRankTail f

/-- Master derivative bound for the second and diagonal ruling components: for every `t`, the mean
of the squared distance of `D_t B x + D_t C y` to `{-2, 0, 2}` is at most `4 ε(g)`. -/
theorem avg_sq_phaseTypeTritDistance_second_diagonal_derivatives_le
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (t : Fin q → F2) :
    Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
      phaseTypeTritDistance
        (additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond) coordinates.1 +
          additiveDerivative t
            (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
              coordinates.2) ^ 2) ≤
      4 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let B := rowRulingMarginal f twoRowSecond
  let C := rowRulingMarginal f twoRowDiagonal
  let H := stage24TwoRowAdditiveModel f
  let gPair : ((Fin q → F2) × (Fin q → F2)) → Sign :=
    fun rows ↦ g ((twoRowMatrixEquiv q).symm rows)
  let coordinateG := fun coordinates ↦ gPair (twoRowSecondDiagonalEquiv q coordinates)
  let coordinateH := fun coordinates ↦ H (twoRowSecondDiagonalEquiv q coordinates)
  let shift : ((Fin q → F2) × (Fin q → F2)) ≃
      ((Fin q → F2) × (Fin q → F2)) :=
    { toFun := fun coordinates ↦ (coordinates.1 + t, coordinates.2 + t)
      invFun := fun coordinates ↦ (coordinates.1 + t, coordinates.2 + t)
      left_inv := by
        intro coordinates
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc]
      right_inv := by
        intro coordinates
        apply Prod.ext <;> funext j <;> simp [f2_add_self, add_assoc] }
  have hmodel : ∀ coordinates,
      coordinateH (shift coordinates) - coordinateH coordinates =
        additiveDerivative t B coordinates.1 +
          additiveDerivative t C coordinates.2 := by
    intro coordinates
    dsimp [coordinateH, H]
    rw [stage24TwoRowAdditiveModel_secondDiagonal,
      stage24TwoRowAdditiveModel_secondDiagonal]
    have hsum :
        (fun j ↦ (shift coordinates).1 j + (shift coordinates).2 j) =
          (fun j ↦ coordinates.1 j + coordinates.2 j) := by
      funext j
      dsimp [shift]
      rw [show coordinates.1 j + t j + (coordinates.2 j + t j) =
          t j + (t j + (coordinates.1 j + coordinates.2 j)) by abel]
      rw [← add_assoc, f2_add_self, zero_add]
    rw [hsum]
    dsimp [shift, B, C, additiveDerivative]
    ring
  have htransfer := avg_sq_phaseTypeTritDistance_modelDifference_le
    coordinateG coordinateH shift
  calc
    Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
        phaseTypeTritDistance
          (additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond)
                coordinates.1 +
            additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
                coordinates.2) ^ 2) =
        Probability.avg (fun coordinates ↦
          phaseTypeTritDistance
            (coordinateH (shift coordinates) - coordinateH coordinates) ^ 2) := by
      apply congrArg Probability.avg
      funext coordinates
      rw [hmodel]
    _ ≤ 4 * Probability.avg (fun coordinates ↦
        ((coordinateG coordinates : ℝ) - coordinateH coordinates) ^ 2) :=
      htransfer
    _ = 4 * highRankTail (fun T ↦ (g T : ℝ)) := by
      congr 1
      calc
        Probability.avg (fun coordinates ↦
            ((coordinateG coordinates : ℝ) - coordinateH coordinates) ^ 2) =
            Probability.avg (fun rows ↦ ((gPair rows : ℝ) - H rows) ^ 2) := by
          exact Probability.avg_equiv (twoRowSecondDiagonalEquiv q)
            (fun rows ↦ ((gPair rows : ℝ) - H rows) ^ 2)
        _ = highRankTail f := by
          change Probability.avg (fun rows ↦
            ((g ((twoRowMatrixEquiv q).symm rows) : ℝ) -
              stage24TwoRowAdditiveModel f rows) ^ 2) = highRankTail f
          exact avg_sq_sub_stage24TwoRowAdditiveModel_eq_highRankTail f

/-- The master derivative bounds for all three pairs of ruling components, with error `eta ^ 2`
for any `eta` satisfying `4 ε(g) ≤ eta ^ 2`. -/
theorem stage24_masterDerivativeBounds
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (eta : ℝ)
    (heta : 4 * highRankTail (fun T ↦ (g T : ℝ)) ≤ eta ^ 2) :
    (∀ t : Fin q → F2,
      Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
        phaseTypeTritDistance
          (additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst)
                coordinates.1 +
            additiveDerivative t
              (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond)
                coordinates.2) ^ 2) ≤ eta ^ 2) ∧
      (∀ t : Fin q → F2,
        Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
          phaseTypeTritDistance
            (additiveDerivative t
                (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowFirst)
                  coordinates.1 +
              additiveDerivative t
                (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
                  coordinates.2) ^ 2) ≤ eta ^ 2) ∧
      (∀ t : Fin q → F2,
        Probability.avg (fun coordinates : (Fin q → F2) × (Fin q → F2) ↦
          phaseTypeTritDistance
            (additiveDerivative t
                (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowSecond)
                  coordinates.1 +
              additiveDerivative t
                (rowRulingMarginal (fun T ↦ (g T : ℝ)) twoRowDiagonal)
                  coordinates.2) ^ 2) ≤ eta ^ 2) := by
  constructor
  · intro t
    exact (avg_sq_phaseTypeTritDistance_first_second_derivatives_le g t).trans heta
  constructor
  · intro t
    exact (avg_sq_phaseTypeTritDistance_first_diagonal_derivatives_le g t).trans heta
  · intro t
    exact (avg_sq_phaseTypeTritDistance_second_diagonal_derivatives_le g t).trans heta

end
end Grassmann.BilinearForms
