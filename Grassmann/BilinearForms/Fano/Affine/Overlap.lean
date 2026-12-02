import Grassmann.BilinearForms.Fano.Affine.LocalSelection
import Grassmann.BilinearForms.Fano.OverlapAgreement

/-!
# Affine overlap sampling for the Fano planes

Over `F₂`, the affine slice based at `T + U X` passes through the ambient point `T` at the local
coordinate `X`. This puts the local crosses chosen independently on each affine restriction on a
common sample space: the local cross of plane `n` predicts the value of `g` at `T`
(`fanoAffinePrediction`), with prediction error equal to its local Hamming error
(`fanoAffinePredictionError_eq_localCrossError`). By the triangle inequality through `g T`, the
predictions of two planes through one Fano point disagree with probability at most twice the
average local error (`fanoAffinePoint_pairwisePredictionDisagreement_le`), and averaging over
points gives the bound `600 · (42 · highRankTail g)^{1/4}`
(`exists_fanoAffineLocalCrosses_pairwisePredictionDisagreement_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Over `F₂`, shifting an affine-slice basepoint by `U * X` makes its value
at `X` return to the original ambient point. -/
theorem rowAffineRestriction_add_mul_self {p q d : ℕ}
    {alpha : Type*} (g : MatrixSpace p q → alpha)
    (T : MatrixSpace p q) (U : MatrixSpace p d) (X : MatrixSpace d q) :
    rowAffineRestriction g (T + U * X) U X = g T := by
  unfold rowAffineRestriction
  congr 1
  ext i j
  simp only [Matrix.add_apply]
  rw [add_assoc, f2_add_self, add_zero]

/-- The prediction of the value at the ambient point `T` made by the local cross of plane `n`
at local coordinate `X`: the value at `X` of the cross attached to the base point `T + U X`,
`U = fanoPlaneFrame n`. -/
def fanoAffinePrediction {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (T : MatrixSpace 3 q) (X : MatrixSpace 2 q) : Sign :=
  localCross n (T + (fanoPlaneFrame n).1 * X) X

/-- Probability, over the ambient point `T` and an independent local coordinate `X`, that the
prediction of plane `n` differs from `g T`. -/
def fanoAffinePredictionError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : ℝ :=
  Probability.avg (fun T : MatrixSpace 3 q ↦
    Probability.avg (fun X : MatrixSpace 2 q ↦
      if fanoAffinePrediction localCross n T X = g T then 0 else 1))

/-- Recentring every local slice through its sampled ambient point preserves the error: the
prediction error of plane `n` equals its average local Hamming error. -/
theorem fanoAffinePredictionError_eq_localCrossError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    fanoAffinePredictionError g localCross n =
      fanoAffineLocalCrossError g localCross n := by
  let U := (fanoPlaneFrame n).1
  calc
    fanoAffinePredictionError g localCross n =
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            if fanoAffinePrediction localCross n T X = g T then 0 else 1)) := by
      unfold fanoAffinePredictionError
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun X : MatrixSpace 2 q ↦
        Probability.avg (fun T₀ : MatrixSpace 3 q ↦
          if g (T₀ + U * X) = localCross n T₀ X then 0 else 1)) := by
      apply Probability.avg_eq_of_const
      intro X
      have hshift := avg_matrix_add (U * X)
        (fun T₀ : MatrixSpace 3 q ↦
          if g (T₀ + U * X) = localCross n T₀ X then 0 else 1)
      calc
        Probability.avg (fun T : MatrixSpace 3 q ↦
            if fanoAffinePrediction localCross n T X = g T then 0 else 1) =
            Probability.avg (fun T : MatrixSpace 3 q ↦
              if g (T + U * X + U * X) =
                  localCross n (T + U * X) X then 0 else 1) := by
          apply Probability.avg_eq_of_const
          intro T
          unfold fanoAffinePrediction
          rw [show T + U * X + U * X = T by
            ext i j
            simp only [Matrix.add_apply]
            rw [add_assoc, f2_add_self, add_zero]]
          rw [show U = (fanoPlaneFrame n).1 by rfl]
          by_cases h : localCross n (T + (fanoPlaneFrame n).1 * X) X = g T
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        _ = Probability.avg (fun T₀ : MatrixSpace 3 q ↦
            if g (T₀ + U * X) = localCross n T₀ X then 0 else 1) := hshift
    _ = Probability.avg (fun T₀ : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          if g (T₀ + U * X) = localCross n T₀ X then 0 else 1)) := by
      exact (Probability.avg_avg_comm _).symm
    _ = fanoAffineLocalCrossError g localCross n := by
      unfold fanoAffineLocalCrossError hammingDistance rowAffineRestriction
      rfl

/-- Pointwise triangle inequality for the zero-one disagreement cost. -/
theorem signDisagreement_triangle (a b c : Sign) :
    (if a = c then (0 : ℝ) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  by_cases hac : a = c
  · rw [ite_eq_left hac]
    positivity
  · rw [ite_eq_right hac]
    by_cases hab : a = b
    · have hbc : b ≠ c := by
        intro h
        exact hac (hab.trans h)
      rw [ite_eq_left hab, ite_eq_right hbc]
      norm_num
    · rw [ite_eq_right hab]
      split <;> norm_num

/-- Probability, over two independent planes `n, m` through the Fano point `x`, an ambient point
`T` and independent local coordinates `X, Y`, that the two predictions at `T` differ. -/
def fanoAffinePointPairwisePredictionDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun n : FanoPlanesThroughPoint x ↦
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun Y : MatrixSpace 2 q ↦
            if fanoAffinePrediction localCross n.1 T X =
                fanoAffinePrediction localCross m.1 T Y then 0 else 1)))))

/-- At one Fano point, the pairwise prediction disagreement is at most twice the average local
approximation error of its three incident planes. -/
theorem fanoAffinePoint_pairwisePredictionDisagreement_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    fanoAffinePointPairwisePredictionDisagreement localCross x ≤
      2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        fanoAffineLocalCrossError g localCross n.1) := by
  unfold fanoAffinePointPairwisePredictionDisagreement
  calc
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fun X : MatrixSpace 2 q ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                if fanoAffinePrediction localCross n.1 T X =
                    fanoAffinePrediction localCross m.1 T Y then 0 else 1))))) ≤
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            Probability.avg (fun T : MatrixSpace 3 q ↦
              Probability.avg (fun X : MatrixSpace 2 q ↦
                Probability.avg (fun Y : MatrixSpace 2 q ↦
                  (if fanoAffinePrediction localCross n.1 T X = g T then 0 else 1) +
                  (if g T = fanoAffinePrediction localCross m.1 T Y
                    then 0 else 1)))))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      apply Probability.avg_le_avg
      intro T
      apply Probability.avg_le_avg
      intro X
      apply Probability.avg_le_avg
      intro Y
      exact signDisagreement_triangle _ (g T) _
    _ = 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        fanoAffinePredictionError g localCross n.1) := by
      unfold fanoAffinePredictionError
      simp_rw [Probability.avg_add, Probability.avg_const]
      have hreverse :
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fun Y : MatrixSpace 2 q ↦
              if g T = fanoAffinePrediction localCross m.1 T Y then 0 else 1))) =
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            fanoAffinePredictionError g localCross m.1) := by
        apply Probability.avg_eq_of_const
        intro m
        apply Probability.avg_eq_of_const
        intro T
        apply Probability.avg_eq_of_const
        intro Y
        by_cases h : fanoAffinePrediction localCross m.1 T Y = g T
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      have hforward :
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun T : MatrixSpace 3 q ↦
              Probability.avg (fun X : MatrixSpace 2 q ↦
                if fanoAffinePrediction localCross n.1 T X = g T then 0 else 1))) =
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            fanoAffinePredictionError g localCross n.1) := by
        rfl
      rw [hforward, hreverse]
      ring
    _ = 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        fanoAffineLocalCrossError g localCross n.1) := by
      rw [show (fun n : FanoPlanesThroughPoint x ↦
          fanoAffinePredictionError g localCross n.1) =
          fun n ↦ fanoAffineLocalCrossError g localCross n.1 by
        funext n
        exact fanoAffinePredictionError_eq_localCrossError g localCross n.1]

/-- Average over the seven Fano points of the pairwise prediction disagreement. -/
def fanoAffineAveragePairwisePredictionDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fanoAffinePointPairwisePredictionDisagreement localCross)

/-- Averaging the pointwise bound over Fano points: the average pairwise prediction disagreement
is at most twice the average local error `fanoAffineLocalCrossAverageError g localCross`. -/
theorem fanoAffineAveragePairwisePredictionDisagreement_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineAveragePairwisePredictionDisagreement localCross ≤
      2 * fanoAffineLocalCrossAverageError g localCross := by
  unfold fanoAffineAveragePairwisePredictionDisagreement
  apply le_trans (Probability.avg_le_avg (fun x ↦
    fanoAffinePoint_pairwisePredictionDisagreement_le g localCross x))
  rw [Probability.avg_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← avg_avg_fanoIncidence_comm
    (weight := fun n (_ : FanoPlanePoint n) ↦
      fanoAffineLocalCrossError g localCross n)]
  unfold fanoAffineLocalCrossAverageError
  apply le_of_eq
  apply Probability.avg_eq_of_const
  intro n
  rw [Probability.avg_const]

/-- There is a family of affine-local crosses whose average pairwise prediction disagreement is
at most `600 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_pairwisePredictionDisagreement_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineAveragePairwisePredictionDisagreement localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hlocal⟩ := exists_fanoAffineLocalCrosses g
  refine ⟨localCross, ?_⟩
  apply le_trans (fanoAffineAveragePairwisePredictionDisagreement_le g localCross)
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
