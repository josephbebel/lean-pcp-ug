import UniqueGames.LongCodeMOO.RealChain.Ensemble.CommonApprox
import Gaussian.Linear.Moment
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The Gaussian third moment is bounded by the discrete one

For the active block at coordinate `k`, the third absolute moment of the real Gaussian block is at
most `2 (∑_u c_u²)^{3/2}`, where `c` are its real coefficients
(`longCodePaperRealGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves`). Since `∑_u c_u²` is
the second moment of the discrete block, Jensen's inequality bounds `(∑_u c_u²)^{3/2}` by the
discrete third absolute moment, so the Gaussian cubic majorant is at most twice the discrete one
(`longCodePaperRealGaussianCubicMajorant_le_two_mul_discreteCubicMajorant`).
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Jensen's inequality for the uniform average: `(E f)^p ≤ E[f^p]` for `f ≥ 0` and `p ≥ 1`. -/
lemma avg_rpow_le_avg_rpow
    {α : Type*} [Fintype α] [Nonempty α]
    (p : ℝ) (hp : 1 ≤ p)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (Probability.avg f) ^ p ≤ Probability.avg (fun a => (f a) ^ p) := by
  classical
  unfold Probability.avg
  set n : ℝ := (Fintype.card α : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  let w : α → ℝ := fun _ => 1 / n
  have hw_nonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ w a := by
    intro a ha
    exact div_nonneg zero_le_one (le_of_lt hn_pos)
  have hw_sum : ∑ a ∈ (Finset.univ : Finset α), w a = 1 := by
    simp [w, n, hn_ne]
  have hmem : ∀ a ∈ (Finset.univ : Finset α), f a ∈ Set.Ici (0 : ℝ) := by
    intro a ha
    exact hf a
  have hJensen :=
    (convexOn_rpow hp).map_sum_le hw_nonneg hw_sum hmem
  simpa [Probability.avg, w, n, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm, mul_comm] using hJensen

lemma sq_rpow_threeHalves_eq_abs_cube (x : ℝ) :
    ((x ^ (2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = |x| ^ (3 : ℕ) := by
  calc
    ((x ^ (2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = ((|x| ^ (2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [sq_abs]
    _ = (|x| ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
      norm_num
    _ = |x| ^ ((2 : ℝ) * (3 / 2 : ℝ)) := by
      rw [Real.rpow_mul (abs_nonneg x)]
    _ = |x| ^ (3 : ℝ) := by
      congr 1
      norm_num
    _ = |x| ^ (3 : ℕ) := by norm_num

lemma avg_sq_rpow_threeHalves_le_avg_abs_cube
    {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    (Probability.avg (fun a => (f a) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)
      ≤
    Probability.avg (fun a => |f a| ^ (3 : ℕ)) := by
  have h :=
    avg_rpow_le_avg_rpow
      (p := (3 / 2 : ℝ))
      (by norm_num)
      (fun a => (f a) ^ (2 : ℕ))
      (by intro a; positivity)
  simpa [sq_rpow_threeHalves_eq_abs_cube] using h

/-- The real coefficients `longCodePaperCoordinateDiscreteRealCoeff` of the active block,
reindexed by `Fin (longCodePaperRealActiveGaussianDim q)`. -/
def longCodePaperRealGaussianBlockCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Fin (longCodePaperRealActiveGaussianDim q) → ℝ :=
  fun j =>
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z
      ((longCodePaperRealActiveGaussianEquiv q).symm j)

lemma longCodePaperRealGaussianBlock_eq_linearFunctional
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianBlock (q := q)
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z)
      =
    Gaussian.linearFunctional
      (longCodePaperRealGaussianBlockCoeff (q := q) (R := R) γ d k h x z) := by
  ext y
  unfold longCodePaperRealGaussianBlock longCodePaperRealGaussianBlockCoeff Gaussian.linearFunctional
  exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
    (fun u : LongCodePaperRealCoord q =>
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u *
        y ((longCodePaperRealActiveGaussianEquiv q) u))
    (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z
        ((longCodePaperRealActiveGaussianEquiv q).symm j) * y j)
    (by
      intro u
      simp)

theorem longCodePaperRealGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z
      ≤
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
  unfold longCodePaperRealGaussianCubicMajorant
  rw [longCodePaperRealGaussianBlock_eq_linearFunctional
    (q := q) (R := R) γ d k h x z]
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        |Gaussian.linearFunctional
          (longCodePaperRealGaussianBlockCoeff (q := q) (R := R) γ d k h x z) y| ^ (3 : ℕ))
      ≤
    2 *
      (∑ j : Fin (longCodePaperRealActiveGaussianDim q),
        (longCodePaperRealGaussianBlockCoeff (q := q) (R := R) γ d k h x z j) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) :=
      Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul
        (longCodePaperRealGaussianBlockCoeff (q := q) (R := R) γ d k h x z)
    _ =
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
          congr 2
          symm
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q =>
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ))
            (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
              (longCodePaperRealGaussianBlockCoeff (q := q) (R := R) γ d k h x z j) ^ (2 : ℕ))
            (by
              intro u
              simp [longCodePaperRealGaussianBlockCoeff])

/-- The third absolute moment of the real Gaussian block at coordinate `k` is at most twice the
third absolute moment of the discrete block. -/
theorem longCodePaperRealGaussianCubicMajorant_le_two_mul_discreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z
      ≤
    2 * longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z := by
  have hgauss :=
    longCodePaperRealGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves
      (q := q) (R := R) γ d k h x z
  have hsq :
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ) :=
    avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
      (q := q) (R := R) γ d k h x z
  rw [← hsq] at hgauss
  have hdisc :
      (Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)
        ≤
      longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z := by
    simpa [longCodePaperCoordinateDiscreteCubicMajorant] using
      avg_sq_rpow_threeHalves_le_avg_abs_cube
        (fun a : LongCodeValue q =>
          longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z)
  exact le_trans hgauss (mul_le_mul_of_nonneg_left hdisc (by positivity))
