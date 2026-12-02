import UniqueGames.LongCodeMOO.RealChain.AveragedBasic
import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianCubicReduction

/-!
# UniqueGames.ConstantRegime.RealChain.Gaussian.CubicReduction

Pointwise and averaged Gaussian cubic reductions for the corrected real-basis replacement chain.

The active Gaussian block in the real-basis chain is again a linear Gaussian functional on the
active real coordinates, so the same cubic `L^3/L^2` bound as in the local real-model file
applies. Combined with the exact discrete second-moment identity, this yields a pointwise
comparison with the discrete cubic majorant, up to the linear-functional constant `2`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

def longCodePaperRealChainGaussianBlockCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Fin (longCodePaperRealActiveGaussianDim q) → ℝ :=
  fun j =>
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
      ((longCodePaperRealActiveGaussianEquiv q).symm j)

lemma longCodePaperRealChainGaussianBlock_eq_linearFunctional
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealGaussianBlock (q := q)
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)
      =
    Gaussian.linearFunctional
      (longCodePaperRealChainGaussianBlockCoeff (q := q) (R := R) γ d k h x y) := by
  ext yk
  unfold longCodePaperRealGaussianBlock longCodePaperRealChainGaussianBlockCoeff Gaussian.linearFunctional
  exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
    (fun u : LongCodePaperRealCoord q =>
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u *
        yk ((longCodePaperRealActiveGaussianEquiv q) u))
    (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
        ((longCodePaperRealActiveGaussianEquiv q).symm j) * yk j)
    (by
      intro u
      simp)

theorem longCodePaperRealChainGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
  unfold longCodePaperRealChainGaussianCubicMajorant
  rw [longCodePaperRealChainGaussianBlock_eq_linearFunctional
    (q := q) (R := R) γ d k h x y]
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |Gaussian.linearFunctional
          (longCodePaperRealChainGaussianBlockCoeff (q := q) (R := R) γ d k h x y) yk| ^ (3 : ℕ))
      ≤
    2 *
      (∑ j : Fin (longCodePaperRealActiveGaussianDim q),
        (longCodePaperRealChainGaussianBlockCoeff (q := q) (R := R) γ d k h x y j) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
          exact Gaussian.gaussianMean_abs_linearFunctional_pow_three_le_two_mul
            (longCodePaperRealChainGaussianBlockCoeff (q := q) (R := R) γ d k h x y)
    _ =
    2 *
      (∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
        ^ (3 / 2 : ℝ) := by
          congr 2
          symm
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q =>
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ))
            (fun j : Fin (longCodePaperRealActiveGaussianDim q) =>
              (longCodePaperRealChainGaussianBlockCoeff (q := q) (R := R) γ d k h x y j) ^
                (2 : ℕ))
            (by
              intro u
              simp [longCodePaperRealChainGaussianBlockCoeff])

theorem longCodePaperRealChainGaussianCubicMajorant_le_two_mul_discreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y
      ≤
    2 * longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y := by
  have hgauss :=
    longCodePaperRealChainGaussianCubicMajorant_le_two_mul_sqMass_rpow_threeHalves
      (q := q) (R := R) γ d k h x y
  have hsq :
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ (2 : ℕ) :=
    avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
      (q := q) (R := R) γ d k h x y
  rw [← hsq] at hgauss
  have hdisc :
      (Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)
        ≤
      longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y := by
    simpa [longCodePaperRealChainDiscreteCubicMajorant] using
      avg_sq_rpow_threeHalves_le_avg_abs_cube
        (fun a : LongCodeValue q =>
          longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) y)
  exact le_trans hgauss (mul_le_mul_of_nonneg_left hdisc (by positivity))

theorem gaussianMean_longCodePaperRealChainGaussianCubicMajorant_le_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y)
      ≤
    2 *
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x y) := by
  have hmono :
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y)
      ≤
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          2 * longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x y) := by
    have hgauss_int :=
      integrable_longCodePaperRealChainGaussianCubicMajorant
        (q := q) (R := R) γ d k h x
    have hdisc_int :=
      (integrable_longCodePaperRealChainDiscreteCubicMajorant
        (q := q) (R := R) γ d k h x).const_mul 2
    refine gaussianMean_mono_of_integrable _ hgauss_int hdisc_int ?_
    intro y
    exact longCodePaperRealChainGaussianCubicMajorant_le_two_mul_discreteCubicMajorant
      (q := q) (R := R) γ d k h x y
  calc
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y)
      ≤
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y =>
        2 * longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x y) := hmono
    _ =
      2 *
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x y) := by
          rw [show
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                2 * longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d k h x y)
            =
            2 *
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y => longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d k h x y) by
            unfold Gaussian.gaussianMean _root_.gaussianMean
            rw [MeasureTheory.integral_const_mul]]

theorem avg_gaussianMean_longCodePaperRealChainGaussianCubicMajorant_le_two_mul
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y))
      ≤
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x y)) := by
  refine le_trans (Slice.avg_le_avg_of_mono (fun x _ => by
    exact gaussianMean_longCodePaperRealChainGaussianCubicMajorant_le_two_mul
      (q := q) (R := R) γ d k h x)) ?_
  exact le_of_eq (Probability.avg_const_mul
    (f := fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x y))
    (c := 2))

theorem mooUniformQaryPaperRealChainGaussianCubicBound_le_two_mul_of_discrete
    {q : ℕ} [NeZero q]
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q) :
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d i h x y))
            ≤
          2 * (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  have hgauss :=
    avg_gaussianMean_longCodePaperRealChainGaussianCubicMajorant_le_two_mul
      (q := q) (R := R) γ d i h
  have hdisc :=
    hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hdisc' :
      2 *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x y))
        ≤
      2 * ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left hdisc (by positivity)
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => longCodePaperRealChainGaussianCubicMajorant
          (q := q) (R := R) γ d i h x y))
      ≤
    2 *
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y)) := hgauss
    _ ≤
      2 * ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := hdisc'
    _ =
      2 * (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          ring

end

end UniqueGames.ConstantRegime
