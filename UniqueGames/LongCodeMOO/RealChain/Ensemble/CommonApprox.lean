import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianBlock
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox
import Gaussian.Linear.Integrability
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Common quadratic approximation in the real local model

For the coordinate chain `longCodePaperCoordinateBase`/`longCodePaperCoordinateDiscreteBlock`,
write the active discrete block at coordinate `k` in the real orthonormal basis of
`UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic` and let the matching Gaussian block have the same
real coefficients. Both blocks have mean zero and the same second moment, so they share the
second-order Taylor polynomial of `Ψ` around the base.
`abs_longCodePaperCoordinateRealCommonApprox_le` bounds the difference of the two averages of `Ψ`
by `M / 6` times the sum of the third absolute moments, where `M` bounds `|Ψ'''|`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

theorem avg_longCodePaperRealCoordEval_eq_zero
    {q : ℕ} [NeZero q]
    (u : LongCodePaperRealCoord q) :
    Probability.avg (fun a : LongCodeValue q => longCodePaperRealCoordEval u a) = 0 := by
  cases u with
  | re a =>
      simpa [longCodePaperRealCoordEval] using
        avg_longCodePaperRealBasisRe_eq_zero (q := q) a
  | im a =>
      simpa [longCodePaperRealCoordEval] using
        avg_longCodePaperRealBasisIm_eq_zero (q := q) a.1

theorem avg_longCodePaperCoordinateDiscreteRealBlock_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) = 0 := by
  simp_rw [longCodePaperCoordinateDiscreteBlock_update_eq_sum_realCoords
    (q := q) (R := R) γ d k h x z]
  rw [← sum_avg_eq_avg_sum
    (f := fun u (a : LongCodeValue q) =>
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u *
        longCodePaperRealCoordEval u a)]
  refine Finset.sum_eq_zero ?_
  intro u hu
  rw [Probability.avg_mul_left]
  rw [avg_longCodePaperRealCoordEval_eq_zero (q := q) u]
  simp

theorem gaussianMean_longCodePaperRealGaussianBlock_eq_zero
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => longCodePaperRealGaussianBlock (q := q) c y) = 0 := by
  let n := longCodePaperRealActiveGaussianDim q
  unfold Gaussian.gaussianMean gaussianMean longCodePaperRealGaussianBlock
  change
    ∫ z : Fin n → ℝ,
      ∑ u : LongCodePaperRealCoord q,
        c u * z ((longCodePaperRealActiveGaussianEquiv q) u) ∂Gaussian.gaussianPi n = 0
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero ?_
    intro u hu
    calc
      ∫ z : Fin n → ℝ,
          c u * z ((longCodePaperRealActiveGaussianEquiv q) u) ∂Gaussian.gaussianPi n
        = c u *
            ∫ z : Fin n → ℝ,
              z ((longCodePaperRealActiveGaussianEquiv q) u) ∂Gaussian.gaussianPi n := by
                rw [MeasureTheory.integral_const_mul]
      _ = 0 := by
            rw [Gaussian.Multilinear.integral_pi_apply_gaussianPi]
            ring
  · intro u hu
    simpa [Gaussian.gaussianPi] using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := (longCodePaperRealActiveGaussianEquiv q) u)
        (f := fun t : ℝ => c u * t)
        (_root_.Gaussian.integrable_id_gaussianReal.const_mul (c u)))

/-- The third absolute moment of the real Gaussian block matching the active discrete block at
coordinate `k`, with coefficients `longCodePaperCoordinateDiscreteRealCoeff`. -/
def longCodePaperRealGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun y =>
      |longCodePaperRealGaussianBlock (q := q)
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y| ^ 3)

/-- The one-step Taylor comparison in the real local model: if `|Ψ'''| ≤ M`, the average of
`Ψ(base + discrete block)` over the `k`-th coordinate and the Gaussian mean of
`Ψ(base + matching real Gaussian block)` differ by at most `M / 6` times the sum of the two third
absolute moments. -/
theorem abs_longCodePaperCoordinateRealCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    |Probability.avg (fun a =>
        Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z +
            longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z)) -
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun y =>
            Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z +
                longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperCoordinateDiscreteRealCoeff
                    (q := q) (R := R) γ d k h x z) y))|
      ≤
    M * ((1 : ℝ) / 6) *
      (longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z +
        longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z) := by
  set Q := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z
  set D := fun a : LongCodeValue q =>
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z
  set G := fun y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
    longCodePaperRealGaussianBlock (q := q)
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y
  let quad :=
    Ψ Q + (iteratedDeriv 2 Ψ Q / 2) *
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ 2
  have hdisc_rem :
      |Probability.avg (fun a => Ψ (Q + D a)) - quad|
        ≤
      M * ((1 : ℝ) / 6) *
        longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z := by
    have hD0 : Probability.avg (fun a : LongCodeValue q => D a) = 0 := by
      simpa [D] using
        avg_longCodePaperCoordinateDiscreteRealBlock_eq_zero
          (q := q) (R := R) γ d k h x z
    have hlin0 : Probability.avg (fun a : LongCodeValue q => deriv Ψ Q * D a) = 0 := by
      rw [Probability.avg_const_mul (f := D) (c := deriv Ψ Q), hD0]
      simp
    have hquadavg :
        Probability.avg (fun a : LongCodeValue q =>
          Ψ Q + deriv Ψ Q * D a + (iteratedDeriv 2 Ψ Q / 2) * (D a) ^ 2) = quad := by
      calc
        Probability.avg (fun a : LongCodeValue q =>
            Ψ Q + deriv Ψ Q * D a + (iteratedDeriv 2 Ψ Q / 2) * (D a) ^ 2)
          =
        Probability.avg (fun _ : LongCodeValue q => Ψ Q) +
          Probability.avg (fun a : LongCodeValue q => deriv Ψ Q * D a) +
          Probability.avg (fun a : LongCodeValue q => (iteratedDeriv 2 Ψ Q / 2) * (D a) ^ 2) := by
            unfold Probability.avg
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            ring
        _ =
        Ψ Q + (iteratedDeriv 2 Ψ Q / 2) *
          Probability.avg (fun a : LongCodeValue q => (D a) ^ 2) := by
            rw [show Probability.avg (fun _ : LongCodeValue q => Ψ Q) = Ψ Q by
                simpa using avg_const (α := LongCodeValue q) (c := Ψ Q)]
            rw [hlin0, Probability.avg_mul_left]
            ring
        _ = quad := by
            unfold quad
            rw [show Probability.avg (fun a : LongCodeValue q => (D a) ^ 2)
                =
                ∑ u : LongCodePaperRealCoord q,
                  (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ 2 by
                  exact avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
                    (q := q) (R := R) γ d k h x z]
    have hsub :
        Probability.avg (fun a => Ψ (Q + D a)) - quad
          =
        Probability.avg (fun a =>
          Ψ (Q + D a) -
            (Ψ Q + deriv Ψ Q * D a + (iteratedDeriv 2 Ψ Q / 2) * (D a) ^ 2)) := by
      rw [← hquadavg]
      unfold Probability.avg
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub]
    have hmajor :
        M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z
          =
        Probability.avg (fun a : LongCodeValue q => M * ((1 : ℝ) / 6) * |D a| ^ 3) := by
      unfold longCodePaperCoordinateDiscreteCubicMajorant
      rw [Probability.avg_mul_left]
    refine le_trans (Probability.abs_avg_le_avg_abs _) ?_
    rw [hmajor]
    exact Slice.avg_le_avg_of_mono (fun a _ => by
      have hrem :=
        abs_sub_explicit_taylor_two_le_sixth
          (x := Q) (δ := D a) (M := M) hΨ
      simpa [D] using hrem)
  have hgauss_rem :
      |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y)) - quad|
        ≤
      M * ((1 : ℝ) / 6) *
        longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z := by
    let n := longCodePaperRealActiveGaussianDim q
    let a : Fin n → ℝ := fun j =>
      longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z
        ((longCodePaperRealActiveGaussianEquiv q).symm j)
    have hblock :
        ∀ y : Fin n → ℝ, G y = Gaussian.linearFunctional a y := by
      intro y
      unfold G longCodePaperRealGaussianBlock Gaussian.linearFunctional a
      exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
        (fun u : LongCodePaperRealCoord q =>
          longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u *
            y ((longCodePaperRealActiveGaussianEquiv q) u))
        (fun j : Fin n => a j * y j)
        (by
          intro u
          simp [a, n])
    have hG_lin_int :
        Integrable G (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_linearFunctional a).congr ?_
      filter_upwards with y
      rw [hblock y]
    have hG_sq_int :
        Integrable (fun y : Fin n → ℝ => (G y) ^ 2)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_sq_linearFunctional a).congr ?_
      filter_upwards with y
      rw [hblock y]
    have hG_cube_int :
        Integrable (fun y : Fin n → ℝ => |G y| ^ (3 : ℕ))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_abs_linearFunctional_pow_three a).congr ?_
      filter_upwards with y
      rw [hblock y]
    have hG0 :
        Gaussian.gaussianMean n G = 0 := by
      simpa [G] using
        gaussianMean_longCodePaperRealGaussianBlock_eq_zero (q := q)
          (c := longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z)
    have hlin0g :
        Gaussian.gaussianMean n (fun y => deriv Ψ Q * G y) = 0 := by
      have hswap :
          Gaussian.gaussianMean n (fun y => deriv Ψ Q * G y) = Gaussian.gaussianMean n (fun y => G y * deriv Ψ Q) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro y
        ring
      rw [hswap, gaussianMean_mul_const, hG0]
      ring
    let T : (Fin n → ℝ) → ℝ := fun y =>
      Ψ Q + deriv Ψ Q * G y + (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)
    have hT_int :
        Integrable T (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hconst_int :
          Integrable (fun _ : Fin n → ℝ => Ψ Q)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        exact integrable_const (c := Ψ Q)
      have hlin_int :
          Integrable (fun y : Fin n → ℝ => deriv Ψ Q * G y)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        hG_lin_int.const_mul (deriv Ψ Q)
      have hsq_int :
          Integrable (fun y : Fin n → ℝ => (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        refine (hG_sq_int.const_mul (iteratedDeriv 2 Ψ Q / 2)).congr ?_
        filter_upwards with y
        ring
      refine (hconst_int.add (hlin_int.add hsq_int)).congr ?_
      filter_upwards with y
      dsimp [T]
      ring
    have hT_mean :
        Gaussian.gaussianMean n T = quad := by
      have hconst_int :
          Integrable (fun _ : Fin n → ℝ => Ψ Q)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        exact integrable_const (c := Ψ Q)
      have hlin_int :
          Integrable (fun y : Fin n → ℝ => deriv Ψ Q * G y)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        hG_lin_int.const_mul (deriv Ψ Q)
      have hsq_int :
          Integrable (fun y : Fin n → ℝ => (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        refine (hG_sq_int.const_mul (iteratedDeriv 2 Ψ Q / 2)).congr ?_
        filter_upwards with y
        ring
      calc
        Gaussian.gaussianMean n T
            =
          Gaussian.gaussianMean n (fun _ : Fin n → ℝ => Ψ Q) +
            Gaussian.gaussianMean n
              (fun y : Fin n → ℝ => deriv Ψ Q * G y + (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)) := by
                have hTsplit :
                    T =
                      (fun y : Fin n → ℝ =>
                        Ψ Q + (deriv Ψ Q * G y + (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))) := by
                  funext y
                  dsimp [T]
                  ring
                have hTsplit' :
                    (fun y : Fin n → ℝ =>
                      Ψ Q + (deriv Ψ Q * G y + (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)))
                      =
                    (fun _ : Fin n → ℝ => Ψ Q) +
                      (fun y : Fin n → ℝ =>
                        deriv Ψ Q * G y + (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)) := by
                  funext y
                  simp only [Pi.add_apply]
                rw [hTsplit, hTsplit']
                unfold Gaussian.gaussianMean _root_.gaussianMean
                simpa using MeasureTheory.integral_add hconst_int (hlin_int.add hsq_int)
        _ =
          Gaussian.gaussianMean n (fun _ : Fin n → ℝ => Ψ Q) +
            (Gaussian.gaussianMean n (fun y : Fin n → ℝ => deriv Ψ Q * G y) +
              Gaussian.gaussianMean n
                (fun y : Fin n → ℝ => (G y) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))) := by
                  congr 1
                  unfold Gaussian.gaussianMean _root_.gaussianMean
                  simpa using MeasureTheory.integral_add hlin_int hsq_int
        _ = quad := by
          unfold quad
          rw [show Gaussian.gaussianMean n (fun _ : Fin n → ℝ => Ψ Q) = Ψ Q by
              unfold Gaussian.gaussianMean _root_.gaussianMean
              simp]
          rw [hlin0g]
          rw [gaussianMean_mul_const]
          rw [show Gaussian.gaussianMean n (fun y : Fin n → ℝ => (G y) ^ 2)
              =
              ∑ u : LongCodePaperRealCoord q,
                (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ 2 by
                exact gaussianMean_sq_longCodePaperRealGaussianBlock (q := q)
                  (c := longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z)]
          ring
    have hrem_int :
        Integrable
          (fun y : Fin n → ℝ =>
            Ψ (Q + G y) - T y)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hmeas :
          AEStronglyMeasurable
            (fun y : Fin n → ℝ => Ψ (Q + G y) - T y)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        have hG_meas : Measurable G := by
          have hG_eq : G = fun y : Fin n → ℝ => Gaussian.linearFunctional a y := by
            funext y
            rw [hblock y]
          rw [hG_eq]
          exact Gaussian.linearFunctional_measurable a
        have hEval_meas : Measurable (fun y : Fin n → ℝ => Ψ (Q + G y)) := by
          exact hΨ.1.continuous.measurable.comp (measurable_const.add hG_meas)
        exact hEval_meas.aestronglyMeasurable.sub hT_int.aestronglyMeasurable
      refine ((hG_cube_int.const_mul (M * ((1 : ℝ) / 6))).mono' hmeas ?_)
      filter_upwards with y
      dsimp [T]
      have hfac_nonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
        have hM_nonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
        positivity
      have hrem :=
        abs_sub_explicit_taylor_two_le_sixth
          (x := Q) (δ := G y) (M := M) hΨ
      simpa [G, abs_mul, abs_of_nonneg hfac_nonneg, mul_assoc, mul_left_comm, mul_comm]
        using hrem
    have hEval_int :
        Integrable (fun y : Fin n → ℝ => Ψ (Q + G y))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (hrem_int.add hT_int).congr ?_
      filter_upwards with y
      dsimp [T]
      ring
    have hsub :
        Gaussian.gaussianMean n (fun y => Ψ (Q + G y)) - quad
          =
        Gaussian.gaussianMean n (fun y => Ψ (Q + G y) - T y) := by
      rw [← hT_mean]
      exact (gaussianMean_sub hEval_int hT_int).symm
    rw [hsub]
    have hG_int :
        Integrable
          (fun y =>
            M * ((1 : ℝ) / 6) *
              |longCodePaperRealGaussianBlock (q := q)
                (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y| ^ 3)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hlin :
          Integrable (fun y : Fin n → ℝ => |Gaussian.linearFunctional a y| ^ (3 : ℕ))
            (Gaussian.gaussianPi n) := Gaussian.integrable_abs_linearFunctional_pow_three a
      have h_eq :
          (fun y : Fin n → ℝ =>
            M * ((1 : ℝ) / 6) *
              |longCodePaperRealGaussianBlock (q := q)
                (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y| ^ 3)
            =
          fun y : Fin n → ℝ => |Gaussian.linearFunctional a y| ^ (3 : ℕ) * (M * ((1 : ℝ) / 6)) := by
        funext y
        have hblock :
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z) y
              =
            Gaussian.linearFunctional a y := by
          unfold longCodePaperRealGaussianBlock Gaussian.linearFunctional a
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q =>
              longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u *
                y ((longCodePaperRealActiveGaussianEquiv q) u))
            (fun j : Fin n => a j * y j)
            (by
              intro u
              simp [a, n])
        rw [hblock]
        ring
      rw [h_eq]
      simpa [mul_comm] using hlin.const_mul (M * ((1 : ℝ) / 6))
    refine le_trans (abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_) ?_
    · intro y
      have hrem :=
        abs_sub_explicit_taylor_two_le_sixth
          (x := Q) (δ := G y) (M := M) hΨ
      simpa [T, G, mul_assoc, mul_left_comm, mul_comm]
        using hrem
    · have hmajor :
          M * ((1 : ℝ) / 6) *
              longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z
            =
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
            (fun y =>
              M * ((1 : ℝ) / 6) *
                |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperCoordinateDiscreteRealCoeff
                    (q := q) (R := R) γ d k h x z) y| ^ 3) := by
        unfold longCodePaperRealGaussianCubicMajorant
        symm
        calc
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun y =>
                M * ((1 : ℝ) / 6) *
                  |longCodePaperRealGaussianBlock (q := q)
                    (longCodePaperCoordinateDiscreteRealCoeff
                      (q := q) (R := R) γ d k h x z) y| ^ 3)
            =
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun y =>
                |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperCoordinateDiscreteRealCoeff
                    (q := q) (R := R) γ d k h x z) y| ^ 3 *
                  (M * ((1 : ℝ) / 6))) := by
                refine Gaussian.gaussianMean_eq_of_pointwise ?_
                intro y
                ring
          _ =
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun y =>
                |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperCoordinateDiscreteRealCoeff
                    (q := q) (R := R) γ d k h x z) y| ^ 3) *
              (M * ((1 : ℝ) / 6)) := by
                simp [gaussianMean_mul_const]
          _ = M * ((1 : ℝ) / 6) *
              longCodePaperRealGaussianCubicMajorant (q := q) (R := R) γ d k h x z := by
                simp [longCodePaperRealGaussianCubicMajorant, mul_comm, mul_assoc]
      rw [hmajor]
  have hmain :
      |Probability.avg (fun a => Ψ (Q + D a)) - Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun y => Ψ (Q + G y))|
        ≤
      |Probability.avg (fun a => Ψ (Q + D a)) - quad| +
        |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y)) - quad| := by
    calc
      |Probability.avg (fun a => Ψ (Q + D a)) -
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y))|
        =
      |(Probability.avg (fun a => Ψ (Q + D a)) - quad) -
          (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y)) - quad)| := by
            ring_nf
      _ ≤
          |Probability.avg (fun a => Ψ (Q + D a)) - quad| +
            |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y)) - quad| := by
              have htri :=
                abs_sub_le (Probability.avg (fun a => Ψ (Q + D a))) quad
                  (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y)))
              have hcomm :
                  |quad + -Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y))|
                    =
                  |-quad + Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y))| := by
                rw [show quad + -Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y))
                    =
                  -(-quad + Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun y => Ψ (Q + G y))) by
                      ring]
                rw [abs_neg]
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, hcomm] using htri
  exact le_trans hmain (by linarith [hdisc_rem, hgauss_rem])
