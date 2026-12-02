import UniqueGames.LongCodeMOO.RealChain.Basic
import UniqueGames.LongCodeMOO.RealChain.Ensemble.CommonApprox
import Gaussian.Linear.Integrability
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Common quadratic approximation for one replacement step

For a fixed coordinate `k`, a fixed cube point `x`, and fixed values `y` of the Gaussian
coordinates, the active discrete block and the active real Gaussian block of the replacement
chain of `UniqueGames.LongCodeMOO.RealChain.Basic` have mean zero and the same second moment. Both
are therefore approximated by the same second-order Taylor polynomial of `Ψ` around the base, and
`abs_longCodePaperRealChainCommonApprox_le` bounds the difference of the two averages by `M / 6`
times the sum of their third absolute moments, where `M` bounds `|Ψ'''|`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

/-- The third absolute moment `E_a |D(x[k ↦ a])|³` of the active discrete block at coordinate
`k`, averaged over the value `a` of that coordinate. -/
def longCodePaperRealChainDiscreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    |longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) y| ^ 3)

/-- The third absolute moment `E_{yk} |G(yk)|³` of the active Gaussian block at coordinate `k`,
with coefficients `longCodePaperRealChainCoordCoeff`. -/
def longCodePaperRealChainGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun yk =>
      |longCodePaperRealGaussianBlock (q := q)
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3)

theorem avg_longCodePaperRealChainDiscreteBlock_update_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y) = 0 := by
  let coeff := longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
  have hdecomp :
      ∀ a : LongCodeValue q,
        longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y
          =
        longCodePaperRealCoordLinearCombo (q := q) coeff a := by
    intro a
    simpa [coeff, longCodePaperRealCoordLinearCombo] using
      longCodePaperRealChainDiscreteBlock_update_eq_sum_realCoords
        (q := q) (R := R) γ d k h x y a
  calc
    Probability.avg (fun a : LongCodeValue q =>
        longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y)
      =
    Probability.avg (fun a : LongCodeValue q =>
        longCodePaperRealCoordLinearCombo (q := q) coeff a) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [hdecomp a]
    _ = 0 := by
          simpa using avg_longCodePaperRealCoordLinearCombo_eq_zero (q := q) coeff

theorem avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y) ^ 2)
      =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ 2 := by
  let coeff :=
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
  have hdecomp :
      ∀ a : LongCodeValue q,
        longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y
        =
        longCodePaperRealCoordLinearCombo (q := q) coeff a := by
    intro a
    simpa [longCodePaperRealCoordLinearCombo, coeff] using
      longCodePaperRealChainDiscreteBlock_update_eq_sum_realCoords
        (q := q) (R := R) γ d k h x y a
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y) ^ 2)
      =
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealCoordLinearCombo (q := q) coeff a) ^ 2) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [hdecomp a]
    _ = ∑ u : LongCodePaperRealCoord q, coeff u ^ 2 := by
          simpa using avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) coeff

theorem avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_gaussianMean_sq_realGaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y) ^ 2)
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk) ^ 2) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) y) ^ 2)
      =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ 2 := by
        exact avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
          (q := q) (R := R) γ d k h x y
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk) ^ 2) := by
        symm
        simpa [Gaussian.gaussianMean] using
          gaussianMean_sq_longCodePaperRealGaussianBlock (q := q)
            (c := longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)

/-- The one-step Taylor comparison: if `|Ψ'''| ≤ M`, the averages of `Ψ(Q + D)` over the `k`-th
discrete coordinate and of `Ψ(Q + G)` over the active Gaussian block differ by at most `M / 6`
times the sum of the two third absolute moments. -/
theorem abs_longCodePaperRealChainCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let Q := longCodePaperRealChainBase (q := q) (R := R) γ d k h x y
    let D := fun a : LongCodeValue q =>
      longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y
    let G := fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
      longCodePaperRealGaussianBlock (q := q)
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk
    |Probability.avg (fun a => Ψ (Q + D a)) -
        Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk))|
      ≤
    M * ((1 : ℝ) / 6) *
      (longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y) := by
  dsimp
  set Q := longCodePaperRealChainBase (q := q) (R := R) γ d k h x y
  set D := fun a : LongCodeValue q =>
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) y
  set G := fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
    longCodePaperRealGaussianBlock (q := q)
      (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk
  let quad :=
    Ψ Q + (iteratedDeriv 2 Ψ Q / 2) *
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ 2
  have hdisc_rem :
      |Probability.avg (fun a => Ψ (Q + D a)) - quad|
        ≤
      M * ((1 : ℝ) / 6) *
        longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y := by
    have hsub :
        Probability.avg (fun a => Ψ (Q + D a)) - quad
          =
        Probability.avg (fun a =>
          Ψ (Q + D a) -
            (Ψ Q + deriv Ψ Q * D a + (iteratedDeriv 2 Ψ Q / 2) * (D a) ^ 2)) := by
      have hD0 : Probability.avg (fun a : LongCodeValue q => D a) = 0 := by
        simpa [D] using
          avg_longCodePaperRealChainDiscreteBlock_update_eq_zero
            (q := q) (R := R) γ d k h x y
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
                    (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ 2 by
                    exact avg_sq_longCodePaperRealChainDiscreteBlock_update_eq_sum_sq_realCoeff
                      (q := q) (R := R) γ d k h x y]
      rw [← hquadavg]
      unfold Probability.avg
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub]
    have hmajor :
        M * ((1 : ℝ) / 6) *
            longCodePaperRealChainDiscreteCubicMajorant (q := q) (R := R) γ d k h x y
          =
        Probability.avg (fun a : LongCodeValue q => M * ((1 : ℝ) / 6) * |D a| ^ 3) := by
      unfold longCodePaperRealChainDiscreteCubicMajorant
      rw [Probability.avg_mul_left]
    rw [hmajor]
    refine le_trans (Probability.abs_avg_le_avg_abs _) ?_
    exact Slice.avg_le_avg_of_mono (fun a _ => by
      dsimp [D]
      exact abs_sub_explicit_taylor_two_le_sixth
        (x := Q) (δ := D a) (M := M) hΨ)
  have hgauss_rem :
      |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)) - quad|
        ≤
      M * ((1 : ℝ) / 6) *
        longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y := by
    let n := longCodePaperRealActiveGaussianDim q
    let a : Fin n → ℝ := fun j =>
      longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y
        ((longCodePaperRealActiveGaussianEquiv q).symm j)
    have hblock :
        ∀ yk : Fin n → ℝ, G yk = Gaussian.linearFunctional a yk := by
      intro yk
      unfold G longCodePaperRealGaussianBlock Gaussian.linearFunctional a
      exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
        (fun u : LongCodePaperRealCoord q =>
          longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u *
            yk ((longCodePaperRealActiveGaussianEquiv q) u))
        (fun j : Fin n => a j * yk j)
        (by
          intro u
          simp [a, n])
    have hG_lin_int :
        Integrable G (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_linearFunctional a).congr ?_
      filter_upwards with yk
      rw [hblock yk]
    have hG_sq_int :
        Integrable (fun yk : Fin n → ℝ => (G yk) ^ 2)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_sq_linearFunctional a).congr ?_
      filter_upwards with yk
      rw [hblock yk]
    have hG_cube_int :
        Integrable (fun yk : Fin n → ℝ => |G yk| ^ (3 : ℕ))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (Gaussian.integrable_abs_linearFunctional_pow_three a).congr ?_
      filter_upwards with yk
      rw [hblock yk]
    have hG0 :
        Gaussian.gaussianMean n G = 0 := by
      simpa [G] using
        gaussianMean_longCodePaperRealGaussianBlock_eq_zero (q := q)
          (c := longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)
    have hlin0g :
        Gaussian.gaussianMean n (fun yk => deriv Ψ Q * G yk) = 0 := by
      have hswap :
          Gaussian.gaussianMean n (fun yk => deriv Ψ Q * G yk) =
            Gaussian.gaussianMean n (fun yk => G yk * deriv Ψ Q) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro yk
        ring
      rw [hswap, gaussianMean_mul_const, hG0]
      ring
    let T : (Fin n → ℝ) → ℝ := fun yk =>
      Ψ Q + deriv Ψ Q * G yk + (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)
    have hT_int :
        Integrable T (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hconst_int :
          Integrable (fun _ : Fin n → ℝ => Ψ Q)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        exact integrable_const (c := Ψ Q)
      have hlin_int :
          Integrable (fun yk : Fin n → ℝ => deriv Ψ Q * G yk)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        hG_lin_int.const_mul (deriv Ψ Q)
      have hsq_int :
          Integrable (fun yk : Fin n → ℝ => (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        refine (hG_sq_int.const_mul (iteratedDeriv 2 Ψ Q / 2)).congr ?_
        filter_upwards with yk
        ring
      refine (hconst_int.add (hlin_int.add hsq_int)).congr ?_
      filter_upwards with yk
      dsimp [T]
      ring
    have hT_mean :
        Gaussian.gaussianMean n T = quad := by
      have hconst_int :
          Integrable (fun _ : Fin n → ℝ => Ψ Q)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        exact integrable_const (c := Ψ Q)
      have hlin_int :
          Integrable (fun yk : Fin n → ℝ => deriv Ψ Q * G yk)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        hG_lin_int.const_mul (deriv Ψ Q)
      have hsq_int :
          Integrable (fun yk : Fin n → ℝ => (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        refine (hG_sq_int.const_mul (iteratedDeriv 2 Ψ Q / 2)).congr ?_
        filter_upwards with yk
        ring
      calc
        Gaussian.gaussianMean n T =
            Gaussian.gaussianMean n (fun _ : Fin n → ℝ => Ψ Q) +
              Gaussian.gaussianMean n
                (fun yk : Fin n → ℝ => deriv Ψ Q * G yk + (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)) := by
                  have hTsplit :
                      T =
                        (fun yk : Fin n → ℝ =>
                          Ψ Q + (deriv Ψ Q * G yk + (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))) := by
                    funext yk
                    dsimp [T]
                    ring
                  have hTsplit' :
                      (fun yk : Fin n → ℝ =>
                        Ψ Q + (deriv Ψ Q * G yk + (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))) =
                      (fun _ : Fin n → ℝ => Ψ Q) +
                        (fun yk : Fin n → ℝ =>
                          deriv Ψ Q * G yk + (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2)) := by
                    funext yk
                    simp only [Pi.add_apply]
                  rw [hTsplit, hTsplit']
                  unfold Gaussian.gaussianMean _root_.gaussianMean
                  simpa using MeasureTheory.integral_add hconst_int (hlin_int.add hsq_int)
        _ =
            Gaussian.gaussianMean n (fun _ : Fin n → ℝ => Ψ Q) +
              (Gaussian.gaussianMean n (fun yk : Fin n → ℝ => deriv Ψ Q * G yk) +
                Gaussian.gaussianMean n
                  (fun yk : Fin n → ℝ => (G yk) ^ 2 * (iteratedDeriv 2 Ψ Q / 2))) := by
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
            rw [show Gaussian.gaussianMean n (fun yk : Fin n → ℝ => (G yk) ^ 2) =
                ∑ u : LongCodePaperRealCoord q,
                  (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y u) ^ 2 by
                    exact gaussianMean_sq_longCodePaperRealGaussianBlock (q := q)
                      (c := longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y)]
            ring
    have hrem_int :
        Integrable (fun yk : Fin n → ℝ => Ψ (Q + G yk) - T yk)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hmeas :
          AEStronglyMeasurable (fun yk : Fin n → ℝ => Ψ (Q + G yk) - T yk)
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        have hG_meas : Measurable G := by
          have hG_eq : G = fun yk : Fin n → ℝ => Gaussian.linearFunctional a yk := by
            funext yk
            rw [hblock yk]
          rw [hG_eq]
          exact Gaussian.linearFunctional_measurable a
        have hEval_meas : Measurable (fun yk : Fin n → ℝ => Ψ (Q + G yk)) := by
          exact hΨ.1.continuous.measurable.comp (measurable_const.add hG_meas)
        exact hEval_meas.aestronglyMeasurable.sub hT_int.aestronglyMeasurable
      refine ((hG_cube_int.const_mul (M * ((1 : ℝ) / 6))).mono' hmeas ?_)
      filter_upwards with yk
      dsimp [T]
      have hfac_nonneg : 0 ≤ M * ((1 : ℝ) / 6) := by
        have hM_nonneg : 0 ≤ M := mooUniformThirdDerivBound_nonneg hΨ
        positivity
      have hrem :=
        abs_sub_explicit_taylor_two_le_sixth (x := Q) (δ := G yk) (M := M) hΨ
      simpa [G, abs_mul, abs_of_nonneg hfac_nonneg, mul_assoc, mul_left_comm, mul_comm] using hrem
    have hEval_int :
        Integrable (fun yk : Fin n → ℝ => Ψ (Q + G yk))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      refine (hrem_int.add hT_int).congr ?_
      filter_upwards with yk
      dsimp [T]
      ring
    have hsub :
        Gaussian.gaussianMean n (fun yk => Ψ (Q + G yk)) - quad =
          Gaussian.gaussianMean n (fun yk => Ψ (Q + G yk) - T yk) := by
      rw [← hT_mean]
      exact (gaussianMean_sub hEval_int hT_int).symm
    rw [hsub]
    have hG_int :
        Integrable
          (fun yk =>
            M * ((1 : ℝ) / 6) *
              |longCodePaperRealGaussianBlock (q := q)
                (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3)
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hlin :
          Integrable (fun yk : Fin n → ℝ => |Gaussian.linearFunctional a yk| ^ (3 : ℕ))
            (Gaussian.gaussianPi n) := Gaussian.integrable_abs_linearFunctional_pow_three a
      have h_eq :
          (fun yk : Fin n → ℝ =>
            M * ((1 : ℝ) / 6) *
              |longCodePaperRealGaussianBlock (q := q)
                (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3) =
          fun yk : Fin n → ℝ => |Gaussian.linearFunctional a yk| ^ (3 : ℕ) * (M * ((1 : ℝ) / 6)) := by
        funext yk
        have hblock' :
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk
              =
            Gaussian.linearFunctional a yk := by
          exact hblock yk
        rw [hblock']
        ring
      rw [h_eq]
      simpa [mul_comm] using hlin.const_mul (M * ((1 : ℝ) / 6))
    refine le_trans (abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_) ?_
    · intro yk
      have hrem :=
        abs_sub_explicit_taylor_two_le_sixth (x := Q) (δ := G yk) (M := M) hΨ
      simpa [T, G, mul_assoc, mul_left_comm, mul_comm] using hrem
    · have hmajor :
          M * ((1 : ℝ) / 6) * longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y =
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                M * ((1 : ℝ) / 6) *
                  |longCodePaperRealGaussianBlock (q := q)
                    (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3) := by
        unfold longCodePaperRealChainGaussianCubicMajorant
        symm
        calc
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                M * ((1 : ℝ) / 6) *
                  |longCodePaperRealGaussianBlock (q := q)
                    (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3)
              =
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3 *
                  (M * ((1 : ℝ) / 6))) := by
                    refine Gaussian.gaussianMean_eq_of_pointwise ?_
                    intro yk
                    ring
          _ =
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                |longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk| ^ 3) *
              (M * ((1 : ℝ) / 6)) := by
                simp [gaussianMean_mul_const]
          _ = M * ((1 : ℝ) / 6) * longCodePaperRealChainGaussianCubicMajorant (q := q) (R := R) γ d k h x y := by
                simp [longCodePaperRealChainGaussianCubicMajorant, mul_comm, mul_assoc]
      rw [hmajor]
  have hmain :
      |Probability.avg (fun a => Ψ (Q + D a)) -
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk))|
        ≤
      |Probability.avg (fun a => Ψ (Q + D a)) - quad| +
        |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)) - quad| := by
    calc
      |Probability.avg (fun a => Ψ (Q + D a)) -
          Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk))|
        = |(Probability.avg (fun a => Ψ (Q + D a)) - quad) +
            (quad - Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)))| := by
            ring_nf
      _ ≤
          |Probability.avg (fun a => Ψ (Q + D a)) - quad| +
            |quad - Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk))| := by
              simpa using
                abs_add_le
                  (Probability.avg (fun a => Ψ (Q + D a)) - quad)
                  (quad - Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)))
      _ =
          |Probability.avg (fun a => Ψ (Q + D a)) - quad| +
            |Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)) - quad| := by
              rw [abs_sub_comm quad
                (Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q) (fun yk => Ψ (Q + G yk)))]
  exact le_trans hmain (by linarith [hdisc_rem, hgauss_rem])

end

end
end UniqueGames
