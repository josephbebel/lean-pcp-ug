import UniqueGames.LongCodeMOO.Coordinates.Concrete.Defs
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.PointwiseReduction

/-!
# Second-order comparison at one coordinate

This file proves the Taylor estimates of step `k` of the replacement proof of the invariance
principle, for `Ψ` that is `C^3` with `|Ψ'''| ≤ M`. Each of the discrete-side and Gaussian-side
expectations of `Ψ` differs from its second-order approximation at `Qtilde` by at most `M/6`
times the corresponding third-moment majorant.

`abs_longCodePaperCoordinateConcreteCommonApprox_le` combines them. It assumes the identity
`hquad_exact`, which writes the Gaussian second-order approximation as the Gaussian mean of the
second-order Taylor polynomial at `Qtilde`, and the comparison `hquad_gap` of the two
second-order terms; it concludes that the discrete and Gaussian expectations differ by at most
`M/3` times the sum of the two third-moment majorants.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A copy of `longCodePaperCoordinateDiscreteEval`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateDiscreteEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    Ψ (longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
      (Function.update x k a) z))

/-- A copy of `longCodePaperCoordinateDiscreteQuadraticApprox`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateDiscreteQuadraticApprox
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
    (iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ 2)

/-- A copy of `longCodePaperCoordinateDiscreteCubicMajorant`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateDiscreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    |longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z| ^ 3)

/-- A copy of `longCodePaperCoordinateGaussianEval`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateGaussianEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))

/-- A copy of `longCodePaperCoordinateGaussianQuadraticApprox`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateGaussianQuadraticApprox
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z =>
      Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)

/-- A copy of `longCodePaperCoordinateGaussianCubicMajorant`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z =>
      |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3)

/-- A copy of `longCodePaperCoordinateDiscreteGaussianAveragedEval`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateDiscreteGaussianAveragedEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z)

/-- A copy of `longCodePaperCoordinateDiscreteGaussianQuadraticApprox`, not used elsewhere. -/
def legacyCommonApproxLongCodePaperCoordinateDiscreteGaussianQuadraticApprox
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z)

/-- `|E F| ≤ E G` for Gaussian means when `|F| ≤ G` pointwise and `G` is integrable. -/
lemma abs_gaussianMean_le_gaussianMean_of_abs_le
    {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (hG :
      Integrable G
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hFG : ∀ z, |F z| ≤ G z) :
    |Gaussian.gaussianMean n F| ≤ Gaussian.gaussianMean n G := by
  unfold Gaussian.gaussianMean
  refine le_trans (MeasureTheory.abs_integral_le_integral_abs (μ := _)) ?_
  exact MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => abs_nonneg (F z))
    hG
    (Filter.Eventually.of_forall hFG)

/-- The Gaussian mean commutes with multiplication by a constant on the right. -/
lemma gaussianMean_mul_const
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (c : ℝ) :
    Gaussian.gaussianMean n (fun z => f z * c) =
      Gaussian.gaussianMean n f * c := by
  unfold Gaussian.gaussianMean gaussianMean
  rw [MeasureTheory.integral_mul_const]

/-- Discrete side, at fixed `z`: the average over `x k` of `Ψ` of the hybrid polynomial differs
from its second-order approximation at `Qtilde` by at most `M/6 · E_{x k}|block|³`. -/
theorem abs_longCodePaperCoordinateDiscreteEval_sub_quadraticApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    |longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z -
        longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z|
      ≤
    M * ((1 : ℝ) / 6) *
      longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z := by
  let Remainder : LongCodeValue q → ℝ := fun a =>
    Ψ (longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
        (Function.update x k a) z) -
      (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
        deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
          longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z +
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z) ^ 2)
  have hEq :
      longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z -
          longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z
        =
      Probability.avg Remainder := by
    have hconst :
        Probability.avg (fun _ : LongCodeValue q =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z))
          =
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) := by
      unfold Probability.avg
      simp [NeZero.ne q]
    have hquad_avg :
        Probability.avg (fun a : LongCodeValue q =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
                (Function.update x k a) z) / 2) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z) ^ 2)
          =
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          Probability.avg (fun a : LongCodeValue q =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z) ^ 2) :=
      avg_longCodePaperCoordinateQuadraticDiscrete_eq_coeff_mul_avgSq
        (q := q) (R := R) γ d k h Ψ x z
    have hbase :
        ∀ a : LongCodeValue q,
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
            (Function.update x k a) z)
            =
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) := by
      intro a
      simp [longCodePaperCoordinateBase_update_discrete_active]
    have hlin :
        Probability.avg (fun a : LongCodeValue q =>
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z) = 0 :=
      by
        simpa [hbase] using
          (avg_longCodePaperCoordinateLinearDiscrete_eq_zero
            (q := q) (R := R) γ d k h Ψ x z)
    have hquad_avg' :
        Probability.avg (fun a : LongCodeValue q =>
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z) ^ 2)
          =
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          Probability.avg (fun a : LongCodeValue q =>
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
              (Function.update x k a) z) ^ 2) := by
      simpa [longCodePaperCoordinateBase_update_discrete_active] using hquad_avg
    have hmanual :
        Probability.avg (fun a : LongCodeValue q =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
                (Function.update x k a) z +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
                (Function.update x k a) z) ^ 2)
          =
        Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            Probability.avg (fun a : LongCodeValue q =>
              (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
                (Function.update x k a) z) ^ 2) := by
      rw [Probability.avg_add, Probability.avg_add, hconst, hlin, hquad_avg']
      ring
    unfold longCodePaperCoordinateDiscreteEval
      longCodePaperCoordinateDiscreteQuadraticApprox Remainder
    rw [Probability.avg_sub, hmanual]
  rw [hEq]
  refine le_trans (Probability.abs_avg_le_avg_abs Remainder) ?_
  have hmajor :
      M * ((1 : ℝ) / 6) *
          longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z
        =
      Probability.avg (fun a : LongCodeValue q =>
        M * ((1 : ℝ) / 6) *
          |longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z| ^ 3) := by
    unfold longCodePaperCoordinateDiscreteCubicMajorant
    symm
    exact Probability.avg_mul_left
      (f := fun a : LongCodeValue q =>
        |longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z| ^ 3)
      (c := M * ((1 : ℝ) / 6))
  rw [hmajor]
  refine Probability.avg_le_avg ?_
  intro a
  dsimp [Remainder]
  have hrem :=
    abs_longCodePaperCoordinateDiscrete_remainder_le
      (q := q) (R := R) γ d k h Ψ M hΨ (Function.update x k a) z
  simpa [longCodePaperCoordinateBase_update_discrete_active] using hrem

/-- Gaussian side: given the integrability hypotheses and the identity `hquad_exact` expressing
the second-order approximation as the Gaussian mean of the Taylor polynomial at `Qtilde`, the
Gaussian expectation of `Ψ` of the hybrid polynomial differs from it by at most
`M/6 · E_z|block|³`. -/
theorem abs_longCodePaperCoordinateGaussianEval_sub_quadraticApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hQuad_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_exact :
      longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x =
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
              deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
                longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
              (iteratedDeriv 2 Ψ
                  (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
                (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2))
    (hG_int :
      Integrable
        (fun z =>
          M * ((1 : ℝ) / 6) *
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    |longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x|
      ≤
    M * ((1 : ℝ) / 6) *
      longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x := by
  have hsub :
      longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z) -
            (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
              deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
                longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
              (iteratedDeriv 2 Ψ
                  (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
                (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2)) := by
    rw [hquad_exact]
    unfold longCodePaperCoordinateGaussianEval
    exact (gaussianMean_sub hEval_int hQuad_int).symm
  rw [hsub]
  have hmajor :
      M * ((1 : ℝ) / 6) *
          longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          M * ((1 : ℝ) / 6) *
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3) := by
    unfold longCodePaperCoordinateGaussianCubicMajorant
    symm
    calc
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            M * ((1 : ℝ) / 6) *
              |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3 *
              (M * ((1 : ℝ) / 6))) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro z
            ring
      _ =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3) *
          (M * ((1 : ℝ) / 6)) := by
            simp [gaussianMean_mul_const]
      _ = M * ((1 : ℝ) / 6) *
          longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x := by
            simp [longCodePaperCoordinateGaussianCubicMajorant, mul_comm, mul_assoc]
  rw [hmajor]
  refine abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_
  intro z
  have hrem :=
    abs_longCodePaperCoordinateGaussian_remainder_le
      (q := q) (R := R) γ d k h Ψ M hΨ x z
  simpa using hrem

/-- Discrete side averaged over `z`: the error of the second-order approximation is at most
`M/6 · E_z E_{x k}|block|³`. -/
theorem abs_longCodePaperCoordinateDiscreteGaussianEval_sub_quadraticApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (hEval_int :
      Integrable
        (fun z =>
          longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hQuad_int :
      Integrable
        (fun z =>
          longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hG_int :
      Integrable
        (fun z =>
          M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox (q := q) (R := R) γ d k h Ψ x|
      ≤
    M * ((1 : ℝ) / 6) *
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z) := by
  have hsub :
      longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z -
            longCodePaperCoordinateDiscreteQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x z) := by
    unfold longCodePaperCoordinateDiscreteGaussianAveragedEval
      longCodePaperCoordinateDiscreteGaussianQuadraticApprox
    exact (gaussianMean_sub hEval_int hQuad_int).symm
  rw [hsub]
  have hmajor :
      M * ((1 : ℝ) / 6) *
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z => longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x z)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x z) := by
    symm
    calc
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            M * ((1 : ℝ) / 6) *
              longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d k h x z)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d k h x z *
              (M * ((1 : ℝ) / 6))) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro z
            ring
      _ =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateDiscreteCubicMajorant
              (q := q) (R := R) γ d k h x z) *
          (M * ((1 : ℝ) / 6)) := by
            simp [gaussianMean_mul_const]
      _ = M * ((1 : ℝ) / 6) *
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d k h x z) := by
            ring
  rw [hmajor]
  refine abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_
  intro z
  have hpoint :=
    abs_longCodePaperCoordinateDiscreteEval_sub_quadraticApprox_le
      (q := q) (R := R) γ d k h Ψ M hΨ x z
  simpa [longCodePaperCoordinateDiscreteCubicMajorant] using hpoint

/-- One-coordinate comparison at step `k`: if the two second-order terms differ by at most
`M/6` times the sum of the third-moment majorants (`hquad_gap`), then
`|E[Ψ(discrete hybrid)] - E[Ψ(Gaussian hybrid)]|` is at most
`M/3 · (E|discrete block|³ + E|Gaussian block|³)`. -/
theorem abs_longCodePaperCoordinateConcreteCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (hdisc_eval_int :
      Integrable
        (fun z =>
          longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hdisc_quad_int :
      Integrable
        (fun z =>
          longCodePaperCoordinateDiscreteQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hdisc_cube_int :
      Integrable
        (fun z =>
          M * ((1 : ℝ) / 6) *
            longCodePaperCoordinateDiscreteCubicMajorant (q := q) (R := R) γ d k h x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hgauss_eval_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hgauss_quad_int :
      Integrable
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_exact :
      longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
            (iteratedDeriv 2 Ψ
                (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2))
    (hgauss_cube_int :
      Integrable
        (fun z =>
          M * ((1 : ℝ) / 6) *
            |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hquad_gap :
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x|
      ≤
      M * ((1 : ℝ) / 6) * (
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x z) +
        longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x)) :
    |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x|
      ≤
    M * ((1 : ℝ) / 3) * (
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z => longCodePaperCoordinateDiscreteCubicMajorant
          (q := q) (R := R) γ d k h x z) +
      longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x) := by
  have hdisc :=
    abs_longCodePaperCoordinateDiscreteGaussianEval_sub_quadraticApprox_le
      (q := q) (R := R) γ d k h Ψ M hΨ x
      hdisc_eval_int hdisc_quad_int hdisc_cube_int
  have hgauss :=
    abs_longCodePaperCoordinateGaussianEval_sub_quadraticApprox_le
      (q := q) (R := R) γ d k h Ψ M hΨ x
      hgauss_eval_int hgauss_quad_int hquad_exact hgauss_cube_int
  have hmain :
      |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x|
        ≤
      |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x| +
        |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x| +
        |longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
          longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x| := by
    have hsplit :
        longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x
          =
        (longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x) +
          ((longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d k h Ψ x) +
            (longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x)) := by
      ring
    rw [hsplit]
    have h1 :
        |(longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x) +
          ((longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d k h Ψ x) +
            (longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x))|
          ≤
        |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x| +
          |(longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianQuadraticApprox
                (q := q) (R := R) γ d k h Ψ x) +
            (longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x -
              longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x)| :=
      abs_add_le _ _
    have h2 :
        |(longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x) +
          (longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x)|
          ≤
        |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d k h Ψ x| +
          |longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x -
            longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x| :=
      abs_add_le _ _
    linarith
  calc
    |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x|
      ≤
    |longCodePaperCoordinateDiscreteGaussianAveragedEval (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x| +
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x| +
      |longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x -
        longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x| := hmain
    _ ≤ M * ((1 : ℝ) / 3) * (
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z => longCodePaperCoordinateDiscreteCubicMajorant
            (q := q) (R := R) γ d k h x z) +
        longCodePaperCoordinateGaussianCubicMajorant (q := q) (R := R) γ d k h x) := by
          have hgauss' :
              |longCodePaperCoordinateGaussianQuadraticApprox
                  (q := q) (R := R) γ d k h Ψ x -
                longCodePaperCoordinateGaussianEval (q := q) (R := R) γ d k h Ψ x|
                ≤
              M * ((1 : ℝ) / 6) *
                longCodePaperCoordinateGaussianCubicMajorant
                  (q := q) (R := R) γ d k h x := by
            simpa [abs_sub_comm] using hgauss
          linarith

end

end
end UniqueGames
