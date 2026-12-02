import UniqueGames.LongCodeMOO.Coordinates.Concrete.Gaussian

/-!
# Test-function expectations in the one-coordinate replacement step

For a test function `Ψ`, this file defines the quantities compared at step `k` of the
replacement proof of the invariance principle: the expectation of `Ψ` of the hybrid polynomial
with the active coordinate discrete (averaged over `x k`) or Gaussian (averaged over `z`), their
second-order approximations `Ψ(Qtilde) + Ψ''(Qtilde)/2 · E[block²]`, and the third-moment
majorants `E|block|³` that bound the remainders. The estimates themselves are in
`UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox`.
-/

namespace UniqueGames
section

noncomputable section

/-- The discrete-side expectation at step `k`: the average over the active coordinate `x k ∈ [q]`
of `Ψ` applied to the hybrid polynomial with the active coordinate discrete. -/
def longCodePaperCoordinateDiscreteEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    Ψ (longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
      (Function.update x k a) z))

/-- The second-order approximation of `longCodePaperCoordinateDiscreteEval`:
`Ψ(Qtilde) + Ψ''(Qtilde)/2 · E_{x k}[block²]`, where `block` is the discrete active increment. -/
def longCodePaperCoordinateDiscreteQuadraticApprox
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

/-- The discrete third-moment majorant `E_{x k}|block|³` of the discrete active increment. -/
def longCodePaperCoordinateDiscreteCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    |longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z| ^ 3)

/-- The Gaussian-side expectation at step `k`: the Gaussian mean over `z` of `Ψ` applied to the
hybrid polynomial with the active coordinate Gaussian. -/
def longCodePaperCoordinateGaussianEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z))

/-- The second-order approximation of `longCodePaperCoordinateGaussianEval`: the Gaussian mean
of `Ψ(Qtilde) + Ψ''(Qtilde)/2 · ∑_a c_a²`, where `c_a` is the coefficient of the active Gaussian
variable `z_{(k, a)}` in the Gaussian active increment. -/
def longCodePaperCoordinateGaussianQuadraticApprox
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

/-- The Gaussian third-moment majorant `E_z|block|³` of the Gaussian active increment. -/
def longCodePaperCoordinateGaussianCubicMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z =>
      |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3)

/-- The discrete-side expectation `longCodePaperCoordinateDiscreteEval`, further averaged over
the Gaussian variables `z`. -/
def longCodePaperCoordinateDiscreteGaussianAveragedEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => longCodePaperCoordinateDiscreteEval (q := q) (R := R) γ d k h Ψ x z)

/-- The second-order approximation `longCodePaperCoordinateDiscreteQuadraticApprox`, averaged
over the Gaussian variables `z`. -/
def longCodePaperCoordinateDiscreteGaussianQuadraticApprox
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : ℝ :=
  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
    (fun z => longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z)

end

end
end UniqueGames
