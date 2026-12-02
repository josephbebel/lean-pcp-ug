import UniqueGames.LongCodeMOO.RealChain.Basic

/-!
# Endpoint of the real-basis replacement chain

At step `k = R` every discrete factor has been replaced, so the chain state is a polynomial in the
real-basis Gaussian coordinates alone. This file defines that endpoint polynomial and proves the
endpoint identity `longCodePaperRealChainTestAverage_all_endpoint` for the chain test average.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The complex endpoint polynomial: the sum over characters `β` of degree `≤ d` of
`(1 - γ)^|β| ĥ(β) ∏_j G_j(β, y)`, with real-basis Gaussian factors on every coordinate. -/
def longCodePaperRealChainEndpointPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (fun β =>
      (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        (∏ j : Fin R, longCodePaperRealGaussianFactor (q := q) (R := R) β j y))

/-- The endpoint polynomial of the chain, the real part of
`longCodePaperRealChainEndpointPolyC`. -/
def longCodePaperRealChainEndpointPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y)

theorem longCodePaperRealChainPolyC_all_eq_endpoint
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPolyC (q := q) (R := R) γ d h R x y =
      longCodePaperRealChainEndpointPolyC (q := q) (R := R) γ d h y := by
  classical
  unfold longCodePaperRealChainPolyC longCodePaperRealChainEndpointPolyC
  have hlt :
      Finset.univ.filter (fun j : Fin R => j.1 < R) = Finset.univ := by
    ext j
    simp
  have hge :
      Finset.univ.filter (fun j : Fin R => R ≤ j.1) = (∅ : Finset (Fin R)) := by
    ext j
    simp [Nat.not_le_of_gt j.2]
  simp [hge]

theorem longCodePaperRealChainPoly_all_eq_endpoint
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h R x y =
      longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y := by
  unfold longCodePaperRealChainPoly longCodePaperRealChainEndpointPoly
  rw [longCodePaperRealChainPolyC_all_eq_endpoint (q := q) (R := R) γ d h x y]

/-- The chain test average at step `R` is the Gaussian mean of `Ψ` composed with the endpoint
polynomial `longCodePaperRealChainEndpointPoly γ d h`. -/
@[simp] theorem longCodePaperRealChainTestAverage_all_endpoint
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ R =
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y => Ψ (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y)) := by
  unfold longCodePaperRealChainTestAverage
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h R x y)))
      =
    Probability.avg (fun _ : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => Ψ (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y))) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            congr 1
            funext y
            rw [longCodePaperRealChainPoly_all_eq_endpoint (q := q) (R := R) γ d h x y]
    _ =
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => Ψ (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y)) := by
        simpa using avg_const
          (α := LongCodePoint q R)
          (c := Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => Ψ (longCodePaperRealChainEndpointPoly (q := q) (R := R) γ d h y)))

end

end
end UniqueGames
