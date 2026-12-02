import UniqueGames.InfluenceList.Replacement.Concavity
import UniqueGames.InfluenceList.Replacement.PairFinal

/-!
# One-coordinate replacement for a correlated pair from scalar analytic bounds

This file derives the one-dimensional hypotheses of
`Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment`
(the pure Taylor bounds in each coordinate and the strong-concavity bounds) from a uniform
third-derivative bound and strong concavity of the one-variable sections of `J`. The only
remaining pointwise hypothesis is the two-variable mixed second-difference estimate.
-/

namespace UniqueGames
section

noncomputable section

section
open Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
One-coordinate replacement for a correlated pair from scalar bounds: if the sections
`z ↦ J z y` and `z ↦ J x z` have third derivative bounded by `C₃` and are `c₀`-strongly concave
on intervals containing all coordinate moves, and the mixed second difference satisfies
`hmixedPoint`, then `E_P[J(x + A, y + B)] ≤ J(x, y) +
oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) · commonInfluenceError α β`. The
coefficients `Jx, Jy, Jxx, Jyy` of
`pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment` are taken to
be the partial derivatives `oneCoordJx J x y`, etc.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {lx rx ly ry Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooUniformThirdDerivBound (fun z : ℝ => J z y) C₃)
    (hJyTaylor : MooUniformThirdDerivBound (fun z : ℝ => J x z) C₃)
    (hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y))
    (hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z))
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPoint :
      ∀ xy : X × Y,
        mixedSecondDifference J x y (A xy.1) (B xy.2)
          ≤ Jxy * (A xy.1 * B xy.2) +
            C₃ * (|A xy.1| ^ (2 : ℕ) * |B xy.2| +
              |A xy.1| * |B xy.2| ^ (2 : ℕ))) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hC₃ : 0 ≤ C₃ := mooUniformThirdDerivBound_nonneg hJxTaylor
  have hdiffX :
      DifferentiableAt ℝ (fun z : ℝ => J z y) x :=
    (hJxTaylor.1.differentiable
      (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hdiffY :
      DifferentiableAt ℝ (fun z : ℝ => J x z) y :=
    (hJyTaylor.1.differentiable
      (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).differentiableAt
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := oneCoordJx J x y) (Jy := oneCoordJy J x y)
      (Jxx := oneCoordJxx J x y) (Jxy := Jxy)
      (Jyy := oneCoordJyy J x y) (JxyBound := JxyBound)
      (ρ := ρ) (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hC₃ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      (fun u =>
        firstCoordinatePureTaylorPointwise_le_of_thirdDerivBound
          (J := J) (x := x) (y := y) (a := A u) (M := C₃) hJxTaylor)
      (fun v =>
        secondCoordinatePureTaylorPointwise_le_of_thirdDerivBound
          (J := J) (x := x) (y := y) (b := B v) (M := C₃) hJyTaylor)
      (fun u =>
        firstCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (a := A u) (c := c₀)
          hstrongX hx_mem (hA_range u) hdiffX)
      (fun v =>
        secondCoordinateStrongConcavityPointwise_le
          (J := J) (x := x) (y := y) (b := B v) (c := c₀)
          hstrongY hy_mem (hB_range v) hdiffY)
      hmixedPoint

end

end

end
end UniqueGames
