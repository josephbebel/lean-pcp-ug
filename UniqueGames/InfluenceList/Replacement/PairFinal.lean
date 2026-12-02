import UniqueGames.InfluenceList.Replacement.WeightedFinal

/-!
# One-coordinate replacement for a correlated pair

This file states the weighted one-coordinate replacement theorem for a correlated coordinate
pair: the joint law `P` is on `X × Y`, the perturbation `A` depends on the first coordinate and
`B` on the second, and the covariance bound `|E[AB]| ≤ ρ √α √β` is derived from the hypothesis
that `P` has maximal correlation at most `ρ`.
-/

namespace UniqueGames
section

noncomputable section

section
open Probability Probability.FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
One-coordinate replacement for a finite correlated pair: under the pointwise pure Taylor,
strong-concavity and mixed second-difference bounds for `J`, mean-zero `A`, `B` with second
moments `α`, `β`, fourth moments at most `(Kα)²`, `(Kβ)²`, the matrix inequality `hmatrix`, and
maximal correlation of `P` at most `ρ`,
`E_P[J(x + A, y + B)] ≤ J(x, y) +
oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) · commonInfluenceError α β`.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_pointwiseTaylorConcavity_fourthMoment
    (P : FiniteProbabilityMass (X × Y))
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {Jx Jy Jxx Jxy Jyy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : P.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.leftAvg A = 0)
    (hBmean : P.rightAvg B = 0)
    (hA2 : P.leftSecondMoment A = α)
    (hB2 : P.rightSecondMoment B = β)
    (hcov : P.pairProductAvg A B = cov)
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hpureTaylorA :
      ∀ u : X,
        J (x + A u) y - J x y
          ≤ Jx * A u + (1 / 2) * Jxx * A u ^ (2 : ℕ) +
            C₃ * |A u| ^ (3 : ℕ))
    (hpureTaylorB :
      ∀ v : Y,
        J x (y + B v) - J x y
          ≤ Jy * B v + (1 / 2) * Jyy * B v ^ (2 : ℕ) +
            C₃ * |B v| ^ (3 : ℕ))
    (hpureConcaveA :
      ∀ u : X,
        J (x + A u) y - J x y
          ≤ Jx * A u - (c₀ / 2) * A u ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ v : Y,
        J x (y + B v) - J x y
          ≤ Jy * B v - (c₀ / 2) * B v ^ (2 : ℕ))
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
  have hcovAbs :
      |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β) := by
    have h := hmax A B hAmean hBmean
    have hA2' :
        P.secondMoment (fun xy : X × Y => A xy.1) = α := by
      simpa [leftSecondMoment] using hA2
    have hB2' :
        P.secondMoment (fun xy : X × Y => B xy.2) = β := by
      simpa [rightSecondMoment] using hB2
    rw [hcov] at h
    simpa [leftSecondMoment, rightSecondMoment, hA2', hB2'] using h
  exact
    P.oneCoordinateReplacement_le_of_absCov_pointwiseTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y)
      (A := fun xy : X × Y => A xy.1)
      (B := fun xy : X × Y => B xy.2)
      (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
      (JxyBound := JxyBound) (ρ := ρ) (α := α) (β := β)
      (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hα hβ hC₃ hK hc₀ hJxyBound hρ
      (by simpa [leftAvg] using hAmean)
      (by simpa [rightAvg] using hBmean)
      (by simpa [leftSecondMoment] using hA2)
      (by simpa [rightSecondMoment] using hB2)
      (by simpa [pairProductAvg] using hcov)
      hcovAbs hJxy hJxy_le hmatrix
      (by simpa [leftFourthAbsMoment] using hA4)
      (by simpa [rightFourthAbsMoment] using hB4)
      (fun xy => hpureTaylorA xy.1)
      (fun xy => hpureTaylorB xy.2)
      (fun xy => hpureConcaveA xy.1)
      (fun xy => hpureConcaveB xy.2)
      hmixedPoint

end

end

end
end UniqueGames
