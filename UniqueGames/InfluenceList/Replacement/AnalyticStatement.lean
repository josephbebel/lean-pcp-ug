import UniqueGames.InfluenceList.Replacement.MixedPartialBounds
import UniqueGames.InfluenceList.Replacement.SecondDerivativeConcavity

/-!
# One-coordinate replacement from analytic inputs

This file states the finite-pair one-coordinate replacement theorem with the analytic hypotheses
in their natural form: scalar Taylor bounds, Hessian upper bounds giving coordinatewise strong
concavity, and bounded mixed-partial data (`XMixedPartialControl`, `YMixedPartialControl`).
-/

namespace UniqueGames
section

noncomputable section

section
open Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
Finite-pair one-coordinate replacement, using `x`-first mixed partial control for the mixed
second difference.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorSecondDeriv_xMixedPartial_fourthMoment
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
    (hJxSec : ContDiff ℝ 2 (fun z : ℝ => J z y))
    (hJySec : ContDiff ℝ 2 (fun z : ℝ => J x z))
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : XMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJxSec hJxx_upper
  have hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJySec hJyy_upper
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_xMixedTaylor_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor hstrongX hstrongY hx_mem hy_mem hA_range hB_range
      (xMixedTaylorControl_of_partialControl J hmixedPartial)

/--
Symmetric finite-pair one-coordinate replacement, using `y`-first mixed partial control.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorSecondDeriv_yMixedPartial_fourthMoment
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
    (hJxSec : ContDiff ℝ 2 (fun z : ℝ => J z y))
    (hJySec : ContDiff ℝ 2 (fun z : ℝ => J x z))
    (hJxx_upper :
      ∀ z : ℝ, z ∈ Set.Icc lx rx →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c₀)
    (hJyy_upper :
      ∀ z : ℝ, z ∈ Set.Icc ly ry →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c₀)
    (hx_mem : x ∈ Set.Icc lx rx)
    (hy_mem : y ∈ Set.Icc ly ry)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc lx rx)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc ly ry)
    (hmixedPartial : YMixedPartialControl J x y Jxy C₃) :
    P.avg (fun xy : X × Y => J (x + A xy.1) (y + B xy.2))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hstrongX :
      StrongConcaveOn (Set.Icc lx rx) c₀ (fun z : ℝ => J z y) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJxSec hJxx_upper
  have hstrongY :
      StrongConcaveOn (Set.Icc ly ry) c₀ (fun z : ℝ => J x z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hJySec hJyy_upper
  exact
    P.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorStrongConcavity_yMixedTaylor_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (lx := lx) (rx := rx) (ly := ly) (ry := ry)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀ hJxyBound hρ
      hAmean hBmean hA2 hB2 hcov hJxy hJxy_le hmatrix hA4 hB4
      hJxTaylor hJyTaylor hstrongX hstrongY hx_mem hy_mem hA_range hB_range
      (yMixedTaylorControl_of_partialControl J hmixedPartial)

end

end

end
end UniqueGames
