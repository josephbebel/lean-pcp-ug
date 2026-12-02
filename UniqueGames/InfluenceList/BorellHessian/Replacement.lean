import UniqueGames.InfluenceList.BorellHessian.HessianContinuity
import UniqueGames.InfluenceList.Replacement.AnalyticStatement

/-!
# One-coordinate replacement for regularized Borell

This file instantiates the abstract finite one-coordinate replacement theorem with the analytic
facts proved for the regularized Borell function `J_{ρ,δ}` (`borellJRegularized`):

* nonnegative mixed derivative,
* the Borell Hessian matrix inequality,
* a global coordinatewise strong-concavity constant on `[0,1]^2`.

The remaining hypotheses are the local estimates: third-derivative bounds, mixed-partial
control, a maximal-correlation bound, and moment bounds for the finite coordinate pair.
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

section
open Probability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
Regularized Borell one-coordinate replacement using `x`-first mixed-partial
control.  The strict coordinatewise concavity constant is produced by compactness
of the regularized square.
-/
theorem _root_.Probability.FiniteProbabilityMass.exists_pairOneCoordinateReplacement_le_of_regularizedBorell_xMixedPartial_fourthMoment
    (mass : FiniteProbabilityMass (X × Y))
    (x y ρ δ : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {JxyBound α β cov C₃ K : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hmax : mass.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = α)
    (hB2 : mass.rightSecondMoment B = β)
    (hcov : mass.pairProductAvg A B = cov)
    (hJxyBound : 0 < JxyBound)
    (hJxy_le : borellJRegularizedMixedXY ρ δ x y ≤ JxyBound)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) C₃)
    (hJyTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      XMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      mass.avg (fun xy : X × Y =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
            commonInfluenceError α β := by
  rcases exists_borellJRegularized_globalStrongConcavityConstant
    hρ_abs hρ_pos hδ_pos hδ_lt with
    ⟨c₀, hc₀_pos, hJxx_upper, hJyy_upper⟩
  refine ⟨c₀, hc₀_pos, ?_⟩
  exact
    mass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorSecondDeriv_xMixedPartial_fourthMoment
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x) (y := y) (A := A) (B := B)
      (lx := 0) (rx := 1) (ly := 0) (ry := 1)
      (Jxy := borellJRegularizedMixedXY ρ δ x y)
      (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀_pos hJxyBound hρ_pos
      hAmean hBmean hA2 hB2 hcov
      (borellJRegularizedMixedXY_nonneg hρ_abs)
      hJxy_le
      (borellJRegularized_hessian_quadratic_nonpos
        hρ_abs (le_of_lt hρ_pos) hδ_pos hδ_lt
        ⟨hx_mem.1, hx_mem.2⟩ ⟨hy_mem.1, hy_mem.2⟩)
      hA4 hB4
      hJxTaylor hJyTaylor
      (hJxTaylor.1.of_le (by norm_num))
      (hJyTaylor.1.of_le (by norm_num))
      (fun z hz => by
        simpa [oneCoordJxx] using hJxx_upper z y hz hy_mem)
      (fun z hz => by
        simpa [oneCoordJyy] using hJyy_upper x z hx_mem hz)
      hx_mem hy_mem hA_range hB_range hmixedPartial

/--
Regularized Borell one-coordinate replacement using `y`-first mixed-partial
control.  This is the symmetric form of the preceding theorem.
-/
theorem _root_.Probability.FiniteProbabilityMass.exists_pairOneCoordinateReplacement_le_of_regularizedBorell_yMixedPartial_fourthMoment
    (mass : FiniteProbabilityMass (X × Y))
    (x y ρ δ : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {JxyBound α β cov C₃ K : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hmax : mass.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = α)
    (hB2 : mass.rightSecondMoment B = β)
    (hcov : mass.pairProductAvg A B = cov)
    (hJxyBound : 0 < JxyBound)
    (hJxy_le : borellJRegularizedMixedXY ρ δ x y ≤ JxyBound)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) C₃)
    (hJyTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      YMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      mass.avg (fun xy : X × Y =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
            commonInfluenceError α β := by
  rcases exists_borellJRegularized_globalStrongConcavityConstant
    hρ_abs hρ_pos hδ_pos hδ_lt with
    ⟨c₀, hc₀_pos, hJxx_upper, hJyy_upper⟩
  refine ⟨c₀, hc₀_pos, ?_⟩
  exact
    mass.pairOneCoordinateReplacement_le_of_maxCorr_scalarTaylorSecondDeriv_yMixedPartial_fourthMoment
      (J := fun u v : ℝ => borellJRegularized ρ δ u v)
      (x := x) (y := y) (A := A) (B := B)
      (lx := 0) (rx := 1) (ly := 0) (ry := 1)
      (Jxy := borellJRegularizedMixedXY ρ δ x y)
      (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K) (c₀ := c₀)
      hmax hα hβ hK hc₀_pos hJxyBound hρ_pos
      hAmean hBmean hA2 hB2 hcov
      (borellJRegularizedMixedXY_nonneg hρ_abs)
      hJxy_le
      (borellJRegularized_hessian_quadratic_nonpos
        hρ_abs (le_of_lt hρ_pos) hδ_pos hδ_lt
        ⟨hx_mem.1, hx_mem.2⟩ ⟨hy_mem.1, hy_mem.2⟩)
      hA4 hB4
      hJxTaylor hJyTaylor
      (hJxTaylor.1.of_le (by norm_num))
      (hJyTaylor.1.of_le (by norm_num))
      (fun z hz => by
        simpa [oneCoordJxx] using hJxx_upper z y hz hy_mem)
      (fun z hz => by
        simpa [oneCoordJyy] using hJyy_upper x z hx_mem hz)
      hx_mem hy_mem hA_range hB_range hmixedPartial

/--
Regularized Borell one-coordinate replacement with `x`-first mixed-partial
control, also producing the mixed-derivative bound constant from compactness.
-/
theorem _root_.Probability.FiniteProbabilityMass.exists_constants_pairOneCoordinateReplacement_le_of_regularizedBorell_xMixedPartial_fourthMoment
    (mass : FiniteProbabilityMass (X × Y))
    (x y ρ δ : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {α β cov C₃ K : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hmax : mass.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = α)
    (hB2 : mass.rightSecondMoment B = β)
    (hcov : mass.pairProductAvg A B = cov)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) C₃)
    (hJyTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      XMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ Cxy : ℝ, 0 < c₀ ∧ 0 < Cxy ∧
      mass.avg (fun xy : X × Y =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ K c₀ (Cxy * ρ) *
            commonInfluenceError α β := by
  rcases exists_borellJRegularizedMixedXY_upperBound
    (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cxy, hCxy_pos, hCxy_bound⟩
  rcases mass.exists_pairOneCoordinateReplacement_le_of_regularizedBorell_xMixedPartial_fourthMoment
    (x := x) (y := y) (ρ := ρ) (δ := δ) (A := A) (B := B)
    (JxyBound := Cxy) (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K)
    hρ_abs hρ_pos hδ_pos hδ_lt hmax hα hβ hK
    hAmean hBmean hA2 hB2 hcov
    hCxy_pos (hCxy_bound x y hx_mem hy_mem)
    hA4 hB4 hJxTaylor hJyTaylor
    hx_mem hy_mem hA_range hB_range hmixedPartial with
    ⟨c₀, hc₀_pos, hreplacement⟩
  exact ⟨c₀, Cxy, hc₀_pos, hCxy_pos, hreplacement⟩

/--
Regularized Borell one-coordinate replacement with `y`-first mixed-partial
control, also producing the mixed-derivative bound constant from compactness.
-/
theorem _root_.Probability.FiniteProbabilityMass.exists_constants_pairOneCoordinateReplacement_le_of_regularizedBorell_yMixedPartial_fourthMoment
    (mass : FiniteProbabilityMass (X × Y))
    (x y ρ δ : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {α β cov C₃ K : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hmax : mass.PairMaximalCorrelationAtMost ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = α)
    (hB2 : mass.rightSecondMoment B = β)
    (hcov : mass.pairProductAvg A B = cov)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) C₃)
    (hJyTaylor :
      MooUniformThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : X, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : Y, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      YMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ Cxy : ℝ, 0 < c₀ ∧ 0 < Cxy ∧
      mass.avg (fun xy : X × Y =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ K c₀ (Cxy * ρ) *
            commonInfluenceError α β := by
  rcases exists_borellJRegularizedMixedXY_upperBound
    (ρ := ρ) (δ := δ) hδ_pos hδ_lt with
    ⟨Cxy, hCxy_pos, hCxy_bound⟩
  rcases mass.exists_pairOneCoordinateReplacement_le_of_regularizedBorell_yMixedPartial_fourthMoment
    (x := x) (y := y) (ρ := ρ) (δ := δ) (A := A) (B := B)
    (JxyBound := Cxy) (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K)
    hρ_abs hρ_pos hδ_pos hδ_lt hmax hα hβ hK
    hAmean hBmean hA2 hB2 hcov
    hCxy_pos (hCxy_bound x y hx_mem hy_mem)
    hA4 hB4 hJxTaylor hJyTaylor
    hx_mem hy_mem hA_range hB_range hmixedPartial with
    ⟨c₀, hc₀_pos, hreplacement⟩
  exact ⟨c₀, Cxy, hc₀_pos, hCxy_pos, hreplacement⟩

end

end

end
end UniqueGames
