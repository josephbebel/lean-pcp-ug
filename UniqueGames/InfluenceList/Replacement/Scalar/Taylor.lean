import UniqueGames.InfluenceList.Replacement.Taylor
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Scalar Taylor bounds for the one-coordinate replacement step

`UniqueGames.InfluenceList.Replacement.Taylor` proves the finite one-coordinate replacement
estimate from pointwise pure-coordinate Taylor bounds. This file derives those pointwise bounds
from the scalar Taylor remainder theorem for functions with uniformly bounded third derivative
(`MooUniformThirdDerivBound`), and restates the replacement estimate with that hypothesis.
-/

namespace UniqueGames
section

noncomputable section

/-- First derivative of `J` in the first coordinate at `(x,y)`. -/
def oneCoordJx (J : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun z => J z y) x

/-- First derivative of `J` in the second coordinate at `(x,y)`. -/
def oneCoordJy (J : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun z => J x z) y

/-- Second derivative of `J` in the first coordinate at `(x,y)`. -/
def oneCoordJxx (J : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z => J z y) x

/-- Second derivative of `J` in the second coordinate at `(x,y)`. -/
def oneCoordJyy (J : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z => J x z) y

/--
Second-order Taylor upper bound: if `|φ'''| ≤ M` everywhere, then
`φ (x + a) - φ x ≤ φ' x * a + (φ'' x / 2) * a² + M * |a|³`.
-/
theorem pureTaylorPointwise_le_of_thirdDerivBound
    {φ : ℝ → ℝ} {x a M : ℝ}
    (hφ : MooUniformThirdDerivBound φ M) :
    φ (x + a) - φ x
      ≤ deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ) +
        M * |a| ^ (3 : ℕ) := by
  let quad : ℝ :=
    φ x + deriv φ x * a + (iteratedDeriv 2 φ x / 2) * a ^ (2 : ℕ)
  have hremAbs :
      |φ (x + a) - quad| ≤ M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) := by
    simpa [quad] using
      (abs_sub_explicit_taylor_two_le_sixth
        (Ψ := φ) (x := x) (δ := a) (M := M) hφ)
  have hupper :
      φ (x + a) - quad ≤ M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ) :=
    (le_abs_self _).trans hremAbs
  have hM : 0 ≤ M := mooUniformThirdDerivBound_nonneg hφ
  have hcube : 0 ≤ |a| ^ (3 : ℕ) := by positivity
  have hrem_le :
      M * ((1 : ℝ) / 6) * |a| ^ (3 : ℕ)
        ≤ M * |a| ^ (3 : ℕ) := by
    nlinarith
  have hupper' : φ (x + a) - quad ≤ M * |a| ^ (3 : ℕ) :=
    hupper.trans hrem_le
  unfold quad at hupper'
  linarith

/-- The second-order Taylor upper bound for `J` in its first coordinate, with the derivatives
`oneCoordJx` and `oneCoordJxx`. -/
theorem firstCoordinatePureTaylorPointwise_le_of_thirdDerivBound
    (J : ℝ → ℝ → ℝ) (x y a M : ℝ)
    (hJ : MooUniformThirdDerivBound (fun z => J z y) M) :
    J (x + a) y - J x y
      ≤ oneCoordJx J x y * a + (1 / 2) * oneCoordJxx J x y * a ^ (2 : ℕ) +
        M * |a| ^ (3 : ℕ) := by
  have h :=
    pureTaylorPointwise_le_of_thirdDerivBound
      (φ := fun z => J z y) (x := x) (a := a) (M := M) hJ
  simp [oneCoordJx, oneCoordJxx, div_eq_mul_inv, mul_comm] at h ⊢
  exact h

/-- The second-order Taylor upper bound for `J` in its second coordinate, with the derivatives
`oneCoordJy` and `oneCoordJyy`. -/
theorem secondCoordinatePureTaylorPointwise_le_of_thirdDerivBound
    (J : ℝ → ℝ → ℝ) (x y b M : ℝ)
    (hJ : MooUniformThirdDerivBound (fun z => J x z) M) :
    J x (y + b) - J x y
      ≤ oneCoordJy J x y * b + (1 / 2) * oneCoordJyy J x y * b ^ (2 : ℕ) +
        M * |b| ^ (3 : ℕ) := by
  have h :=
    pureTaylorPointwise_le_of_thirdDerivBound
      (φ := fun z => J x z) (x := y) (a := b) (M := M) hJ
  simp [oneCoordJy, oneCoordJyy, div_eq_mul_inv, mul_comm, mul_left_comm] at h ⊢
  exact h

/--
One-coordinate replacement bound: under the mean-zero, covariance, fourth-moment and matrix
hypotheses, the average of `J (x + A ω) (y + B ω)` is at most `J x y` plus
`oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) * commonInfluenceError α β`. The
pure-coordinate Taylor bounds are derived here from the third-derivative bound `C₃`; the mixed
second-difference bound and the strong concavity bounds remain hypotheses.
-/
theorem oneCoordinateReplacement_le_of_absCov_scalarTaylorConcavity_fourthMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovAbs : |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ,
        oneCoordJxx J x y * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
          oneCoordJyy J x y * t ^ (2 : ℕ) ≤ 0)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ))
    (hJxTaylor : MooUniformThirdDerivBound (fun z => J z y) C₃)
    (hJyTaylor : MooUniformThirdDerivBound (fun z => J x z) C₃)
    (hpureConcaveA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ oneCoordJx J x y * A ω - (c₀ / 2) * A ω ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ oneCoordJy J x y * B ω - (c₀ / 2) * B ω ^ (2 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  exact
    oneCoordinateReplacement_le_of_absCov_pointwiseTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := oneCoordJx J x y) (Jy := oneCoordJy J x y)
      (Jxx := oneCoordJxx J x y) (Jxy := Jxy)
      (Jyy := oneCoordJyy J x y) (JxyBound := JxyBound)
      (ρ := ρ) (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀)
      hα hβ (mooUniformThirdDerivBound_nonneg hJxTaylor) hK
      hc₀ hJxyBound hρ hAmean hBmean hA2 hB2 hcov hcovAbs
      hJxy hJxy_le hmatrix hA4 hB4
      (fun ω =>
        firstCoordinatePureTaylorPointwise_le_of_thirdDerivBound
          (J := J) (x := x) (y := y) (a := A ω) (M := C₃) hJxTaylor)
      (fun ω =>
        secondCoordinatePureTaylorPointwise_le_of_thirdDerivBound
          (J := J) (x := x) (y := y) (b := B ω) (M := C₃) hJyTaylor)
      hpureConcaveA hpureConcaveB hmixedPoint

end

end
end UniqueGames
