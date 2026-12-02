import UniqueGames.InfluenceList.Replacement.Scalar.Taylor

/-!
# Maximal-correlation input for one-coordinate replacement

The covariance estimate in the one-coordinate `J`-replacement theorem is not assumed directly: it
follows from the one-coordinate pair having maximal correlation at most `ρ`.  This file states
that finite hypothesis in the `Probability.avg` model used by the replacement proof, proves the
universal Cauchy–Schwarz bound with `ρ = 1`, and gives the replacement theorem with maximal
correlation as its hypothesis.
-/

namespace UniqueGames
section

noncomputable section

/--
Finite maximal-correlation bound for the one-coordinate joint sample space: every pair of
centered functions `A, B` on `Ω` has covariance at most `ρ` times the product of their standard
deviations.

In the replacement step, `A` and `B` are endpoint perturbations on the same finite joint
coordinate sample.
-/
def FiniteMaximalCorrelationAtMost
    (Ω : Type*) [Fintype Ω] (ρ : ℝ) : Prop :=
  ∀ A B : Ω → ℝ,
    Probability.avg A = 0 →
    Probability.avg B = 0 →
      |Probability.avg (fun ω : Ω => A ω * B ω)|
        ≤ ρ * (Real.sqrt (secondMomentAverage A) *
          Real.sqrt (secondMomentAverage B))

/--
Finite Cauchy-Schwarz covariance bound in the normalization used by the
one-coordinate replacement theorem.
-/
theorem abs_avg_mul_le_sqrt_secondMomentAverage_mul_sqrt
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A B : Ω → ℝ) :
    |Probability.avg (fun ω : Ω => A ω * B ω)|
      ≤ Real.sqrt (secondMomentAverage A) *
        Real.sqrt (secondMomentAverage B) := by
  have hupper :
      Probability.avg (fun ω : Ω => A ω * B ω)
        ≤ Real.sqrt (secondMomentAverage A) *
          Real.sqrt (secondMomentAverage B) := by
    simpa [secondMomentAverage] using
      (avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := Ω) A B)
  have hnegUpper :
      -Probability.avg (fun ω : Ω => A ω * B ω)
        ≤ Real.sqrt (secondMomentAverage A) *
          Real.sqrt (secondMomentAverage B) := by
    have hcs :=
      avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
        (Ω := Ω) (fun ω : Ω => -A ω) B
    have hleft :
        Probability.avg (fun ω : Ω => (-A ω) * B ω)
          = -Probability.avg (fun ω : Ω => A ω * B ω) := by
      unfold Probability.avg
      have hsum :
          (∑ ω : Ω, (-A ω) * B ω)
            = -∑ ω : Ω, A ω * B ω := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        ring
      rw [hsum]
      ring
    have hsq :
        Probability.avg (fun ω : Ω => (-A ω) ^ (2 : ℕ))
          = secondMomentAverage A := by
      rw [← (show Probability.avg (fun ω : Ω => A ω ^ (2 : ℕ)) =
          secondMomentAverage A by rfl)]
      exact Probability.avg_eq_of_const fun ω => by ring
    rw [← hleft]
    calc
      Probability.avg (fun ω : Ω => (-A ω) * B ω)
          ≤ Real.sqrt (Probability.avg (fun ω : Ω => (-A ω) ^ (2 : ℕ))) *
            Real.sqrt (Probability.avg (fun ω : Ω => B ω ^ (2 : ℕ))) := hcs
      _ = Real.sqrt (secondMomentAverage A) *
            Real.sqrt (secondMomentAverage B) := by
          rw [hsq]
          rfl
  rw [abs_le]
  constructor
  · linarith
  · exact hupper

/-- Every finite joint sample has maximal correlation at most `1`. -/
theorem finiteMaximalCorrelationAtMost_one
    (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    FiniteMaximalCorrelationAtMost Ω 1 := by
  intro A B _hAmean _hBmean
  simpa using abs_avg_mul_le_sqrt_secondMomentAverage_mul_sqrt (A := A) (B := B)

/--
Apply the finite maximal-correlation hypothesis to the named covariance
variable used in the replacement theorem.
-/
theorem covariance_abs_bound_of_finiteMaximalCorrelationAtMost
    {Ω : Type*} [Fintype Ω]
    {ρ α β cov : ℝ} {A B : Ω → ℝ}
    (hmax : FiniteMaximalCorrelationAtMost Ω ρ)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov) :
    |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β) := by
  have h := hmax A B hAmean hBmean
  rw [hcov] at h
  simpa [hA2, hB2] using h

/--
One-coordinate replacement theorem with the covariance control derived from the
maximal-correlation hypothesis rather than supplied directly.
-/
theorem oneCoordinateReplacement_le_of_maxCorr_scalarTaylorConcavity_fourthMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hmax : FiniteMaximalCorrelationAtMost Ω ρ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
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
  have hcovAbs :
      |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β) :=
    covariance_abs_bound_of_finiteMaximalCorrelationAtMost
      (hmax := hmax) hAmean hBmean hA2 hB2 hcov
  exact
    oneCoordinateReplacement_le_of_absCov_scalarTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀)
      hα hβ hK hc₀ hJxyBound hρ hAmean hBmean hA2 hB2 hcov
      hcovAbs hJxy hJxy_le hmatrix hA4 hB4 hJxTaylor hJyTaylor
      hpureConcaveA hpureConcaveB hmixedPoint

end

end
end UniqueGames
