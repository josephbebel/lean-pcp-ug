import UniqueGames.InfluenceList.Replacement.ValueAlgebra
import UniqueGames.InfluenceList.Replacement.Taylor
import UniqueGames.InfluenceList.Replacement.WeightedTaylor

/-!
# Weighted one-coordinate replacement theorem

This file combines the weighted Taylor estimates with the scalar replacement case split. The
result is the one-coordinate replacement lemma for a finite weighted joint law
(`FiniteProbabilityMass`), the correlated-coordinate setting of the Doob-martingale replacement
argument.
-/

namespace UniqueGames
section

noncomputable section

section
open Probability Probability.FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Weighted pure-coordinate Jensen step from a pointwise strong-concavity
quadratic upper bound.
-/
theorem _root_.Probability.FiniteProbabilityMass.pureCoordinateMovement_le_of_quadraticUpper
    (P : FiniteProbabilityMass Ω)
    (φ : ℝ → ℝ) (x : ℝ) (A : Ω → ℝ) {slope c α : ℝ}
    (hmean : P.avg A = 0)
    (hA2 : P.secondMoment A = α)
    (hpoint :
      ∀ ω : Ω, φ (x + A ω) - φ x ≤
        slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) :
    P.avg (fun ω : Ω => φ (x + A ω) - φ x) ≤ -(c / 2) * α := by
  have havgPoint :
      P.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤ P.avg (fun ω : Ω => slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) :=
    P.avg_le_of_pointwise hpoint
  have hright :
      P.avg (fun ω : Ω => slope * A ω - (c / 2) * A ω ^ (2 : ℕ))
        = slope * P.avg A - (c / 2) * P.secondMoment A := by
    unfold Probability.FiniteProbabilityMass.avg secondMoment
    calc
      (∑ ω : Ω, P.weight ω * (slope * A ω - (c / 2) * A ω ^ (2 : ℕ)))
          =
        ∑ ω : Ω,
          (slope * (P.weight ω * A ω) -
            (c / 2) * (P.weight ω * A ω ^ (2 : ℕ))) := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
      _ =
        slope * (∑ ω : Ω, P.weight ω * A ω) -
          (c / 2) * (∑ ω : Ω, P.weight ω * A ω ^ (2 : ℕ)) := by
            rw [Finset.sum_sub_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc
    P.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤ P.avg (fun ω : Ω =>
          slope * A ω - (c / 2) * A ω ^ (2 : ℕ)) := havgPoint
    _ = -(c / 2) * α := by
          rw [hright, hmean, hA2]
          ring

/--
Weighted Taylor bound for the separated-variance case in which the first coordinate carries the
strong-concavity loss.
-/
theorem _root_.Probability.FiniteProbabilityMass.leftSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy slopeA slopeB c₀ α β cov C₁ C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hmoment : P.mixedThirdMoment A B ≤ K * mixedMomentError α β)
    (hpureA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ slopeA * A ω - (c₀ / 2) * A ω ^ (2 : ℕ))
    (hpureB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y ≤ slopeB * B ω)
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
        (C₃ * K) * mixedMomentError α β := by
  have hpureA_avg :
      P.avg (fun ω : Ω => J (x + A ω) y - J x y)
        ≤ -(c₀ / 2) * α :=
    P.pureCoordinateMovement_le_of_quadraticUpper
      (φ := fun z => J z y) (x := x) (A := A)
      (slope := slopeA) (c := c₀) (α := α)
      hAmean hA2 hpureA
  have hpureB_quad :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ slopeB * B ω - (0 / 2 : ℝ) * B ω ^ (2 : ℕ) := by
    intro ω
    have := hpureB ω
    linarith
  have hpureB_avg :
      P.avg (fun ω : Ω => J x (y + B ω) - J x y) ≤ 0 := by
    have h :=
      P.pureCoordinateMovement_le_of_quadraticUpper
        (φ := fun z => J x z) (x := y) (A := B)
        (slope := slopeB) (c := 0) (α := β)
        hBmean hB2 hpureB_quad
    simp at h
    exact h
  have hmixed_avg :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B :=
    P.mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hrem :
      C₃ * P.mixedThirdMoment A B
        ≤ C₃ * (K * mixedMomentError α β) :=
    mul_le_mul_of_nonneg_left hmoment hC₃
  have hmixed_bound :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by
    calc
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
          ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B := hmixed_avg
      _ ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          C₃ * (K * mixedMomentError α β) := add_le_add hleading hrem
      _ = C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by ring
  rw [P.jointIncrementAverage_eq_pure_add_pure_add_mixed J x y A B]
  linarith

/--
Weighted Taylor bound for the separated-variance case in which the second coordinate carries the
strong-concavity loss.
-/
theorem _root_.Probability.FiniteProbabilityMass.rightSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy slopeA slopeB c₀ α β cov C₁ C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hmoment : P.mixedThirdMoment A B ≤ K * mixedMomentError α β)
    (hpureA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y ≤ slopeA * A ω)
    (hpureB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ slopeB * B ω - (c₀ / 2) * B ω ^ (2 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
        (C₃ * K) * mixedMomentError α β := by
  have hpureA_quad :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ slopeA * A ω - (0 / 2 : ℝ) * A ω ^ (2 : ℕ) := by
    intro ω
    have := hpureA ω
    linarith
  have hpureA_avg :
      P.avg (fun ω : Ω => J (x + A ω) y - J x y) ≤ 0 := by
    have h :=
      P.pureCoordinateMovement_le_of_quadraticUpper
        (φ := fun z => J z y) (x := x) (A := A)
        (slope := slopeA) (c := 0) (α := α)
        hAmean hA2 hpureA_quad
    simp at h
    exact h
  have hpureB_avg :
      P.avg (fun ω : Ω => J x (y + B ω) - J x y)
        ≤ -(c₀ / 2) * β :=
    P.pureCoordinateMovement_le_of_quadraticUpper
      (φ := fun z => J x z) (x := y) (A := B)
      (slope := slopeB) (c := c₀) (α := β)
      hBmean hB2 hpureB
  have hmixed_avg :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B :=
    P.mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hrem :
      C₃ * P.mixedThirdMoment A B
        ≤ C₃ * (K * mixedMomentError α β) :=
    mul_le_mul_of_nonneg_left hmoment hC₃
  have hmixed_bound :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by
    calc
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
          ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B := hmixed_avg
      _ ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          C₃ * (K * mixedMomentError α β) := add_le_add hleading hrem
      _ = C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by ring
  rw [P.jointIncrementAverage_eq_pure_add_pure_add_mixed J x y A B]
  linarith

/--
Weighted one-coordinate replacement theorem from pointwise Taylor and
coordinatewise strong-concavity inputs.
-/
theorem _root_.Probability.FiniteProbabilityMass.oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy ρ α β cov C₃ K c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovMax : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.fourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.fourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hpureTaylorA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω + (1 / 2) * Jxx * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ))
    (hpureTaylorB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω + (1 / 2) * Jyy * B ω ^ (2 : ℕ) +
            C₃ * |B ω| ^ (3 : ℕ))
    (hpureConcaveA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω - (c₀ / 2) * A ω ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω - (c₀ / 2) * B ω ^ (2 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        max (6 * (C₃ * K))
          (max (2 * (C₃ * K)) (2 * (L + 1) * (C₃ * K))) *
          commonInfluenceError α β := by
  have hC : 0 ≤ C₃ * K := mul_nonneg hC₃ hK
  have hA4sqrt :
      Real.sqrt (P.fourthAbsMoment A) ≤ K * α :=
    P.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq A hα hK hA4
  have hB4sqrt :
      Real.sqrt (P.fourthAbsMoment B) ≤ K * β :=
    P.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq B hβ hK hB4
  have hmixedMoment :
      P.mixedThirdMoment A B ≤ K * mixedMomentError α β :=
    P.mixedThirdMoment_le_of_sqrtFourthMomentBounds
      A B hA2 hB2 hA4sqrt hB4sqrt
  have hcomparable :
      P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          (C₃ * K) * comparableVarianceRemainder α β :=
    P.averagedComparableTaylorBound_of_pointwiseTaylor_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
      (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K)
      hC₃ hK hAmean hBmean hA2 hB2 hα hβ hcov hA4 hB4
      hpureTaylorA hpureTaylorB hmixedPoint
  have hpureB_linear :
      ∀ ω : Ω, J x (y + B ω) - J x y ≤ Jy * B ω := by
    intro ω
    have hsq : 0 ≤ (c₀ / 2) * B ω ^ (2 : ℕ) := by
      exact mul_nonneg (by positivity) (sq_nonneg _)
    have := hpureConcaveB ω
    linarith
  have hleft :
      P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β :=
    P.leftSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (slopeA := Jx) (slopeB := Jy) (c₀ := c₀)
      (α := α) (β := β) (cov := cov) (C₁ := C₁) (C₃ := C₃) (K := K)
      hC₃ hAmean hBmean hA2 hB2 hcov hleading
      hmixedMoment hpureConcaveA hpureB_linear hmixedPoint
  have hpureA_linear :
      ∀ ω : Ω, J (x + A ω) y - J x y ≤ Jx * A ω := by
    intro ω
    have hsq : 0 ≤ (c₀ / 2) * A ω ^ (2 : ℕ) := by
      exact mul_nonneg (by positivity) (sq_nonneg _)
    have := hpureConcaveA ω
    linarith
  have hright :
      P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β :=
    P.rightSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (slopeA := Jx) (slopeB := Jy) (c₀ := c₀)
      (α := α) (β := β) (cov := cov) (C₁ := C₁) (C₃ := C₃) (K := K)
      hC₃ hAmean hBmean hA2 hB2 hcov hleading
      hmixedMoment hpureA_linear hpureConcaveB hmixedPoint
  exact oneCoordinateReplacementValue_le_of_taylorAlternatives
    (E := P.avg (fun ω : Ω => J (x + A ω) (y + B ω)))
    (base := J x y) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
    (ρ := ρ) (α := α) (β := β) (cov := cov)
    (Csep := C₃ * K) (Ccomp := C₃ * K)
    (c₀ := c₀) (C₁ := C₁) (L := L)
    hα hβ hC hC hc₀ hC₁ hL hL_absorb hL_sep
    hJxy hcovMax hmatrix hleft hright hcomparable

/-- Weighted one-coordinate replacement theorem with the separated-case scale fixed to
`separatedComparisonScale c₀ C₁`. -/
theorem _root_.Probability.FiniteProbabilityMass.oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment_concreteConstant
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy ρ α β cov C₃ K c₀ C₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovMax : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.fourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.fourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hpureTaylorA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω + (1 / 2) * Jxx * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ))
    (hpureTaylorB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω + (1 / 2) * Jyy * B ω ^ (2 : ℕ) +
            C₃ * |B ω| ^ (3 : ℕ))
    (hpureConcaveA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω - (c₀ / 2) * A ω ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω - (c₀ / 2) * B ω ^ (2 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + oneCoordinateReplacementConstant C₃ K c₀ C₁ *
          commonInfluenceError α β := by
  have hscale := separatedComparisonScale_conditions hc₀ hC₁
  have h :=
    P.oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
      (ρ := ρ) (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀) (C₁ := C₁)
      (L := separatedComparisonScale c₀ C₁)
      hα hβ hC₃ hK hc₀ hC₁
      (separatedComparisonScale_nonneg c₀ C₁)
      hscale.1 hscale.2 hAmean hBmean hA2 hB2 hcov
      hcovMax hleading hJxy hmatrix hA4 hB4
      hpureTaylorA hpureTaylorB hpureConcaveA hpureConcaveB hmixedPoint
  simpa [oneCoordinateReplacementConstant] using h

/--
Weighted one-coordinate replacement theorem with maximal-correlation covariance control
(`|cov| ≤ ρ sqrt α sqrt β` and `0 ≤ Jxy ≤ JxyBound`).
-/
theorem _root_.Probability.FiniteProbabilityMass.oneCoordinateReplacement_le_of_absCov_pointwiseTaylorConcavity_fourthMoment
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hJxyBound : 0 < JxyBound) (hρ : 0 < ρ)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovAbs : |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : P.fourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.fourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hpureTaylorA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω + (1 / 2) * Jxx * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ))
    (hpureTaylorB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω + (1 / 2) * Jyy * B ω ^ (2 : ℕ) +
            C₃ * |B ω| ^ (3 : ℕ))
    (hpureConcaveA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω - (c₀ / 2) * A ω ^ (2 : ℕ))
    (hpureConcaveB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω - (c₀ / 2) * B ω ^ (2 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hcovs :=
    covariance_and_leading_bounds_of_absCov
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov)
      (le_of_lt hρ) hJxy hJxy_le hcovAbs
  exact
    P.oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment_concreteConstant
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
      (ρ := ρ) (α := α) (β := β) (cov := cov)
      (C₃ := C₃) (K := K) (c₀ := c₀) (C₁ := JxyBound * ρ)
      hα hβ hC₃ hK hc₀ (mul_pos hJxyBound hρ)
      hAmean hBmean hA2 hB2 hcov hcovs.1 hcovs.2 hJxy hmatrix
      hA4 hB4 hpureTaylorA hpureTaylorB hpureConcaveA hpureConcaveB
      hmixedPoint

end

end

end
end UniqueGames
