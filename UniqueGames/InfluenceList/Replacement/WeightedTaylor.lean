import UniqueGames.InfluenceList.Replacement.Algebra
import Probability.FiniteMass.Basic

/-!
# Weighted one-coordinate Taylor estimates

In the one-coordinate replacement argument for a correlated coordinate pair, the two increments
`A`, `B` are sampled from a finite joint distribution rather than uniformly. This file proves the
Taylor part of the argument for a weighted finite distribution (`FiniteProbabilityMass.avg`)
instead of the uniform average `Probability.avg`: the decomposition of the joint increment into
two pure increments and the mixed second difference, the averaged pure and mixed Taylor bounds,
and their combination into the comparable-variance bound.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

section
open Probability Probability.FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Under a weighted finite distribution, `E[J(x + A, y + B)] - J(x, y)` equals the sum of the two
averaged pure increments and the averaged mixed second difference.
-/
theorem _root_.Probability.FiniteProbabilityMass.jointIncrementAverage_eq_pure_add_pure_add_mixed
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      =
    P.avg (fun ω : Ω => J (x + A ω) y - J x y) +
      P.avg (fun ω : Ω => J x (y + B ω) - J x y) +
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω)) := by
  rw [← P.avg_sub_const (fun ω : Ω => J (x + A ω) (y + B ω)) (J x y)]
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (J (x + A ω) (y + B ω) - J x y))
        =
      ∑ ω : Ω,
        (P.weight ω * (J (x + A ω) y - J x y) +
          P.weight ω * (J x (y + B ω) - J x y) +
          P.weight ω * mixedSecondDifference J x y (A ω) (B ω)) := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          rw [jointIncrement_eq_pure_add_pure_add_mixedSecondDifference
            J x y (A ω) (B ω)]
          ring
    _ =
      (∑ ω : Ω, P.weight ω * (J (x + A ω) y - J x y)) +
        (∑ ω : Ω, P.weight ω * (J x (y + B ω) - J x y)) +
        ∑ ω : Ω, P.weight ω * mixedSecondDifference J x y (A ω) (B ω) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/--
Weighted pure-coordinate Taylor estimate: if `A` has mean zero and second moment `α` and the
pointwise bound `φ (x + A) - φ x ≤ slope · A + (1/2) second · A² + C₃ |A|³` holds, then
`E[φ (x + A) - φ x] ≤ (1/2) second · α + C₃ E|A|³`.
-/
theorem _root_.Probability.FiniteProbabilityMass.pureTaylorAverage_le
    (P : FiniteProbabilityMass Ω)
    (φ : ℝ → ℝ) (x : ℝ) (A : Ω → ℝ)
    {slope second α C₃ : ℝ}
    (hmean : P.avg A = 0)
    (hA2 : P.secondMoment A = α)
    (hpoint :
      ∀ ω : Ω,
        φ (x + A ω) - φ x
          ≤ slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ)) :
    P.avg (fun ω : Ω => φ (x + A ω) - φ x)
      ≤ (1 / 2) * second * α + C₃ * P.thirdAbsMoment A := by
  have havg_le :
      P.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤
      P.avg (fun ω : Ω =>
        slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
          C₃ * |A ω| ^ (3 : ℕ)) :=
    P.avg_le_of_pointwise hpoint
  have hright :
      P.avg (fun ω : Ω =>
        slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
          C₃ * |A ω| ^ (3 : ℕ))
        =
      slope * P.avg A + (1 / 2) * second * P.secondMoment A +
        C₃ * P.thirdAbsMoment A := by
    unfold Probability.FiniteProbabilityMass.avg secondMoment thirdAbsMoment
    calc
      (∑ ω : Ω, P.weight ω *
          (slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ)))
          =
        ∑ ω : Ω,
          (slope * (P.weight ω * A ω) +
            ((1 / 2) * second) * (P.weight ω * A ω ^ (2 : ℕ)) +
            C₃ * (P.weight ω * |A ω| ^ (3 : ℕ))) := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
      _ =
        slope * (∑ ω : Ω, P.weight ω * A ω) +
          (1 / 2) * second * (∑ ω : Ω, P.weight ω * A ω ^ (2 : ℕ)) +
          C₃ * (∑ ω : Ω, P.weight ω * |A ω| ^ (3 : ℕ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    P.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤ P.avg (fun ω : Ω =>
          slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ)) := havg_le
    _ = (1 / 2) * second * α + C₃ * P.thirdAbsMoment A := by
          rw [hright, hmean, hA2]
          ring

/--
Weighted mixed second-difference estimate: if `E[AB] = cov` and the pointwise mixed bound holds,
then the averaged mixed second difference is at most `Jxy cov + C₃ · mixedThirdMoment A B`.
-/
theorem _root_.Probability.FiniteProbabilityMass.mixedSecondDifferenceAverage_le
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy cov C₃ : ℝ}
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hpoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
      ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B := by
  have havg_le :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤
      P.avg (fun ω : Ω =>
        Jxy * (A ω * B ω) +
          C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
            |A ω| * |B ω| ^ (2 : ℕ))) :=
    P.avg_le_of_pointwise hpoint
  have hright :
      P.avg (fun ω : Ω =>
        Jxy * (A ω * B ω) +
          C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
            |A ω| * |B ω| ^ (2 : ℕ)))
        =
      Jxy * P.avg (fun ω : Ω => A ω * B ω) +
        C₃ * P.mixedThirdMoment A B := by
    unfold Probability.FiniteProbabilityMass.avg mixedThirdMoment
    calc
      (∑ ω : Ω, P.weight ω *
          (Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))))
          =
        ∑ ω : Ω,
          (Jxy * (P.weight ω * (A ω * B ω)) +
            C₃ * (P.weight ω *
              (|A ω| ^ (2 : ℕ) * |B ω| +
                |A ω| * |B ω| ^ (2 : ℕ)))) := by
            refine Finset.sum_congr rfl ?_
            intro ω _hω
            ring
      _ =
        Jxy * (∑ ω : Ω, P.weight ω * (A ω * B ω)) +
          C₃ * (∑ ω : Ω, P.weight ω *
            (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) := by
            rw [Finset.sum_add_distrib]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc
    P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ P.avg (fun ω : Ω =>
          Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) := havg_le
    _ = Jxy * cov + C₃ * P.mixedThirdMoment A B := by
          rw [hright, hcov]

/--
Weighted comparable-variance Taylor bound: under the pointwise pure and mixed Taylor bounds, mean
zero, second moments `α`, `β`, and third-moment bounds with constant `K`,
`E[J(x + A, y + B)] - J(x, y) ≤ (1/2) Jxx α + Jxy cov + (1/2) Jyy β +
C₃ K · comparableVarianceRemainder α β`.
-/
theorem _root_.Probability.FiniteProbabilityMass.averagedComparableTaylorBound_of_pointwiseTaylor
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy α β cov C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hA3 : P.thirdAbsMoment A ≤ K * α * Real.sqrt α)
    (hB3 : P.thirdAbsMoment B ≤ K * β * Real.sqrt β)
    (hmixed : P.mixedThirdMoment A B ≤ K * mixedMomentError α β)
    (hpureA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω + (1 / 2) * Jxx * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ))
    (hpureB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω + (1 / 2) * Jyy * B ω ^ (2 : ℕ) +
            C₃ * |B ω| ^ (3 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by
  have hpureA_avg :
      P.avg (fun ω : Ω => J (x + A ω) y - J x y)
        ≤ (1 / 2) * Jxx * α + C₃ * P.thirdAbsMoment A :=
    P.pureTaylorAverage_le
      (φ := fun z => J z y) (x := x) (A := A)
      (slope := Jx) (second := Jxx) (α := α) (C₃ := C₃)
      hAmean hA2 hpureA
  have hpureB_avg :
      P.avg (fun ω : Ω => J x (y + B ω) - J x y)
        ≤ (1 / 2) * Jyy * β + C₃ * P.thirdAbsMoment B :=
    P.pureTaylorAverage_le
      (φ := fun z => J x z) (x := y) (A := B)
      (slope := Jy) (second := Jyy) (α := β) (C₃ := C₃)
      hBmean hB2 hpureB
  have hmixed_avg :
      P.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * P.mixedThirdMoment A B :=
    P.mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hdecomp :=
    P.jointIncrementAverage_eq_pure_add_pure_add_mixed J x y A B
  have hraw :
      P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (P.thirdAbsMoment A + P.thirdAbsMoment B +
          P.mixedThirdMoment A B) := by
    rw [hdecomp]
    linarith
  have hmoments :
      P.thirdAbsMoment A + P.thirdAbsMoment B + P.mixedThirdMoment A B
        ≤ K * comparableVarianceRemainder α β := by
    unfold comparableVarianceRemainder
    nlinarith
  have hrem :
      C₃ * (P.thirdAbsMoment A + P.thirdAbsMoment B +
          P.mixedThirdMoment A B)
        ≤ C₃ * (K * comparableVarianceRemainder α β) :=
    mul_le_mul_of_nonneg_left hmoments hC₃
  calc
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (P.thirdAbsMoment A + P.thirdAbsMoment B +
          P.mixedThirdMoment A B) := hraw
    _ ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (K * comparableVarianceRemainder α β) := by
          linarith
    _ = (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by ring

/--
The weighted comparable-variance Taylor bound of
`averagedComparableTaylorBound_of_pointwiseTaylor`, with the third-moment hypotheses replaced by
the fourth-moment bounds `E|A|⁴ ≤ (Kα)²` and `E|B|⁴ ≤ (Kβ)²`.
-/
theorem _root_.Probability.FiniteProbabilityMass.averagedComparableTaylorBound_of_pointwiseTaylor_fourthMoment
    (P : FiniteProbabilityMass Ω)
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy α β cov C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hAmean : P.avg A = 0)
    (hBmean : P.avg B = 0)
    (hA2 : P.secondMoment A = α)
    (hB2 : P.secondMoment B = β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcov : P.avg (fun ω : Ω => A ω * B ω) = cov)
    (hA4 : P.fourthAbsMoment A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : P.fourthAbsMoment B ≤ (K * β) ^ (2 : ℕ))
    (hpureA :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ Jx * A ω + (1 / 2) * Jxx * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ))
    (hpureB :
      ∀ ω : Ω,
        J x (y + B ω) - J x y
          ≤ Jy * B ω + (1 / 2) * Jyy * B ω ^ (2 : ℕ) +
            C₃ * |B ω| ^ (3 : ℕ))
    (hmixedPoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    P.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by
  have hA4sqrt :
      Real.sqrt (P.fourthAbsMoment A) ≤ K * α :=
    P.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq A hα hK hA4
  have hB4sqrt :
      Real.sqrt (P.fourthAbsMoment B) ≤ K * β :=
    P.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq B hβ hK hB4
  exact P.averagedComparableTaylorBound_of_pointwiseTaylor
    (J := J) (x := x) (y := y) (A := A) (B := B)
    (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
    (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K)
    hC₃ hAmean hBmean hA2 hB2 hcov
    (P.thirdAbsMoment_le_of_sqrtFourthMomentBound A hA2 hA4sqrt)
    (P.thirdAbsMoment_le_of_sqrtFourthMomentBound B hB2 hB4sqrt)
    (P.mixedThirdMoment_le_of_sqrtFourthMomentBounds A B
      hA2 hB2 hA4sqrt hB4sqrt)
    hpureA hpureB hmixedPoint

end

end

end
end UniqueGames
