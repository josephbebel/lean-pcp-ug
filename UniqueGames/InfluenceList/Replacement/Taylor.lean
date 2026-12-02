import UniqueGames.InfluenceList.Replacement.Algebra

/-!
# Averaged Taylor estimates for the one-coordinate replacement step

`UniqueGames.InfluenceList.Replacement.Algebra` contains the Borell-matrix cancellation and
case split for the one-coordinate replacement argument. This file proves the Taylor estimates
that precede it: pointwise pure-coordinate Taylor bounds and the mixed second-difference bound
average to the quadratic form plus third-moment remainders. The main results are the
one-coordinate replacement theorems
`oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment` and
`oneCoordinateReplacement_le_of_absCov_pointwiseTaylorConcavity_fourthMoment`.
-/

namespace UniqueGames
section
open Probability

open scoped BigOperators

noncomputable section

/-- Uniform third absolute moment of a finite real-valued variable. -/
def thirdAbsMomentAverage {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) : ℝ :=
  Probability.avg (fun ω : Ω => |A ω| ^ (3 : ℕ))

/--
Concrete comparison scale for the separated-variance subcase.

The paper only says to enlarge the comparable-variance constant after failed
absorption.  This explicit scale is large enough for both requirements:
`L² ≥ 1/2` and
`L² * (c₀ / (4 C₁))² ≥ 1`.
-/
def separatedComparisonScale (c₀ C₁ : ℝ) : ℝ :=
  max 1 (4 * C₁ / c₀)

/-- The explicit constant in the one-coordinate replacement bound: the maximum of `6 C₃ K`,
`2 C₃ K` and `2 (L + 1) C₃ K`, where `L = separatedComparisonScale c₀ C₁`. -/
def oneCoordinateReplacementConstant (C₃ K c₀ C₁ : ℝ) : ℝ :=
  let L := separatedComparisonScale c₀ C₁
  max (6 * (C₃ * K))
    (max (2 * (C₃ * K)) (2 * (L + 1) * (C₃ * K)))

/-- The explicit one-coordinate replacement constant is nonnegative. -/
theorem oneCoordinateReplacementConstant_nonneg
    {C₃ K c₀ C₁ : ℝ} (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K) :
    0 ≤ oneCoordinateReplacementConstant C₃ K c₀ C₁ := by
  have hfirst : 0 ≤ 6 * (C₃ * K) := by positivity
  unfold oneCoordinateReplacementConstant
  exact hfirst.trans (le_max_left _ _)

/-- The separated comparison scale is always nonnegative. -/
theorem separatedComparisonScale_nonneg (c₀ C₁ : ℝ) :
    0 ≤ separatedComparisonScale c₀ C₁ := by
  unfold separatedComparisonScale
  exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)

/--
The concrete separated comparison scale satisfies the two inequalities needed
by the full case split.
-/
theorem separatedComparisonScale_conditions
    {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    1 ≤ separatedComparisonScale c₀ C₁ ^ (2 : ℕ) *
        (c₀ / (4 * C₁)) ^ (2 : ℕ) ∧
      (1 / 2 : ℝ) ≤ separatedComparisonScale c₀ C₁ ^ (2 : ℕ) := by
  let L := separatedComparisonScale c₀ C₁
  have hL_ge_one : 1 ≤ L := by
    unfold L separatedComparisonScale
    exact le_max_left _ _
  have hL_ge_ratio : 4 * C₁ / c₀ ≤ L := by
    unfold L separatedComparisonScale
    exact le_max_right _ _
  have hratio_pos : 0 < 4 * C₁ / c₀ := by
    positivity
  have hden_pos : 0 < c₀ / (4 * C₁) := by
    positivity
  have hprod_ge_one : 1 ≤ L * (c₀ / (4 * C₁)) := by
    have hmul :
        (4 * C₁ / c₀) * (c₀ / (4 * C₁))
          ≤ L * (c₀ / (4 * C₁)) :=
      mul_le_mul_of_nonneg_right hL_ge_ratio (le_of_lt hden_pos)
    have hcancel :
        (4 * C₁ / c₀) * (c₀ / (4 * C₁)) = 1 := by
      field_simp [ne_of_gt hc₀, ne_of_gt hC₁]
    linarith
  constructor
  · calc
      (1 : ℝ) ≤ (L * (c₀ / (4 * C₁))) ^ (2 : ℕ) := by
            nlinarith
      _ = L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ) := by
            ring
  · have hLsq_ge_one : (1 : ℝ) ≤ L ^ (2 : ℕ) := by
      nlinarith
    linarith

/--
Maximal-correlation covariance control plus a uniform mixed-derivative bound
produce the two covariance hypotheses used by the replacement theorem.
-/
theorem covariance_and_leading_bounds_of_absCov
    {Jxy JxyBound ρ α β cov : ℝ}
    (hρ : 0 ≤ ρ)
    (hJxy_nonneg : 0 ≤ Jxy)
    (hJxy_le : Jxy ≤ JxyBound)
    (hcovAbs : |cov| ≤ ρ * (Real.sqrt α * Real.sqrt β)) :
    cov ≤ ρ * (Real.sqrt α * Real.sqrt β) ∧
      Jxy * cov ≤ (JxyBound * ρ) * (Real.sqrt α * Real.sqrt β) := by
  have hsqrt_prod_nonneg :
      0 ≤ Real.sqrt α * Real.sqrt β :=
    mul_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg β)
  have hrhs_nonneg :
      0 ≤ ρ * (Real.sqrt α * Real.sqrt β) :=
    mul_nonneg hρ hsqrt_prod_nonneg
  have hcov :
      cov ≤ ρ * (Real.sqrt α * Real.sqrt β) :=
    (le_abs_self cov).trans hcovAbs
  have hcov_mul :
      Jxy * cov ≤ Jxy * (ρ * (Real.sqrt α * Real.sqrt β)) :=
    mul_le_mul_of_nonneg_left hcov hJxy_nonneg
  have hJxy_scale :
      Jxy * (ρ * (Real.sqrt α * Real.sqrt β))
        ≤ JxyBound * (ρ * (Real.sqrt α * Real.sqrt β)) :=
    mul_le_mul_of_nonneg_right hJxy_le hrhs_nonneg
  constructor
  · exact hcov
  · calc
      Jxy * cov
          ≤ Jxy * (ρ * (Real.sqrt α * Real.sqrt β)) := hcov_mul
      _ ≤ JxyBound * (ρ * (Real.sqrt α * Real.sqrt β)) := hJxy_scale
      _ = (JxyBound * ρ) * (Real.sqrt α * Real.sqrt β) := by ring

/-- Pointwise `F ≤ G` implies `avg F ≤ avg G`. -/
theorem finiteAvg_le_of_pointwise
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F G : Ω → ℝ)
    (h : ∀ ω, F ω ≤ G ω) :
    Probability.avg F ≤ Probability.avg G := by
  classical
  unfold Probability.avg
  have hcard : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ω _ => h ω) hcard

/-- Average of a constant over a nonempty finite type. -/
theorem finiteAvg_const
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    Probability.avg (fun _ : Ω => c) = c := by
  classical
  unfold Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero)
  rw [Finset.sum_const, Finset.card_univ]
  simp [nsmul_eq_mul]

/-- Subtracting a constant commutes with finite averaging. -/
theorem finiteAvg_sub_const
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (c : ℝ) :
    Probability.avg (fun ω : Ω => F ω - c) = Probability.avg F - c := by
  classical
  unfold Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  simp [nsmul_eq_mul]
  field_simp [hcard]

/--
The averaged joint increment `avg J(x + A, y + B) - J x y` is the sum of the two averaged
pure-coordinate increments and the averaged mixed second difference.
-/
theorem jointIncrementAverage_eq_pure_add_pure_add_mixed
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ) :
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      =
    Probability.avg (fun ω : Ω => J (x + A ω) y - J x y) +
      Probability.avg (fun ω : Ω => J x (y + B ω) - J x y) +
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω)) := by
  classical
  have hleft :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y =
        Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω) - J x y) := by
    rw [finiteAvg_sub_const]
  rw [hleft]
  unfold Probability.avg
  rw [Finset.sum_congr rfl (fun ω _ =>
    jointIncrement_eq_pure_add_pure_add_mixedSecondDifference
      J x y (A ω) (B ω))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/--
Cauchy-Schwarz turns a fourth-moment bound into the pure cubic moment bound
used by the comparable-variance Taylor estimate.
-/
theorem thirdAbsMomentAverage_le_of_sqrtFourthMomentBound
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → ℝ)
    {α K : ℝ}
    (hA2 : secondMomentAverage A = α)
    (hA4 : Real.sqrt (fourthAbsMomentAverage A) ≤ K * α) :
    thirdAbsMomentAverage A ≤ K * α * Real.sqrt α := by
  have hA2_plain :
      Probability.avg (fun ω : Ω => A ω ^ (2 : ℕ)) = α := by
    simpa [secondMomentAverage] using hA2
  have hA2_abs :
      Probability.avg (fun ω : Ω => |A ω| ^ (2 : ℕ)) = α := by
    rw [← hA2_plain]
    refine Probability.avg_eq_of_const ?_
    intro ω
    exact sq_abs (A ω)
  have hA4_sq :
      Probability.avg (fun ω : Ω => (A ω ^ (2 : ℕ)) ^ (2 : ℕ)) =
        fourthAbsMomentAverage A := by
    unfold fourthAbsMomentAverage
    refine Probability.avg_eq_of_const ?_
    intro ω
    rw [← sq_abs (A ω)]
    ring
  have hcs :=
    avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
      (Ω := Ω) (fun ω : Ω => |A ω| ^ (2 : ℕ)) (fun ω : Ω => |A ω|)
  have hcs' :
      thirdAbsMomentAverage A
        ≤ Real.sqrt (fourthAbsMomentAverage A) * Real.sqrt α := by
    unfold thirdAbsMomentAverage
    have hpow :
        (fun ω : Ω => |A ω| ^ (3 : ℕ)) =
          fun ω : Ω => A ω ^ (2 : ℕ) * |A ω| := by
      funext ω
      rw [← sq_abs (A ω)]
      ring
    rw [hpow]
    simpa [hA4_sq, hA2_plain] using hcs
  calc
    thirdAbsMomentAverage A
        ≤ Real.sqrt (fourthAbsMomentAverage A) * Real.sqrt α := hcs'
    _ ≤ (K * α) * Real.sqrt α :=
          mul_le_mul_of_nonneg_right hA4 (Real.sqrt_nonneg α)
    _ = K * α * Real.sqrt α := by ring

/--
The pure one-coordinate Taylor estimate averages to the expected quadratic
term plus a pure cubic moment.
-/
theorem pureTaylorAverage_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (φ : ℝ → ℝ) (x : ℝ) (A : Ω → ℝ)
    {slope second α C₃ : ℝ}
    (hmean : Probability.avg A = 0)
    (hA2 : secondMomentAverage A = α)
    (hpoint :
      ∀ ω : Ω,
        φ (x + A ω) - φ x
          ≤ slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
            C₃ * |A ω| ^ (3 : ℕ)) :
    Probability.avg (fun ω : Ω => φ (x + A ω) - φ x)
      ≤ (1 / 2) * second * α + C₃ * thirdAbsMomentAverage A := by
  classical
  have havg_le :
      Probability.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤
      Probability.avg (fun ω : Ω =>
        slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
          C₃ * |A ω| ^ (3 : ℕ)) :=
    finiteAvg_le_of_pointwise _ _ hpoint
  have hright :
      Probability.avg (fun ω : Ω =>
        slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
          C₃ * |A ω| ^ (3 : ℕ))
        =
      slope * Probability.avg A + (1 / 2) * second * secondMomentAverage A +
        C₃ * thirdAbsMomentAverage A := by
    unfold secondMomentAverage thirdAbsMomentAverage
    unfold Probability.avg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  calc
    Probability.avg (fun ω : Ω => φ (x + A ω) - φ x)
        ≤
      Probability.avg (fun ω : Ω =>
        slope * A ω + (1 / 2) * second * A ω ^ (2 : ℕ) +
          C₃ * |A ω| ^ (3 : ℕ)) := havg_le
    _ = (1 / 2) * second * α + C₃ * thirdAbsMomentAverage A := by
          rw [hright, hmean, hA2]
          ring

/--
The mixed second-difference Taylor estimate averages to the covariance term
plus the mixed third-moment remainder.
-/
theorem mixedSecondDifferenceAverage_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy cov C₃ : ℝ}
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hpoint :
      ∀ ω : Ω,
        mixedSecondDifference J x y (A ω) (B ω)
          ≤ Jxy * (A ω * B ω) +
            C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
              |A ω| * |B ω| ^ (2 : ℕ))) :
    Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
      ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B := by
  classical
  have havg_le :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤
      Probability.avg (fun ω : Ω =>
        Jxy * (A ω * B ω) +
          C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
            |A ω| * |B ω| ^ (2 : ℕ))) :=
    finiteAvg_le_of_pointwise _ _ hpoint
  have hright :
      Probability.avg (fun ω : Ω =>
        Jxy * (A ω * B ω) +
          C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
            |A ω| * |B ω| ^ (2 : ℕ)))
        =
      Jxy * Probability.avg (fun ω : Ω => A ω * B ω) +
        C₃ * mixedThirdMomentAverage A B := by
    unfold mixedThirdMomentAverage
    unfold Probability.avg
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  calc
    Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤
      Probability.avg (fun ω : Ω =>
        Jxy * (A ω * B ω) +
          C₃ * (|A ω| ^ (2 : ℕ) * |B ω| +
            |A ω| * |B ω| ^ (2 : ℕ))) := havg_le
    _ = Jxy * cov + C₃ * mixedThirdMomentAverage A B := by
          rw [hright, hcov]

/--
Pointwise pure Taylor estimates plus the mixed second-difference estimate give the averaged
Taylor bound for the comparable-variance case, the input to the Borell-matrix cancellation in
`UniqueGames.InfluenceList.Replacement.Algebra`.
-/
theorem averagedComparableTaylorBound_of_pointwiseTaylor
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy α β cov C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hA3 : thirdAbsMomentAverage A ≤ K * α * Real.sqrt α)
    (hB3 : thirdAbsMomentAverage B ≤ K * β * Real.sqrt β)
    (hmixed : mixedThirdMomentAverage A B ≤ K * mixedMomentError α β)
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by
  classical
  have hdecomp :
      ∀ ω : Ω,
        J (x + A ω) (y + B ω) - J x y
          =
        (J (x + A ω) y - J x y) +
          (J x (y + B ω) - J x y) +
          mixedSecondDifference J x y (A ω) (B ω) := by
    intro ω
    exact jointIncrement_eq_pure_add_pure_add_mixedSecondDifference
      J x y (A ω) (B ω)
  have hpureA_avg :
      Probability.avg (fun ω : Ω => J (x + A ω) y - J x y)
        ≤ (1 / 2) * Jxx * α + C₃ * thirdAbsMomentAverage A :=
    pureTaylorAverage_le
      (φ := fun z => J z y) (x := x) (A := A)
      (slope := Jx) (second := Jxx) (α := α) (C₃ := C₃)
      hAmean hA2 hpureA
  have hpureB_avg :
      Probability.avg (fun ω : Ω => J x (y + B ω) - J x y)
        ≤ (1 / 2) * Jyy * β + C₃ * thirdAbsMomentAverage B :=
    pureTaylorAverage_le
      (φ := fun z => J x z) (x := y) (A := B)
      (slope := Jy) (second := Jyy) (α := β) (C₃ := C₃)
      hBmean hB2 hpureB
  have hmixed_avg :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B :=
    mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hleft_eq :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y =
        Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω) - J x y) := by
    rw [finiteAvg_sub_const]
  have hsum_eq :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω) - J x y)
        =
      Probability.avg (fun ω : Ω => J (x + A ω) y - J x y) +
        Probability.avg (fun ω : Ω => J x (y + B ω) - J x y) +
        Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω)) := by
    unfold Probability.avg
    rw [Finset.sum_congr rfl (fun ω _ => hdecomp ω)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  have hraw :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (thirdAbsMomentAverage A + thirdAbsMomentAverage B +
          mixedThirdMomentAverage A B) := by
    rw [hleft_eq, hsum_eq]
    linarith
  have hmoments :
      thirdAbsMomentAverage A + thirdAbsMomentAverage B +
          mixedThirdMomentAverage A B
        ≤ K * comparableVarianceRemainder α β := by
    unfold comparableVarianceRemainder
    nlinarith
  have hrem :
      C₃ * (thirdAbsMomentAverage A + thirdAbsMomentAverage B +
          mixedThirdMomentAverage A B)
        ≤ C₃ * (K * comparableVarianceRemainder α β) :=
    mul_le_mul_of_nonneg_left hmoments hC₃
  calc
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤
      (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (thirdAbsMomentAverage A + thirdAbsMomentAverage B +
          mixedThirdMomentAverage A B) := hraw
    _ ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        C₃ * (K * comparableVarianceRemainder α β) := by
          linarith
    _ = (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by ring

/--
Fourth-moment form of the averaged comparable-regime Taylor bound.  This is the
finite-coordinate input used after hypercontractivity supplies fourth-moment
growth for the one-coordinate increments.
-/
theorem averagedComparableTaylorBound_of_pointwiseTaylor_fourthMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy α β cov C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ))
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
        (C₃ * K) * comparableVarianceRemainder α β := by
  have hA4sqrt :
      Real.sqrt (fourthAbsMomentAverage A) ≤ K * α :=
    sqrt_fourthAbsMomentAverage_le_of_fourthAbsMomentAverage_le_sq
      (A := A) hα hK hA4
  have hB4sqrt :
      Real.sqrt (fourthAbsMomentAverage B) ≤ K * β :=
    sqrt_fourthAbsMomentAverage_le_of_fourthAbsMomentAverage_le_sq
      (A := B) hβ hK hB4
  exact averagedComparableTaylorBound_of_pointwiseTaylor
    (J := J) (x := x) (y := y) (A := A) (B := B)
    (Jx := Jx) (Jy := Jy) (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy)
    (α := α) (β := β) (cov := cov) (C₃ := C₃) (K := K)
    hC₃ hAmean hBmean hA2 hB2 hcov
    (thirdAbsMomentAverage_le_of_sqrtFourthMomentBound
      (A := A) hA2 hA4sqrt)
    (thirdAbsMomentAverage_le_of_sqrtFourthMomentBound
      (A := B) hB2 hB4sqrt)
    (mixedThirdMomentAverage_le_of_fourthMomentBounds
      (A := A) (B := B) hα hβ hK hA2 hB2 hA4 hB4)
    hpureA hpureB hmixedPoint

/--
Taylor bound for the separated-variance case in which the first coordinate carries the
strong-concavity loss.

The theorem derives the hypothesis
`E - base ≤ -(c₀ / 2) α + C₁ sqrt α sqrt β + C₂ * mixedMomentError α β`
used by `oneCoordinateReplacement_le_of_leftSeparatedTaylorAlternatives`.
-/
theorem leftSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy slopeA slopeB c₀ α β cov C₁ C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hmoment : mixedThirdMomentAverage A B ≤ K * mixedMomentError α β)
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
        (C₃ * K) * mixedMomentError α β := by
  classical
  have hpureA_avg :
      Probability.avg (fun ω : Ω => J (x + A ω) y - J x y)
        ≤ -(c₀ / 2) * α :=
    pureCoordinateMovement_le_of_quadraticUpper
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
      Probability.avg (fun ω : Ω => J x (y + B ω) - J x y) ≤ 0 := by
    have h :=
      pureCoordinateMovement_le_of_quadraticUpper
        (φ := fun z => J x z) (x := y) (A := B)
        (slope := slopeB) (c := 0) (α := β)
        hBmean hB2 hpureB_quad
    simpa using h
  have hmixed_avg :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B :=
    mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hrem :
      C₃ * mixedThirdMomentAverage A B
        ≤ C₃ * (K * mixedMomentError α β) :=
    mul_le_mul_of_nonneg_left hmoment hC₃
  have hmixed_bound :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by
    calc
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
          ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B := hmixed_avg
      _ ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          C₃ * (K * mixedMomentError α β) := by
            exact add_le_add hleading hrem
      _ = C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by ring
  rw [jointIncrementAverage_eq_pure_add_pure_add_mixed J x y A B]
  linarith

/--
Taylor bound for the separated-variance case in which the second coordinate carries the
strong-concavity loss (the mirror image of
`leftSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor`).
-/
theorem rightSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jxy slopeA slopeB c₀ α β cov C₁ C₃ K : ℝ}
    (hC₃ : 0 ≤ C₃)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hmoment : mixedThirdMomentAverage A B ≤ K * mixedMomentError α β)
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
      ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
        (C₃ * K) * mixedMomentError α β := by
  classical
  have hpureA_quad :
      ∀ ω : Ω,
        J (x + A ω) y - J x y
          ≤ slopeA * A ω - (0 / 2 : ℝ) * A ω ^ (2 : ℕ) := by
    intro ω
    have := hpureA ω
    linarith
  have hpureA_avg :
      Probability.avg (fun ω : Ω => J (x + A ω) y - J x y) ≤ 0 := by
    have h :=
      pureCoordinateMovement_le_of_quadraticUpper
        (φ := fun z => J z y) (x := x) (A := A)
        (slope := slopeA) (c := 0) (α := α)
        hAmean hA2 hpureA_quad
    simpa using h
  have hpureB_avg :
      Probability.avg (fun ω : Ω => J x (y + B ω) - J x y)
        ≤ -(c₀ / 2) * β :=
    pureCoordinateMovement_le_of_quadraticUpper
      (φ := fun z => J x z) (x := y) (A := B)
      (slope := slopeB) (c := c₀) (α := β)
      hBmean hB2 hpureB
  have hmixed_avg :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B :=
    mixedSecondDifferenceAverage_le
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (cov := cov) (C₃ := C₃) hcov hmixedPoint
  have hrem :
      C₃ * mixedThirdMomentAverage A B
        ≤ C₃ * (K * mixedMomentError α β) :=
    mul_le_mul_of_nonneg_left hmoment hC₃
  have hmixed_bound :
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
        ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by
    calc
      Probability.avg (fun ω : Ω => mixedSecondDifference J x y (A ω) (B ω))
          ≤ Jxy * cov + C₃ * mixedThirdMomentAverage A B := hmixed_avg
      _ ≤ C₁ * (Real.sqrt α * Real.sqrt β) +
          C₃ * (K * mixedMomentError α β) := by
            exact add_le_add hleading hrem
      _ = C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β := by ring
  rw [jointIncrementAverage_eq_pure_add_pure_add_mixed J x y A B]
  linarith

/--
One-coordinate replacement theorem from pointwise Taylor data.

The hypotheses are: pure-coordinate Taylor bounds for the comparable-variance case, strong
coordinatewise concavity for the separated cases, the mixed second-difference Taylor bound,
fourth-moment control of the increments, the maximal-correlation / Borell-matrix quadratic
cancellation, and the constants of the separated cases.
-/
theorem oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy ρ α β cov C₃ K c₀ C₁ L : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hL : 0 ≤ L)
    (hL_absorb : 1 ≤ L ^ (2 : ℕ) * (c₀ / (4 * C₁)) ^ (2 : ℕ))
    (hL_sep : (1 / 2 : ℝ) ≤ L ^ (2 : ℕ))
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovMax : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ))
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        max (6 * (C₃ * K))
          (max (2 * (C₃ * K)) (2 * (L + 1) * (C₃ * K))) *
          commonInfluenceError α β := by
  have hC : 0 ≤ C₃ * K := mul_nonneg hC₃ hK
  have hcomparable :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ (1 / 2) * Jxx * α + Jxy * cov + (1 / 2) * Jyy * β +
          (C₃ * K) * comparableVarianceRemainder α β :=
    averagedComparableTaylorBound_of_pointwiseTaylor_fourthMoment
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
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * α + C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β :=
    leftSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (slopeA := Jx) (slopeB := Jy) (c₀ := c₀)
      (α := α) (β := β) (cov := cov) (C₁ := C₁) (C₃ := C₃) (K := K)
      hC₃ hAmean hBmean hA2 hB2 hcov hleading
      (mixedThirdMomentAverage_le_of_fourthMomentBounds
        (A := A) (B := B) hα hβ hK hA2 hB2 hA4 hB4)
      hpureConcaveA hpureB_linear hmixedPoint
  have hpureA_linear :
      ∀ ω : Ω, J (x + A ω) y - J x y ≤ Jx * A ω := by
    intro ω
    have hsq : 0 ≤ (c₀ / 2) * A ω ^ (2 : ℕ) := by
      exact mul_nonneg (by positivity) (sq_nonneg _)
    have := hpureConcaveA ω
    linarith
  have hright :
      Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω)) - J x y
        ≤ -(c₀ / 2) * β + C₁ * (Real.sqrt α * Real.sqrt β) +
          (C₃ * K) * mixedMomentError α β :=
    rightSeparatedIncrementBound_of_pointwiseConcavityMixedTaylor
      (J := J) (x := x) (y := y) (A := A) (B := B)
      (Jxy := Jxy) (slopeA := Jx) (slopeB := Jy) (c₀ := c₀)
      (α := α) (β := β) (cov := cov) (C₁ := C₁) (C₃ := C₃) (K := K)
      hC₃ hAmean hBmean hA2 hB2 hcov hleading
      (mixedThirdMomentAverage_le_of_fourthMomentBounds
        (A := A) (B := B) hα hβ hK hA2 hB2 hA4 hB4)
      hpureA_linear hpureConcaveB hmixedPoint
  exact oneCoordinateReplacement_le_of_taylorAlternatives
    (J := J) (x := x) (y := y) (A := A) (B := B)
    (Jxx := Jxx) (Jxy := Jxy) (Jyy := Jyy) (ρ := ρ)
    (α := α) (β := β) (cov := cov)
    (Csep := C₃ * K) (Ccomp := C₃ * K)
    (c₀ := c₀) (C₁ := C₁) (L := L)
    hα hβ hC hC hc₀ hC₁ hL hL_absorb hL_sep
    hJxy hcovMax hmatrix hleft hright hcomparable

/--
One-coordinate replacement theorem with the separated-case scale fixed to
`separatedComparisonScale c₀ C₁`.
-/
theorem oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment_concreteConstant
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy ρ α β cov C₃ K c₀ C₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : secondMomentAverage A = α)
    (hB2 : secondMomentAverage B = β)
    (hcov : Probability.avg (fun ω : Ω => A ω * B ω) = cov)
    (hcovMax : cov ≤ ρ * (Real.sqrt α * Real.sqrt β))
    (hleading : Jxy * cov ≤ C₁ * (Real.sqrt α * Real.sqrt β))
    (hJxy : 0 ≤ Jxy)
    (hmatrix :
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ))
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y + oneCoordinateReplacementConstant C₃ K c₀ C₁ *
          commonInfluenceError α β := by
  have hscale := separatedComparisonScale_conditions hc₀ hC₁
  have h :=
    oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment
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
One-coordinate replacement theorem with maximal-correlation covariance control.

The covariance hypotheses are derived from
`|cov| ≤ ρ sqrt α sqrt β`, `Jxy ≥ 0`, and a uniform mixed-derivative bound
`Jxy ≤ JxyBound`. The constant is `oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ)`.
-/
theorem oneCoordinateReplacement_le_of_absCov_pointwiseTaylorConcavity_fourthMoment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (J : ℝ → ℝ → ℝ) (x y : ℝ) (A B : Ω → ℝ)
    {Jx Jy Jxx Jxy Jyy JxyBound ρ α β cov C₃ K c₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hC₃ : 0 ≤ C₃) (hK : 0 ≤ K)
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
      ∀ s t : ℝ, Jxx * s ^ (2 : ℕ) + 2 * ρ * Jxy * (s * t) +
        Jyy * t ^ (2 : ℕ) ≤ 0)
    (hA4 : fourthAbsMomentAverage A ≤ (K * α) ^ (2 : ℕ))
    (hB4 : fourthAbsMomentAverage B ≤ (K * β) ^ (2 : ℕ))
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
    Probability.avg (fun ω : Ω => J (x + A ω) (y + B ω))
      ≤ J x y +
        oneCoordinateReplacementConstant C₃ K c₀ (JxyBound * ρ) *
          commonInfluenceError α β := by
  have hcovs :=
    covariance_and_leading_bounds_of_absCov
      (Jxy := Jxy) (JxyBound := JxyBound) (ρ := ρ)
      (α := α) (β := β) (cov := cov)
      (le_of_lt hρ) hJxy hJxy_le hcovAbs
  exact
    oneCoordinateReplacement_le_of_pointwiseTaylorConcavity_fourthMoment_concreteConstant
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
end UniqueGames
