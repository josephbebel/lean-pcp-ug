import UniqueGames.InfluenceList.BorellHessian.LocalReplacement
import UniqueGames.InfluenceList.MomentBounds
import UniqueGames.InfluenceList.Replacement.MaxCorrelation

/-!
# Long-code one-coordinate Borell replacement

This file applies the abstract one-coordinate Borell replacement theorem to the q-ary noisy
long-code coordinate law `longCodeCoordPairMass`, the law of one coordinate revealed in the
replacement argument.

The new input is the conditional-expectation calculation for the single-coordinate noise kernel:
after centering against the uniform marginal, the kernel acts by the scalar `ρ`.  This proves the
maximal-correlation hypothesis for the coordinate pair, and the finite-fiber fourth-moment
estimates supply the moment hypotheses of the replacement theorem.
-/

namespace UniqueGames
section
open Probability Gaussian

open scoped BigOperators

noncomputable section

/--
One row of the q-ary coordinate kernel acts as `ρ` times the point mass plus a
uniform averaging component.
-/
theorem sum_longCodeCoordKernel_mul_eq_rho_mul_add_uniformSum
    {q : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodeValue q)
    (B : LongCodeValue q → ℝ) :
    ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y * B y =
      ρ * B x + ((1 - ρ) / (q : ℝ)) *
        ∑ y : LongCodeValue q, B y := by
  classical
  let c : ℝ := (1 - ρ) / (q : ℝ)
  have hxmem : x ∈ (Finset.univ : Finset (LongCodeValue q)) := by
    simp
  have hsplit :
      ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y * B y =
        (Finset.univ.erase x).sum
            (fun y : LongCodeValue q =>
              longCodeCoordKernel (q := q) ρ x y * B y) +
          longCodeCoordKernel (q := q) ρ x x * B x := by
    have herase :
        (Finset.univ.erase x).sum
            (fun y : LongCodeValue q =>
              longCodeCoordKernel (q := q) ρ x y * B y) =
          (∑ y : LongCodeValue q,
              longCodeCoordKernel (q := q) ρ x y * B y) -
            longCodeCoordKernel (q := q) ρ x x * B x := by
      simp [Finset.sum_erase_eq_sub, hxmem]
    linarith
  have hrest :
      (Finset.univ.erase x).sum
          (fun y : LongCodeValue q =>
            longCodeCoordKernel (q := q) ρ x y * B y) =
        c * (Finset.univ.erase x).sum B := by
    calc
      (Finset.univ.erase x).sum
          (fun y : LongCodeValue q =>
            longCodeCoordKernel (q := q) ρ x y * B y)
          =
        (Finset.univ.erase x).sum
          (fun y : LongCodeValue q => c * B y) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            simp [longCodeCoordKernel, hyx, c]
      _ = c * (Finset.univ.erase x).sum B := by
            rw [Finset.mul_sum]
  have hsumErase :
      (Finset.univ.erase x).sum B =
        (∑ y : LongCodeValue q, B y) - B x := by
    simp [Finset.sum_erase_eq_sub, hxmem]
  calc
    ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y * B y
        =
      (Finset.univ.erase x).sum
          (fun y : LongCodeValue q =>
            longCodeCoordKernel (q := q) ρ x y * B y) +
        longCodeCoordKernel (q := q) ρ x x * B x := hsplit
    _ = c * ((∑ y : LongCodeValue q, B y) - B x) +
        (ρ + c) * B x := by
        rw [hrest, hsumErase]
        simp [longCodeCoordKernel, c]
    _ = ρ * B x + c * ∑ y : LongCodeValue q, B y := by
        ring
    _ = ρ * B x + ((1 - ρ) / (q : ℝ)) *
        ∑ y : LongCodeValue q, B y := by
        rfl

/-- A uniformly centered function is an eigenfunction of one kernel row. -/
theorem sum_longCodeCoordKernel_mul_eq_rho_mul_of_uniformAvg_zero
    {q : ℕ} [NeZero q] (ρ : ℝ) (x : LongCodeValue q)
    (B : LongCodeValue q → ℝ) (hBavg : Probability.avg B = 0) :
    ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y * B y =
      ρ * B x := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hcard_ne :
      (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := by
    simpa [LongCodeValue, ZMod.card] using ne_of_gt hq_pos
  have hsum_zero : (∑ y : LongCodeValue q, B y) = 0 := by
    have havg :
        (∑ y : LongCodeValue q, B y) /
            (Fintype.card (LongCodeValue q) : ℝ) = 0 := by
      simpa [Probability.avg] using hBavg
    have hmul := congrArg
      (fun t : ℝ => t * (Fintype.card (LongCodeValue q) : ℝ)) havg
    field_simp [hcard_ne] at hmul
    simpa using hmul
  rw [sum_longCodeCoordKernel_mul_eq_rho_mul_add_uniformSum
    (q := q) ρ x B, hsum_zero]
  ring

/--
The joint product average of the noisy long-code coordinate law is `ρ` times
the uniform inner product once the right endpoint increment is centered.
-/
theorem longCodeCoordPairMass_pairProductAvg_eq_rho_mul_uniformProductAvg
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A B : LongCodeValue q → ℝ)
    (hBavg :
      (longCodeCoordPairMass (q := q) ρ hρ).rightAvg B = 0) :
    (longCodeCoordPairMass (q := q) ρ hρ).pairProductAvg A B =
      ρ * Probability.avg (fun z : LongCodeValue q => A z * B z) := by
  classical
  have hBavg_uniform : Probability.avg B = 0 := by
    simpa [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := ρ) hρ B]
      using hBavg
  have hrow :
      ∀ x : LongCodeValue q,
        ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y * B y =
          ρ * B x := by
    intro x
    exact
      sum_longCodeCoordKernel_mul_eq_rho_mul_of_uniformAvg_zero
        (q := q) ρ x B hBavg_uniform
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  unfold FiniteProbabilityMass.pairProductAvg FiniteProbabilityMass.avg Probability.avg
  calc
    (∑ xy : LongCodeValue q × LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ xy.1 xy.2 *
          (A xy.1 * B xy.2))
        =
      ∑ x : LongCodeValue q, ∑ y : LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ x y *
          (A x * B y) := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ x : LongCodeValue q,
        (1 / (q : ℝ)) * A x *
          ∑ y : LongCodeValue q,
            longCodeCoordKernel (q := q) ρ x y * B y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ =
      ∑ x : LongCodeValue q,
        (1 / (q : ℝ)) * A x * (ρ * B x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [hrow x]
    _ = ρ * ((∑ x : LongCodeValue q, A x * B x) / (q : ℝ)) := by
        calc
          ∑ x : LongCodeValue q, (1 / (q : ℝ)) * A x * (ρ * B x)
              = ∑ x : LongCodeValue q, (ρ / (q : ℝ)) * (A x * B x) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
          _ = (ρ / (q : ℝ)) * ∑ x : LongCodeValue q, A x * B x := by
              rw [Finset.mul_sum]
          _ = ρ * ((∑ x : LongCodeValue q, A x * B x) / (q : ℝ)) := by
              field_simp [hq_ne]
    _ =
      ρ * ((∑ x : LongCodeValue q, A x * B x) /
        (Fintype.card (LongCodeValue q) : ℝ)) := by
        simp [LongCodeValue, ZMod.card]

/--
The q-ary noisy long-code coordinate pair has maximal correlation at most the noise parameter
`ρ`.
-/
theorem longCodeCoordPairMass_pairMaximalCorrelationAtMost
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (longCodeCoordPairMass (q := q) ρ hρ).PairMaximalCorrelationAtMost ρ := by
  intro A B _hAmean hBmean
  have hprod :=
    longCodeCoordPairMass_pairProductAvg_eq_rho_mul_uniformProductAvg
      (q := q) (ρ := ρ) hρ A B hBmean
  have hcs :
      |Probability.avg (fun z : LongCodeValue q => A z * B z)|
        ≤ Real.sqrt (secondMomentAverage A) *
          Real.sqrt (secondMomentAverage B) :=
    abs_avg_mul_le_sqrt_secondMomentAverage_mul_sqrt (A := A) (B := B)
  have hleft :
      (longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A =
        secondMomentAverage A := by
    simpa [secondMomentAverage] using
      longCodeCoordPairMass_leftSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A
  have hright :
      (longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B =
        secondMomentAverage B := by
    simpa [secondMomentAverage] using
      longCodeCoordPairMass_rightSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B
  calc
    |(longCodeCoordPairMass (q := q) ρ hρ).pairProductAvg A B|
        = |ρ * Probability.avg (fun z : LongCodeValue q => A z * B z)| := by
        rw [hprod]
    _ = ρ * |Probability.avg (fun z : LongCodeValue q => A z * B z)| := by
        rw [abs_mul, abs_of_nonneg hρ.1]
    _ ≤ ρ *
        (Real.sqrt (secondMomentAverage A) *
          Real.sqrt (secondMomentAverage B)) :=
        mul_le_mul_of_nonneg_left hcs hρ.1
    _ = ρ *
        (Real.sqrt ((longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A) *
          Real.sqrt ((longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B)) := by
        rw [hleft, hright]

/--
One-coordinate replacement for the q-ary noisy long-code coordinate pair, using `x`-first
mixed-partial control.

The probabilistic hypotheses of the abstract replacement theorem are proved from the coordinate
law: maximal correlation is the kernel eigenvalue calculation above, and the fourth moments come
from finite-fiber norm equivalence with `K = q`.
-/
theorem exists_constants_longCodeCoordPair_regularizedBorell_IccTaylor_xMixedPartial
    {q : ℕ} [NeZero q] {ρ δ x y : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (A B : LongCodeValue q → ℝ)
    {α β C₃ : ℝ}
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : Probability.avg (fun u : LongCodeValue q => A u ^ (2 : ℕ)) = α)
    (hB2 : Probability.avg (fun v : LongCodeValue q => B v ^ (2 : ℕ)) = β)
    (hJxTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) 0 1 C₃)
    (hJyTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) 0 1 C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : LongCodeValue q, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : LongCodeValue q, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      XMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ Cxy : ℝ, 0 < c₀ ∧ 0 < Cxy ∧
      (longCodeCoordPairMass (q := q) ρ hρ).avg (fun xy =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
            commonInfluenceError α β := by
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  have hAmean_mass : mass.leftAvg A = 0 := by
    rw [longCodeCoordPairMass_leftAvg_eq_uniform (q := q) (ρ := ρ) hρ A]
    exact hAmean
  have hBmean_mass : mass.rightAvg B = 0 := by
    rw [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := ρ) hρ B]
    exact hBmean
  have hA2_mass : mass.leftSecondMoment A = α := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ A]
    exact hA2
  have hB2_mass : mass.rightSecondMoment B = β := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ B]
    exact hB2
  have hα_nonneg : 0 ≤ α := by
    rw [← hA2_mass]
    exact mass.secondMoment_nonneg (fun xy : LongCodeValue q × LongCodeValue q => A xy.1)
  have hβ_nonneg : 0 ≤ β := by
    rw [← hB2_mass]
    exact mass.secondMoment_nonneg (fun xy : LongCodeValue q × LongCodeValue q => B xy.2)
  have hK : 0 ≤ (q : ℝ) := by
    exact_mod_cast Nat.zero_le q
  rcases longCodeCoordPairMass_fourthMomentBounds
    (q := q) (ρ := ρ) hρ A B hA2_mass hB2_mass with
    ⟨hA4, hB4⟩
  exact
    FiniteProbabilityMass.exists_constants_pairOneCoordinateReplacement_le_of_regularizedBorell_IccTaylor_xMixedPartial_fourthMoment
      (mass := mass) (x := x) (y := y) (ρ := ρ) (δ := δ)
      (A := A) (B := B)
      (α := α) (β := β) (cov := mass.pairProductAvg A B)
      (C₃ := C₃) (K := (q : ℝ))
      hρ_abs hρ_pos hδ_pos hδ_lt
      (longCodeCoordPairMass_pairMaximalCorrelationAtMost (q := q) (ρ := ρ) hρ)
      hα_nonneg hβ_nonneg hK
      hAmean_mass hBmean_mass hA2_mass hB2_mass rfl
      hA4 hB4 hJxTaylor hJyTaylor
      hx_mem hy_mem hA_range hB_range hmixedPartial

/--
Symmetric one-coordinate replacement for the q-ary noisy long-code coordinate pair, using
`y`-first mixed-partial control.
-/
theorem exists_constants_longCodeCoordPair_regularizedBorell_IccTaylor_yMixedPartial
    {q : ℕ} [NeZero q] {ρ δ x y : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (A B : LongCodeValue q → ℝ)
    {α β C₃ : ℝ}
    (hAmean : Probability.avg A = 0)
    (hBmean : Probability.avg B = 0)
    (hA2 : Probability.avg (fun u : LongCodeValue q => A u ^ (2 : ℕ)) = α)
    (hB2 : Probability.avg (fun v : LongCodeValue q => B v ^ (2 : ℕ)) = β)
    (hJxTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ z y) 0 1 C₃)
    (hJyTaylor :
      MooIccThirdDerivBound
        (fun z : ℝ => borellJRegularized ρ δ x z) 0 1 C₃)
    (hx_mem : x ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : y ∈ Set.Icc (0 : ℝ) 1)
    (hA_range : ∀ u : LongCodeValue q, x + A u ∈ Set.Icc (0 : ℝ) 1)
    (hB_range : ∀ v : LongCodeValue q, y + B v ∈ Set.Icc (0 : ℝ) 1)
    (hmixedPartial :
      YMixedPartialControl
        (fun u v : ℝ => borellJRegularized ρ δ u v)
        x y (borellJRegularizedMixedXY ρ δ x y) C₃) :
    ∃ c₀ Cxy : ℝ, 0 < c₀ ∧ 0 < Cxy ∧
      (longCodeCoordPairMass (q := q) ρ hρ).avg (fun xy =>
          borellJRegularized ρ δ (x + A xy.1) (y + B xy.2))
        ≤ borellJRegularized ρ δ x y +
          oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * ρ) *
            commonInfluenceError α β := by
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hρ_abs : |ρ| < 1 := by
    rw [abs_of_pos hρ_pos]
    exact hρ_lt
  have hAmean_mass : mass.leftAvg A = 0 := by
    rw [longCodeCoordPairMass_leftAvg_eq_uniform (q := q) (ρ := ρ) hρ A]
    exact hAmean
  have hBmean_mass : mass.rightAvg B = 0 := by
    rw [longCodeCoordPairMass_rightAvg_eq_uniform (q := q) (ρ := ρ) hρ B]
    exact hBmean
  have hA2_mass : mass.leftSecondMoment A = α := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ A]
    exact hA2
  have hB2_mass : mass.rightSecondMoment B = β := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ B]
    exact hB2
  have hα_nonneg : 0 ≤ α := by
    rw [← hA2_mass]
    exact mass.secondMoment_nonneg (fun xy : LongCodeValue q × LongCodeValue q => A xy.1)
  have hβ_nonneg : 0 ≤ β := by
    rw [← hB2_mass]
    exact mass.secondMoment_nonneg (fun xy : LongCodeValue q × LongCodeValue q => B xy.2)
  have hK : 0 ≤ (q : ℝ) := by
    exact_mod_cast Nat.zero_le q
  rcases longCodeCoordPairMass_fourthMomentBounds
    (q := q) (ρ := ρ) hρ A B hA2_mass hB2_mass with
    ⟨hA4, hB4⟩
  exact
    FiniteProbabilityMass.exists_constants_pairOneCoordinateReplacement_le_of_regularizedBorell_IccTaylor_yMixedPartial_fourthMoment
      (mass := mass) (x := x) (y := y) (ρ := ρ) (δ := δ)
      (A := A) (B := B)
      (α := α) (β := β) (cov := mass.pairProductAvg A B)
      (C₃ := C₃) (K := (q : ℝ))
      hρ_abs hρ_pos hδ_pos hδ_lt
      (longCodeCoordPairMass_pairMaximalCorrelationAtMost (q := q) (ρ := ρ) hρ)
      hα_nonneg hβ_nonneg hK
      hAmean_mass hBmean_mass hA2_mass hB2_mass rfl
      hA4 hB4 hJxTaylor hJyTaylor
      hx_mem hy_mem hA_range hB_range hmixedPartial

end

end
end UniqueGames
