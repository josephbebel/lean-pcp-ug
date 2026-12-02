import Probability.FiniteMass.Basic
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# One-coordinate fourth and mixed moment bounds

The one-coordinate replacement theorem needs fourth-moment hypotheses for the Doob increments.
For a single finite q-ary coordinate this is a finite-dimensional norm-equivalence statement: on
a uniform fiber, `L4` is controlled by `L2` with a constant depending only on the alphabet size.
The mixed third-moment bounds then follow from the weighted Cauchy–Schwarz lemmas in
`Probability.FiniteMass.Basic`.
-/

namespace UniqueGames
section
open Probability

open scoped BigOperators

noncomputable section

/--
Uniform finite-fiber `L4`/`L2` norm equivalence in moment form.

For a function on a finite nonempty type, the fourth absolute moment is bounded by `|Ω|` times
the square of the second moment.  On a single finite coordinate this takes the place of a
hypercontractive estimate.
-/
theorem uniformFourthAbsMoment_le_card_mul_secondMoment_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → ℝ) :
    Probability.avg (fun x : Ω => |A x| ^ (4 : ℕ))
      ≤
    (Fintype.card Ω : ℝ) *
      (Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  classical
  let secondSum : ℝ := ∑ x : Ω, A x ^ (2 : ℕ)
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have hsecond_nonneg : 0 ≤ secondSum := by
    exact Finset.sum_nonneg fun x _hx => sq_nonneg (A x)
  have hpoint :
      ∀ x : Ω, |A x| ^ (4 : ℕ) ≤ A x ^ (2 : ℕ) * secondSum := by
    intro x
    have hx_le_sum : A x ^ (2 : ℕ) ≤ secondSum :=
      Finset.single_le_sum
        (fun y _hy => sq_nonneg (A y))
        (Finset.mem_univ x)
    calc
      |A x| ^ (4 : ℕ)
          = A x ^ (2 : ℕ) * A x ^ (2 : ℕ) := by
              rw [← sq_abs (A x)]
              ring
      _ ≤ A x ^ (2 : ℕ) * secondSum :=
          mul_le_mul_of_nonneg_left hx_le_sum (sq_nonneg (A x))
  have hsum :
      (∑ x : Ω, |A x| ^ (4 : ℕ))
        ≤ ∑ x : Ω, A x ^ (2 : ℕ) * secondSum :=
    Finset.sum_le_sum fun x _hx => hpoint x
  calc
    Probability.avg (fun x : Ω => |A x| ^ (4 : ℕ))
        =
      (∑ x : Ω, |A x| ^ (4 : ℕ)) /
        (Fintype.card Ω : ℝ) := by
        rfl
    _ ≤ (∑ x : Ω, A x ^ (2 : ℕ) * secondSum) /
        (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos)
    _ = secondSum * secondSum / (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_mul]
    _ =
      (Fintype.card Ω : ℝ) *
        (secondSum / (Fintype.card Ω : ℝ)) ^ (2 : ℕ) := by
        field_simp [ne_of_gt hcard_pos]
    _ =
      (Fintype.card Ω : ℝ) *
        (Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) := by
        rfl

/--
The one-coordinate fourth-moment bound in the form `fourthMoment ≤ (K * secondMoment)^2` taken by
the replacement theorem, with `K = |Ω|` on a finite uniform coordinate.
-/
theorem uniformFourthAbsMoment_le_card_mul_secondMoment_sq_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → ℝ) :
    Probability.avg (fun x : Ω => |A x| ^ (4 : ℕ))
      ≤
    ((Fintype.card Ω : ℝ) *
      Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  have hbase := uniformFourthAbsMoment_le_card_mul_secondMoment_sq A
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have hcard_sq :
      (Fintype.card Ω : ℝ) ≤ (Fintype.card Ω : ℝ) ^ (2 : ℕ) := by
    nlinarith
  have hsecond_sq_nonneg :
      0 ≤ (Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) :=
    sq_nonneg _
  calc
    Probability.avg (fun x : Ω => |A x| ^ (4 : ℕ))
        ≤
      (Fintype.card Ω : ℝ) *
        (Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) := hbase
    _ ≤
      (Fintype.card Ω : ℝ) ^ (2 : ℕ) *
        (Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hcard_sq hsecond_sq_nonneg
    _ =
      ((Fintype.card Ω : ℝ) *
        Probability.avg (fun x : Ω => A x ^ (2 : ℕ))) ^ (2 : ℕ) := by
        ring

section
open Probability.FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/--
Fourth-moment bound for the left coordinate of a pair law with uniform left
marginal.
-/
theorem _root_.Probability.FiniteProbabilityMass.leftFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
    [Nonempty X]
    (prob : FiniteProbabilityMass (X × Y)) (A : X → ℝ)
    (hA2 :
      prob.leftSecondMoment A =
        Probability.avg (fun x : X => A x ^ (2 : ℕ)))
    (hA4 :
      prob.leftFourthAbsMoment A =
        Probability.avg (fun x : X => |A x| ^ (4 : ℕ))) :
    prob.leftFourthAbsMoment A
      ≤ ((Fintype.card X : ℝ) * prob.leftSecondMoment A) ^ (2 : ℕ) := by
  rw [hA4, hA2]
  exact uniformFourthAbsMoment_le_card_mul_secondMoment_sq_sq A

/--
Fourth-moment bound for the right coordinate of a pair law with uniform right
marginal.
-/
theorem _root_.Probability.FiniteProbabilityMass.rightFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
    [Nonempty Y]
    (prob : FiniteProbabilityMass (X × Y)) (B : Y → ℝ)
    (hB2 :
      prob.rightSecondMoment B =
        Probability.avg (fun y : Y => B y ^ (2 : ℕ)))
    (hB4 :
      prob.rightFourthAbsMoment B =
        Probability.avg (fun y : Y => |B y| ^ (4 : ℕ))) :
    prob.rightFourthAbsMoment B
      ≤ ((Fintype.card Y : ℝ) * prob.rightSecondMoment B) ^ (2 : ℕ) := by
  rw [hB4, hB2]
  exact uniformFourthAbsMoment_le_card_mul_secondMoment_sq_sq B

/--
Mixed third-moment bound for a pair law whose two one-coordinate marginals are uniform.

This is the form taken by the one-coordinate replacement theorem once the Doob increments are
identified on the active q-ary coordinate.
-/
theorem _root_.Probability.FiniteProbabilityMass.pairMixedThirdMoment_le_of_uniformMarginalFourth
    [Nonempty X] [Nonempty Y]
    (prob : FiniteProbabilityMass (X × Y)) (A : X → ℝ) (B : Y → ℝ)
    {α β K : ℝ}
    (hK_nonneg : 0 ≤ K)
    (hKX : (Fintype.card X : ℝ) ≤ K)
    (hKY : (Fintype.card Y : ℝ) ≤ K)
    (hα_nonneg : 0 ≤ α)
    (hβ_nonneg : 0 ≤ β)
    (hA2 : prob.leftSecondMoment A = α)
    (hB2 : prob.rightSecondMoment B = β)
    (hA2_uniform :
      prob.leftSecondMoment A =
        Probability.avg (fun x : X => A x ^ (2 : ℕ)))
    (hB2_uniform :
      prob.rightSecondMoment B =
        Probability.avg (fun y : Y => B y ^ (2 : ℕ)))
    (hA4_uniform :
      prob.leftFourthAbsMoment A =
        Probability.avg (fun x : X => |A x| ^ (4 : ℕ)))
    (hB4_uniform :
      prob.rightFourthAbsMoment B =
        Probability.avg (fun y : Y => |B y| ^ (4 : ℕ))) :
    prob.pairMixedThirdMoment A B ≤ K * mixedMomentError α β := by
  have hA4_base :
      prob.leftFourthAbsMoment A
        ≤ ((Fintype.card X : ℝ) * prob.leftSecondMoment A) ^ (2 : ℕ) :=
    prob.leftFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
      A hA2_uniform hA4_uniform
  have hB4_base :
      prob.rightFourthAbsMoment B
        ≤ ((Fintype.card Y : ℝ) * prob.rightSecondMoment B) ^ (2 : ℕ) :=
    prob.rightFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
      B hB2_uniform hB4_uniform
  have hA4 :
      prob.leftFourthAbsMoment A ≤ (K * α) ^ (2 : ℕ) := by
    rw [hA2] at hA4_base
    have hscale :
        (Fintype.card X : ℝ) * α ≤ K * α :=
      mul_le_mul_of_nonneg_right hKX hα_nonneg
    have hleft_nonneg : 0 ≤ (Fintype.card X : ℝ) * α :=
      mul_nonneg (Nat.cast_nonneg _) hα_nonneg
    exact hA4_base.trans (pow_le_pow_left₀ hleft_nonneg hscale 2)
  have hB4 :
      prob.rightFourthAbsMoment B ≤ (K * β) ^ (2 : ℕ) := by
    rw [hB2] at hB4_base
    have hscale :
        (Fintype.card Y : ℝ) * β ≤ K * β :=
      mul_le_mul_of_nonneg_right hKY hβ_nonneg
    have hleft_nonneg : 0 ≤ (Fintype.card Y : ℝ) * β :=
      mul_nonneg (Nat.cast_nonneg _) hβ_nonneg
    exact hB4_base.trans (pow_le_pow_left₀ hleft_nonneg hscale 2)
  have hA4sqrt :
      Real.sqrt (prob.leftFourthAbsMoment A) ≤ K * α := by
    simpa [leftFourthAbsMoment] using
      prob.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq
        (fun xy : X × Y => A xy.1) hα_nonneg hK_nonneg
        (by simpa [leftFourthAbsMoment] using hA4)
  have hB4sqrt :
      Real.sqrt (prob.rightFourthAbsMoment B) ≤ K * β := by
    simpa [rightFourthAbsMoment] using
      prob.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq
        (fun xy : X × Y => B xy.2) hβ_nonneg hK_nonneg
        (by simpa [rightFourthAbsMoment] using hB4)
  exact
    prob.pairMixedThirdMoment_le_of_sqrtFourthMomentBounds
      A B hA2 hB2 hA4sqrt hB4sqrt

end

/-- The q-ary one-coordinate correlated-pair law: `x` uniform on `LongCodeValue q` and `y` drawn
from the noise kernel `longCodeCoordKernel ρ x`, i.e. weight `(1/q) * longCodeCoordKernel ρ x y`. -/
def longCodeCoordPairMass
    {q : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    FiniteProbabilityMass (LongCodeValue q × LongCodeValue q) where
  weight xy :=
    (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ xy.1 xy.2
  nonneg xy := by
    exact mul_nonneg (by positivity)
      (longCodeCoordKernel_nonneg (q := q) hρ.1 hρ.2 xy.1 xy.2)
  total := by
    classical
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    calc
      (∑ xy : LongCodeValue q × LongCodeValue q,
          (1 / (q : ℝ)) *
            longCodeCoordKernel (q := q) ρ xy.1 xy.2)
          =
        ∑ x : LongCodeValue q, ∑ y : LongCodeValue q,
          (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ x y := by
          rw [Fintype.sum_prod_type]
    _ =
        ∑ x : LongCodeValue q,
          (1 / (q : ℝ)) *
            ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.mul_sum]
    _ = ∑ _x : LongCodeValue q, (1 / (q : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [sum_longCodeCoordKernel_eq_one (q := q) ρ x]
          ring
    _ = 1 := by
          simp [LongCodeValue, ZMod.card]

/-- The coordinate kernel is doubly stochastic: its column sums are also one, so the right
marginal of the correlated pair is uniform. -/
theorem sum_longCodeCoordKernel_left_eq_one
    {q : ℕ} [NeZero q] (ρ : ℝ) (y : LongCodeValue q) :
    ∑ x : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y = 1 := by
  have hsym :
      ∀ x : LongCodeValue q,
        longCodeCoordKernel (q := q) ρ x y =
          longCodeCoordKernel (q := q) ρ y x := by
    intro x
    by_cases hxy : x = y
    · have hyx : y = x := hxy.symm
      unfold longCodeCoordKernel
      rw [ite_eq_left hyx, ite_eq_left hxy]
    · have hyx : y ≠ x := fun h => hxy h.symm
      unfold longCodeCoordKernel
      rw [ite_eq_right hyx, ite_eq_right hxy]
  calc
    ∑ x : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y
        = ∑ x : LongCodeValue q, longCodeCoordKernel (q := q) ρ y x := by
        exact Finset.sum_congr rfl fun x _hx => hsym x
    _ = 1 := sum_longCodeCoordKernel_eq_one (q := q) ρ y

/-- The left marginal of the one-coordinate correlated pair is uniform. -/
theorem longCodeCoordPairMass_leftAvg_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).leftAvg A = Probability.avg A := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  unfold FiniteProbabilityMass.leftAvg FiniteProbabilityMass.avg Probability.avg
  calc
    (∑ xy : LongCodeValue q × LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ xy.1 xy.2 * A xy.1)
        =
      ∑ x : LongCodeValue q, ∑ y : LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ x y * A x := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ x : LongCodeValue q,
        ((1 / (q : ℝ)) * A x) *
          ∑ y : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ = ∑ x : LongCodeValue q, (1 / (q : ℝ)) * A x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [sum_longCodeCoordKernel_eq_one (q := q) ρ x]
        ring
    _ = (1 / (q : ℝ)) * ∑ x : LongCodeValue q, A x := by
        rw [Finset.mul_sum]
    _ = (∑ x : LongCodeValue q, A x) / (Fintype.card (LongCodeValue q) : ℝ) := by
        simp [LongCodeValue, ZMod.card]
        field_simp [hq_ne]

/-- The right marginal of the one-coordinate correlated pair is uniform. -/
theorem longCodeCoordPairMass_rightAvg_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).rightAvg B = Probability.avg B := by
  classical
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  unfold FiniteProbabilityMass.rightAvg FiniteProbabilityMass.avg Probability.avg
  calc
    (∑ xy : LongCodeValue q × LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ xy.1 xy.2 * B xy.2)
        =
      ∑ y : LongCodeValue q, ∑ x : LongCodeValue q,
        (1 / (q : ℝ)) * longCodeCoordKernel (q := q) ρ x y * B y := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
    _ =
      ∑ y : LongCodeValue q,
        ((1 / (q : ℝ)) * B y) *
          ∑ x : LongCodeValue q, longCodeCoordKernel (q := q) ρ x y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        ring
    _ = ∑ y : LongCodeValue q, (1 / (q : ℝ)) * B y := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        rw [sum_longCodeCoordKernel_left_eq_one (q := q) ρ y]
        ring
    _ = (1 / (q : ℝ)) * ∑ y : LongCodeValue q, B y := by
        rw [Finset.mul_sum]
    _ = (∑ y : LongCodeValue q, B y) / (Fintype.card (LongCodeValue q) : ℝ) := by
        simp [LongCodeValue, ZMod.card]
        field_simp [hq_ne]

/-- Left second moments under the coordinate pair law are uniform. -/
theorem longCodeCoordPairMass_leftSecondMoment_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A =
      Probability.avg (fun x : LongCodeValue q => A x ^ (2 : ℕ)) := by
  simpa [FiniteProbabilityMass.leftSecondMoment, FiniteProbabilityMass.leftAvg,
    FiniteProbabilityMass.secondMoment] using
    longCodeCoordPairMass_leftAvg_eq_uniform
      (q := q) (ρ := ρ) hρ (fun x : LongCodeValue q => A x ^ (2 : ℕ))

/-- Right second moments under the coordinate pair law are uniform. -/
theorem longCodeCoordPairMass_rightSecondMoment_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B =
      Probability.avg (fun y : LongCodeValue q => B y ^ (2 : ℕ)) := by
  simpa [FiniteProbabilityMass.rightSecondMoment, FiniteProbabilityMass.rightAvg,
    FiniteProbabilityMass.secondMoment] using
    longCodeCoordPairMass_rightAvg_eq_uniform
      (q := q) (ρ := ρ) hρ (fun y : LongCodeValue q => B y ^ (2 : ℕ))

/-- Left fourth absolute moments under the coordinate pair law are uniform. -/
theorem longCodeCoordPairMass_leftFourthAbsMoment_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).leftFourthAbsMoment A =
      Probability.avg (fun x : LongCodeValue q => |A x| ^ (4 : ℕ)) := by
  simpa [FiniteProbabilityMass.leftFourthAbsMoment, FiniteProbabilityMass.leftAvg,
    FiniteProbabilityMass.fourthAbsMoment] using
    longCodeCoordPairMass_leftAvg_eq_uniform
      (q := q) (ρ := ρ) hρ (fun x : LongCodeValue q => |A x| ^ (4 : ℕ))

/-- Right fourth absolute moments under the coordinate pair law are uniform. -/
theorem longCodeCoordPairMass_rightFourthAbsMoment_eq_uniform
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeValue q → ℝ) :
    (longCodeCoordPairMass (q := q) ρ hρ).rightFourthAbsMoment B =
      Probability.avg (fun y : LongCodeValue q => |B y| ^ (4 : ℕ)) := by
  simpa [FiniteProbabilityMass.rightFourthAbsMoment, FiniteProbabilityMass.rightAvg,
    FiniteProbabilityMass.fourthAbsMoment] using
    longCodeCoordPairMass_rightAvg_eq_uniform
      (q := q) (ρ := ρ) hρ (fun y : LongCodeValue q => |B y| ^ (4 : ℕ))

/--
Fourth-moment hypotheses for q-ary one-coordinate Doob increments under the
correlated coordinate law.
-/
theorem longCodeCoordPairMass_fourthMomentBounds
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A B : LongCodeValue q → ℝ)
    {α β : ℝ}
    (hA2 : (longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A = α)
    (hB2 : (longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B = β) :
    (longCodeCoordPairMass (q := q) ρ hρ).leftFourthAbsMoment A
        ≤ ((q : ℝ) * α) ^ (2 : ℕ) ∧
      (longCodeCoordPairMass (q := q) ρ hρ).rightFourthAbsMoment B
        ≤ ((q : ℝ) * β) ^ (2 : ℕ) := by
  let prob := longCodeCoordPairMass (q := q) ρ hρ
  have hleft :=
    prob.leftFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
      A
      (longCodeCoordPairMass_leftSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A)
      (longCodeCoordPairMass_leftFourthAbsMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A)
  have hright :=
    prob.rightFourthAbsMoment_le_card_mul_secondMoment_sq_sq_of_uniformMarginal
      B
      (longCodeCoordPairMass_rightSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B)
      (longCodeCoordPairMass_rightFourthAbsMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B)
  constructor
  · simpa [prob, hA2, LongCodeValue, ZMod.card] using hleft
  · simpa [prob, hB2, LongCodeValue, ZMod.card] using hright

/--
Mixed third-moment hypothesis for q-ary one-coordinate Doob increments under
the correlated coordinate law.
-/
theorem longCodeCoordPairMass_pairMixedThirdMoment_le
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A B : LongCodeValue q → ℝ)
    {α β : ℝ}
    (hα_nonneg : 0 ≤ α)
    (hβ_nonneg : 0 ≤ β)
    (hA2 : (longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A = α)
    (hB2 : (longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B = β) :
    (longCodeCoordPairMass (q := q) ρ hρ).pairMixedThirdMoment A B
      ≤ (q : ℝ) * mixedMomentError α β := by
  let prob := longCodeCoordPairMass (q := q) ρ hρ
  have hq_nonneg : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hcard_le_q :
      (Fintype.card (LongCodeValue q) : ℝ) ≤ (q : ℝ) := by
    simp [LongCodeValue, ZMod.card]
  exact
    prob.pairMixedThirdMoment_le_of_uniformMarginalFourth
      A B hq_nonneg hcard_le_q hcard_le_q hα_nonneg hβ_nonneg
      hA2 hB2
      (longCodeCoordPairMass_leftSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A)
      (longCodeCoordPairMass_rightSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B)
      (longCodeCoordPairMass_leftFourthAbsMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A)
      (longCodeCoordPairMass_rightFourthAbsMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B)

end

end
end UniqueGames
