import Probability.FiniteMass.Basic
import UniqueGames.LongCode.Averaging
import UniqueGames.LongCode.Variance

/-!
# The correlated long-code pair as a finite probability law

For `X` uniform on the long-code cube and `Y` sampled from the product `ρ`-noise kernel, this
file defines the joint law of `(X, Y)` as a `FiniteProbabilityMass` and proves its marginal,
moment and expectation identities. These are used by the one-coordinate replacement and
tensorization arguments.
-/

namespace UniqueGames
section
open Probability

open scoped BigOperators

noncomputable section

/-- Symmetry of the one-coordinate q-ary noise kernel. -/
theorem longCodeCoordKernel_comm
    {q : ℕ} [NeZero q] (ρ : ℝ) (x y : LongCodeValue q) :
    longCodeCoordKernel (q := q) ρ x y =
      longCodeCoordKernel (q := q) ρ y x := by
  unfold longCodeCoordKernel
  by_cases hxy : x = y
  · have hyx : y = x := hxy.symm
    rw [ite_eq_left hyx, ite_eq_left hxy]
  · have hyx : x ≠ y := by
      exact hxy
    have h_yx : y ≠ x := by
      intro h
      exact hxy h.symm
    rw [ite_eq_right h_yx, ite_eq_right hyx]

/-- Symmetry of the product q-ary noise kernel. -/
theorem longCodeKernel_comm
    {q R : ℕ} [NeZero q] (ρ : ℝ)
    (x y : LongCodePoint q R) :
    longCodeKernel (q := q) (R := R) ρ x y =
      longCodeKernel (q := q) (R := R) ρ y x := by
  unfold longCodeKernel
  refine Finset.prod_congr rfl ?_
  intro i _hi
  exact longCodeCoordKernel_comm ρ (x i) (y i)

/-- The product q-ary noise kernel is also column-stochastic. -/
theorem sum_longCodeKernel_left_eq_one
    {q R : ℕ} [NeZero q] (ρ : ℝ) (y : LongCodePoint q R) :
    ∑ x : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y = 1 := by
  calc
    ∑ x : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ x y
        =
      ∑ x : LongCodePoint q R, longCodeKernel (q := q) (R := R) ρ y x := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [longCodeKernel_comm]
    _ = 1 := sum_longCodeKernel_eq_one (q := q) (R := R) ρ y

/--
Joint law of a uniform long-code point and its `ρ`-correlated noisy copy.
-/
def longCodeNoisePairMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    FiniteProbabilityMass (LongCodePoint q R × LongCodePoint q R) where
  weight xy :=
    (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
      longCodeKernel (q := q) (R := R) ρ xy.1 xy.2
  nonneg := by
    intro xy
    exact mul_nonneg
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (longCodeKernel_nonneg_of_unitInterval
        (q := q) (R := R) hρ xy.1 xy.2)
  total := by
    classical
    let N : ℝ := Fintype.card (LongCodePoint q R)
    have hN_ne : N ≠ 0 := by
      dsimp [N]
      exact_mod_cast (Fintype.card_ne_zero :
        Fintype.card (LongCodePoint q R) ≠ 0)
    calc
      ∑ xy : LongCodePoint q R × LongCodePoint q R,
          (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
            longCodeKernel (q := q) (R := R) ρ xy.1 xy.2
          =
        ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
          (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
            longCodeKernel (q := q) (R := R) ρ x y := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ x : LongCodePoint q R,
          (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
            (∑ y : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y) := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.mul_sum]
      _ =
        ∑ _x : LongCodePoint q R,
          (1 / (Fintype.card (LongCodePoint q R) : ℝ)) := by
          simp [sum_longCodeKernel_eq_one]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [nsmul_eq_mul]
          change N * (1 / N) = 1
          field_simp [hN_ne]

/--
Expectation under the correlated pair law is the uniform outer average followed
by the noise kernel.
-/
theorem longCodeNoisePairMass_avg_eq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (H : LongCodePoint q R × LongCodePoint q R → ℝ) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg H =
      Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * H (x, y)) := by
  classical
  unfold FiniteProbabilityMass.avg Probability.avg
  let N : ℝ := Fintype.card (LongCodePoint q R)
  calc
    ∑ xy : LongCodePoint q R × LongCodePoint q R,
        (longCodeNoisePairMass (q := q) (R := R) ρ hρ).weight xy * H xy
        =
      ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
        ((1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
          longCodeKernel (q := q) (R := R) ρ x y) * H (x, y) := by
        rw [Fintype.sum_prod_type]
        rfl
    _ =
      ∑ x : LongCodePoint q R,
        (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
          (∑ y : LongCodePoint q R,
            longCodeKernel (q := q) (R := R) ρ x y * H (x, y)) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ =
      (1 / (Fintype.card (LongCodePoint q R) : ℝ)) *
        (∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * H (x, y)) := by
        rw [Finset.mul_sum]
    _ =
      (∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * H (x, y)) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
        ring

/-- The left marginal of the correlated pair law is uniform. -/
theorem longCodeNoisePairMass_leftAvg_eq_mean
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).leftAvg A =
      longCodeMean A := by
  rw [FiniteProbabilityMass.leftAvg, longCodeNoisePairMass_avg_eq]
  unfold longCodeMean
  apply avg_congr
  intro x
  calc
    ∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y * A x
        =
      (∑ y : LongCodePoint q R,
        longCodeKernel (q := q) (R := R) ρ x y) * A x := by
        rw [Finset.sum_mul]
    _ = A x := by
        rw [sum_longCodeKernel_eq_one]
        ring

/-- The right marginal of the correlated pair law is uniform. -/
theorem longCodeNoisePairMass_rightAvg_eq_mean
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).rightAvg B =
      longCodeMean B := by
  rw [FiniteProbabilityMass.rightAvg, longCodeNoisePairMass_avg_eq]
  unfold longCodeMean Probability.avg
  calc
    (∑ x : LongCodePoint q R,
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * B y) /
        (Fintype.card (LongCodePoint q R) : ℝ)
        =
      (∑ y : LongCodePoint q R,
        ∑ x : LongCodePoint q R,
          longCodeKernel (q := q) (R := R) ρ x y * B y) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
        rw [Finset.sum_comm]
    _ =
      (∑ y : LongCodePoint q R, B y) /
        (Fintype.card (LongCodePoint q R) : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro y _hy
        calc
          ∑ x : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y * B y
              =
            (∑ x : LongCodePoint q R,
              longCodeKernel (q := q) (R := R) ρ x y) * B y := by
              rw [Finset.sum_mul]
          _ = B y := by
              rw [sum_longCodeKernel_left_eq_one]
              ring

/-- Left second moments under the pair law are uniform cube second moments. -/
theorem longCodeNoisePairMass_leftSecondMoment_eq_mean_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).leftSecondMoment A =
      longCodeMean (fun x : LongCodePoint q R => A x ^ (2 : ℕ)) := by
  exact longCodeNoisePairMass_leftAvg_eq_mean
    (q := q) (R := R) hρ (fun x : LongCodePoint q R => A x ^ (2 : ℕ))

/-- Right second moments under the pair law are uniform cube second moments. -/
theorem longCodeNoisePairMass_rightSecondMoment_eq_mean_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).rightSecondMoment B =
      longCodeMean (fun y : LongCodePoint q R => B y ^ (2 : ℕ)) := by
  exact longCodeNoisePairMass_rightAvg_eq_mean
    (q := q) (R := R) hρ (fun y : LongCodePoint q R => B y ^ (2 : ℕ))

/-- Left fourth absolute moments under the pair law are uniform cube fourth moments. -/
theorem longCodeNoisePairMass_leftFourthAbsMoment_eq_mean
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).leftFourthAbsMoment A =
      longCodeMean (fun x : LongCodePoint q R => |A x| ^ (4 : ℕ)) := by
  exact longCodeNoisePairMass_leftAvg_eq_mean
    (q := q) (R := R) hρ (fun x : LongCodePoint q R => |A x| ^ (4 : ℕ))

/-- Right fourth absolute moments under the pair law are uniform cube fourth moments. -/
theorem longCodeNoisePairMass_rightFourthAbsMoment_eq_mean
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (B : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).rightFourthAbsMoment B =
      longCodeMean (fun y : LongCodePoint q R => |B y| ^ (4 : ℕ)) := by
  exact longCodeNoisePairMass_rightAvg_eq_mean
    (q := q) (R := R) hρ (fun y : LongCodePoint q R => |B y| ^ (4 : ℕ))

/--
The pair-mass expectation of a product is the usual noisy long-code inner
product.
-/
theorem longCodeNoisePairMass_avg_mul_eq_inner_noise
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R => F xy.1 * G xy.2)
      =
    longCodeInner (q := q) (R := R) F
      (longCodeNoise (q := q) (R := R) ρ G) := by
  rw [longCodeNoisePairMass_avg_eq]
  unfold longCodeInner longCodeNoise
  apply avg_congr
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _hy
  ring

/-- The pair product average is the usual noisy long-code inner product. -/
theorem longCodeNoisePairMass_pairProductAvg_eq_inner_noise
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (F G : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).pairProductAvg F G =
      longCodeInner (q := q) (R := R) F
        (longCodeNoise (q := q) (R := R) ρ G) := by
  exact longCodeNoisePairMass_avg_mul_eq_inner_noise
    (q := q) (R := R) hρ F G

end

end
end UniqueGames
