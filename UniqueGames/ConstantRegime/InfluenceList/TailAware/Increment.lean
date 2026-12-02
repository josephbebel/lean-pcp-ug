import UniqueGames.InfluenceList.Replacement.Algebra
import UniqueGames.InfluenceList.Replacement.Tensorization
import Probability.FiniteMass.Basic

/-!
# Tail-aware Doob increment estimates

The dimension-free replacement for the false `L²/L¹` variance-profile route is
not a stronger profile inequality.  It is a tail-aware estimate: split each
Doob increment into a bounded-degree piece and a high-degree tail, use
hypercontractive fourth-moment control only on the bounded-degree piece, and
absorb the tails through their total `L²` budget.

This file contains the finite scalar summation theorem for the tail-aware
Doob route.  The Fourier/Doob files can instantiate the scalars as

* `a_i = E[L_i^2]`, `b_i = E[M_i^2]` for the low-degree pieces;
* `h_i = E[H_i^2]`, `n_i = E[N_i^2]` for the high-degree tails.

The theorem deliberately keeps the low-degree and tail budgets visible, since
that is the structural point missing from the obsolete variance-profile API.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

/--
The scalar mixed-moment scale for one tail-aware Doob increment.

The first term is the low-low contribution controlled by the fourth-moment
bound.  The second and third terms are the low-tail and pure-tail contributions
from the bounded-increment expansion.
-/
def tailAwareDoobMixedScale (K a b h n : ℝ) : ℝ :=
  2 * K * mixedMomentError a b +
    2 * K * (a * Real.sqrt n + b * Real.sqrt h) +
    2 * (h + n)

/-- A convenient explicit constant for the tail-aware finite summation bound. -/
def tailAwareDoobConstant (K : ℝ) : ℝ :=
  12 * K + 2

section
open Probability.FiniteProbabilityMass

theorem _root_.Probability.FiniteProbabilityMass.avg_abs_sq_eq_secondMoment
    {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ)) = P.secondMoment f := by
  unfold Probability.FiniteProbabilityMass.avg secondMoment
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  simp [sq_abs]

theorem _root_.Probability.FiniteProbabilityMass.avg_const_mul_left
    {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => c * f ω) = c * P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

/--
Weighted Cauchy-Schwarz in the form used for the tail-aware Doob split:
`E[|f|² |g|] ≤ sqrt(E|f|⁴) sqrt(E[g²])`.
-/
theorem _root_.Probability.FiniteProbabilityMass.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond
    {Ω : Type*} [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    P.avg (fun ω : Ω => |f ω| ^ (2 : ℕ) * |g ω|)
      ≤ Real.sqrt (P.fourthAbsMoment f) *
        Real.sqrt (P.secondMoment g) := by
  have hcs :=
    P.avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun ω : Ω => f ω ^ (2 : ℕ)) (fun ω : Ω => |g ω|)
  have hf4 :
      P.secondMoment (fun ω : Ω => f ω ^ (2 : ℕ))
        = P.fourthAbsMoment f := by
    unfold secondMoment fourthAbsMoment Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    change
      P.weight ω * ((f ω ^ (2 : ℕ)) ^ (2 : ℕ))
        = P.weight ω * |f ω| ^ (4 : ℕ)
    rw [← sq_abs (f ω)]
    ring
  have hg2 :
      P.secondMoment (fun ω : Ω => |g ω|) = P.secondMoment g := by
    unfold secondMoment Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    simp [sq_abs]
  simpa [sq_abs, hf4, hg2] using hcs

end

/--
Pointwise expansion behind the tail-aware split.

If `A = L + H`, `B = M + N`, and the full increments are bounded by one, then
the mixed cubic expression for `(A,B)` is controlled by low-low, low-tail, and
tail-square pieces.
-/
theorem tailAwareDoobPointwiseMixed_le
    {A B L M H N : ℝ}
    (hA : A = L + H) (hB : B = M + N)
    (hA_bound : |A| ≤ 1) (hB_bound : |B| ≤ 1) :
    |A| ^ (2 : ℕ) * |B| + |A| * |B| ^ (2 : ℕ)
      ≤
    2 * (|L| ^ (2 : ℕ) * |M| + |L| * |M| ^ (2 : ℕ)) +
      2 * (|L| ^ (2 : ℕ) * |N| + |H| * |M| ^ (2 : ℕ)) +
      2 * (|H| ^ (2 : ℕ) + |N| ^ (2 : ℕ)) := by
  have hA_abs : |A| ≤ |L| + |H| := by
    calc
      |A| = |L + H| := by rw [hA]
      _ ≤ |L| + |H| := abs_add_le L H
  have hB_abs : |B| ≤ |M| + |N| := by
    calc
      |B| = |M + N| := by rw [hB]
      _ ≤ |M| + |N| := abs_add_le M N
  have hA_sq :
      |A| ^ (2 : ℕ) ≤ 2 * |L| ^ (2 : ℕ) + 2 * |H| ^ (2 : ℕ) := by
    nlinarith [abs_nonneg A, abs_nonneg L, abs_nonneg H, hA_abs,
      sq_nonneg (|A| - (|L| + |H|)), sq_nonneg (|L| - |H|)]
  have hB_sq :
      |B| ^ (2 : ℕ) ≤ 2 * |M| ^ (2 : ℕ) + 2 * |N| ^ (2 : ℕ) := by
    nlinarith [abs_nonneg B, abs_nonneg M, abs_nonneg N, hB_abs,
      sq_nonneg (|B| - (|M| + |N|)), sq_nonneg (|M| - |N|)]
  have hterm_left :
      |A| ^ (2 : ℕ) * |B|
        ≤
      2 * |L| ^ (2 : ℕ) * |M| +
        2 * |L| ^ (2 : ℕ) * |N| +
        2 * |H| ^ (2 : ℕ) := by
    calc
      |A| ^ (2 : ℕ) * |B|
          ≤ (2 * |L| ^ (2 : ℕ) + 2 * |H| ^ (2 : ℕ)) * |B| :=
            mul_le_mul_of_nonneg_right hA_sq (abs_nonneg B)
      _ = 2 * |L| ^ (2 : ℕ) * |B| +
            2 * |H| ^ (2 : ℕ) * |B| := by ring
      _ ≤ 2 * |L| ^ (2 : ℕ) * (|M| + |N|) +
            2 * |H| ^ (2 : ℕ) * 1 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hB_abs
                (by nlinarith [sq_nonneg (|L|)]))
              (mul_le_mul_of_nonneg_left hB_bound
                (by nlinarith [sq_nonneg (|H|)]))
      _ = 2 * |L| ^ (2 : ℕ) * |M| +
            2 * |L| ^ (2 : ℕ) * |N| +
            2 * |H| ^ (2 : ℕ) := by ring
  have hterm_right :
      |A| * |B| ^ (2 : ℕ)
        ≤
      2 * |L| * |M| ^ (2 : ℕ) +
        2 * |H| * |M| ^ (2 : ℕ) +
        2 * |N| ^ (2 : ℕ) := by
    calc
      |A| * |B| ^ (2 : ℕ)
          ≤ |A| * (2 * |M| ^ (2 : ℕ) + 2 * |N| ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hB_sq (abs_nonneg A)
      _ = |A| * (2 * |M| ^ (2 : ℕ)) +
            |A| * (2 * |N| ^ (2 : ℕ)) := by ring
      _ ≤ (|L| + |H|) * (2 * |M| ^ (2 : ℕ)) +
            1 * (2 * |N| ^ (2 : ℕ)) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hA_abs
                (by nlinarith [sq_nonneg (|M|)]))
              (mul_le_mul_of_nonneg_right hA_bound
                (by nlinarith [sq_nonneg (|N|)]))
      _ = 2 * |L| * |M| ^ (2 : ℕ) +
            2 * |H| * |M| ^ (2 : ℕ) +
            2 * |N| ^ (2 : ℕ) := by ring
  nlinarith

/--
One finite coordinate of the tail-aware Doob split.  The fields are named
scalars, not repeated inline moment expressions, so downstream theorem
statements stay small.
-/
structure TailAwareFiniteIncrement
    (Ω : Type*) [Fintype Ω] (P : FiniteProbabilityMass Ω) (K : ℝ) where
  A : Ω → ℝ
  B : Ω → ℝ
  L : Ω → ℝ
  M : Ω → ℝ
  H : Ω → ℝ
  N : Ω → ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  n : ℝ
  K_nonneg : 0 ≤ K
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  h_nonneg : 0 ≤ h
  n_nonneg : 0 ≤ n
  A_eq : ∀ ω : Ω, A ω = L ω + H ω
  B_eq : ∀ ω : Ω, B ω = M ω + N ω
  A_abs_le_one : ∀ ω : Ω, |A ω| ≤ 1
  B_abs_le_one : ∀ ω : Ω, |B ω| ≤ 1
  L_second : P.secondMoment L = a
  M_second : P.secondMoment M = b
  H_second : P.secondMoment H = h
  N_second : P.secondMoment N = n
  L_fourth : Real.sqrt (P.fourthAbsMoment L) ≤ K * a
  M_fourth : Real.sqrt (P.fourthAbsMoment M) ≤ K * b

namespace TailAwareFiniteIncrement

variable {Ω : Type*} [Fintype Ω]
variable {P : FiniteProbabilityMass Ω} {K : ℝ}

/--
The one-coordinate mixed third moment of the full increments is bounded by the
tail-aware scalar scale.
-/
theorem mixedThirdMoment_le (S : TailAwareFiniteIncrement Ω P K) :
    P.mixedThirdMoment S.A S.B
      ≤ tailAwareDoobMixedScale K S.a S.b S.h S.n := by
  have hpoint :
      ∀ ω : Ω,
        |S.A ω| ^ (2 : ℕ) * |S.B ω| +
            |S.A ω| * |S.B ω| ^ (2 : ℕ)
          ≤
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)) := by
    intro ω
    exact tailAwareDoobPointwiseMixed_le
      (S.A_eq ω) (S.B_eq ω) (S.A_abs_le_one ω) (S.B_abs_le_one ω)
  have havg_point :
      P.mixedThirdMoment S.A S.B
        ≤
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ))) :=
    P.avg_le_of_pointwise hpoint
  have hlow :
      P.mixedThirdMoment S.L S.M ≤ K * mixedMomentError S.a S.b :=
    P.mixedThirdMoment_le_of_sqrtFourthMomentBounds
      S.L S.M S.L_second S.M_second S.L_fourth S.M_fourth
  have hLN_raw :
      P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|)
        ≤ Real.sqrt (P.fourthAbsMoment S.L) *
          Real.sqrt (P.secondMoment S.N) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond S.L S.N
  have hLN :
      P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|)
        ≤ K * S.a * Real.sqrt S.n := by
    rw [S.N_second] at hLN_raw
    exact le_trans hLN_raw
      (mul_le_mul_of_nonneg_right S.L_fourth (Real.sqrt_nonneg S.n))
  have hHM_raw :
      P.avg (fun ω : Ω => |S.M ω| ^ (2 : ℕ) * |S.H ω|)
        ≤ Real.sqrt (P.fourthAbsMoment S.M) *
          Real.sqrt (P.secondMoment S.H) :=
    P.avg_abs_sq_mul_abs_le_sqrtFourth_mul_sqrtSecond S.M S.H
  have hHM :
      P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))
        ≤ K * S.b * Real.sqrt S.h := by
    have hcomm :
        P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))
          =
        P.avg (fun ω : Ω => |S.M ω| ^ (2 : ℕ) * |S.H ω|) := by
      unfold FiniteProbabilityMass.avg
      refine Finset.sum_congr rfl ?_
      intro ω _hω
      ring
    rw [hcomm]
    rw [S.H_second] at hHM_raw
    exact le_trans hHM_raw
      (mul_le_mul_of_nonneg_right S.M_fourth (Real.sqrt_nonneg S.h))
  have hH2 :
      P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) = S.h := by
    rw [P.avg_abs_sq_eq_secondMoment S.H, S.H_second]
  have hN2 :
      P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ)) = S.n := by
    rw [P.avg_abs_sq_eq_secondMoment S.N, S.N_second]
  have hsplit :
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)))
        =
      2 * P.mixedThirdMoment S.L S.M +
        2 * (P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
          P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))) +
        2 * (S.h + S.n) := by
    let low : Ω → ℝ :=
      fun ω => |S.L ω| ^ (2 : ℕ) * |S.M ω| +
        |S.L ω| * |S.M ω| ^ (2 : ℕ)
    let cross : Ω → ℝ :=
      fun ω => |S.L ω| ^ (2 : ℕ) * |S.N ω| +
        |S.H ω| * |S.M ω| ^ (2 : ℕ)
    let tails : Ω → ℝ :=
      fun ω => |S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)
    have hfun :
        (fun ω : Ω =>
          2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
              |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
            2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
              |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
            2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ)))
          =
        fun ω : Ω => 2 * low ω + (2 * cross ω + 2 * tails ω) := by
      funext ω
      simp [low, cross, tails]
      ring
    have hcross_avg :
        P.avg cross =
          P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
            P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ)) := by
      simp [cross, P.avg_add]
    have hlow_avg : P.avg low = P.mixedThirdMoment S.L S.M := by
      rfl
    have htail_avg : P.avg tails = S.h + S.n := by
      rw [show P.avg tails =
          P.avg (fun ω : Ω => |S.H ω| ^ (2 : ℕ)) +
            P.avg (fun ω : Ω => |S.N ω| ^ (2 : ℕ)) by
        simp [tails, P.avg_add]]
      rw [hH2, hN2]
    rw [hfun, P.avg_add, P.avg_add]
    rw [P.avg_const_mul_left, P.avg_const_mul_left, P.avg_const_mul_left]
    rw [hlow_avg, hcross_avg, htail_avg]
    ring
  calc
    P.mixedThirdMoment S.A S.B
        ≤
      P.avg (fun ω : Ω =>
        2 * (|S.L ω| ^ (2 : ℕ) * |S.M ω| +
            |S.L ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.L ω| ^ (2 : ℕ) * |S.N ω| +
            |S.H ω| * |S.M ω| ^ (2 : ℕ)) +
          2 * (|S.H ω| ^ (2 : ℕ) + |S.N ω| ^ (2 : ℕ))) :=
          havg_point
    _ = 2 * P.mixedThirdMoment S.L S.M +
        2 * (P.avg (fun ω : Ω => |S.L ω| ^ (2 : ℕ) * |S.N ω|) +
          P.avg (fun ω : Ω => |S.H ω| * |S.M ω| ^ (2 : ℕ))) +
        2 * (S.h + S.n) := hsplit
    _ ≤ tailAwareDoobMixedScale K S.a S.b S.h S.n := by
          unfold tailAwareDoobMixedScale
          nlinarith

end TailAwareFiniteIncrement

theorem mixedMomentError_le_two_commonInfluenceStepError
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedMomentError a b ≤
      2 * (Real.sqrt (min a b) * (a + b)) := by
  exact mixedMomentError_le_two_commonInfluenceError ha hb

/--
Summed low-degree mixed moments are `sqrt τ`-small under no common low-degree
influence and unit variance budgets.
-/
theorem sum_mixedMomentError_le_four_sqrt_of_noCommon
    (m : ℕ) (a b : ℕ → ℝ) {τ : ℝ}
    (ha_nonneg : ∀ k, k < m → 0 ≤ a k)
    (hb_nonneg : ∀ k, k < m → 0 ≤ b k)
    (hmin : ∀ k, k < m → min (a k) (b k) ≤ τ)
    (hasum : (Finset.range m).sum (fun k => a k) ≤ 1)
    (hbsum : (Finset.range m).sum (fun k => b k) ≤ 1) :
    (Finset.range m).sum (fun k => mixedMomentError (a k) (b k))
      ≤ 4 * Real.sqrt τ := by
  have hpoint :
      ∀ k ∈ Finset.range m,
        mixedMomentError (a k) (b k)
          ≤ 2 * commonInfluenceStepError a b k := by
    intro k hk
    have hklt : k < m := by simpa using hk
    exact mixedMomentError_le_two_commonInfluenceStepError
      (ha_nonneg k hklt) (hb_nonneg k hklt)
  have hsum_point :
      (Finset.range m).sum (fun k => mixedMomentError (a k) (b k))
        ≤
      (Finset.range m).sum (fun k => 2 * commonInfluenceStepError a b k) :=
    Finset.sum_le_sum hpoint
  have hcommon :
      (Finset.range m).sum (fun k => commonInfluenceStepError a b k)
        ≤ 2 * 1 * Real.sqrt τ :=
    sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt
      m a b ha_nonneg hb_nonneg hmin hasum hbsum
  calc
    (Finset.range m).sum (fun k => mixedMomentError (a k) (b k))
        ≤
      (Finset.range m).sum (fun k => 2 * commonInfluenceStepError a b k) :=
        hsum_point
    _ = 2 * (Finset.range m).sum (fun k => commonInfluenceStepError a b k) := by
          rw [Finset.mul_sum]
    _ ≤ 2 * (2 * 1 * Real.sqrt τ) :=
          mul_le_mul_of_nonneg_left hcommon (by norm_num)
    _ = 4 * Real.sqrt τ := by ring

/--
If a nonnegative weight profile has total mass at most one, then its square
profile also has total mass at most one.
-/
theorem sum_sq_le_one_of_nonneg_sum_le_one
    (m : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ k, k < m → 0 ≤ w k)
    (hwsum : (Finset.range m).sum (fun k => w k) ≤ 1) :
    (Finset.range m).sum (fun k => w k ^ (2 : ℕ)) ≤ 1 := by
  have hpoint :
      ∀ k ∈ Finset.range m, w k ^ (2 : ℕ) ≤ w k := by
    intro k hk
    have hklt : k < m := by simpa using hk
    have hw_le_sum :
        w k ≤ (Finset.range m).sum (fun j => w j) :=
      Finset.single_le_sum
        (fun j hj => hw_nonneg j (by simpa using hj)) hk
    have hw_le_one : w k ≤ 1 := by linarith
    have hw0 : 0 ≤ w k := hw_nonneg k hklt
    nlinarith
  calc
    (Finset.range m).sum (fun k => w k ^ (2 : ℕ))
        ≤ (Finset.range m).sum (fun k => w k) :=
          Finset.sum_le_sum hpoint
    _ ≤ 1 := hwsum

/--
Cauchy-Schwarz tail summation: a unit-mass variance profile paired with a tail
profile is controlled by the square root of the total tail budget.
-/
theorem sum_mul_sqrt_tail_le_sqrt_tailBudget
    (m : ℕ) (w tail : ℕ → ℝ) {Rtail : ℝ}
    (hw_nonneg : ∀ k, k < m → 0 ≤ w k)
    (htail_nonneg : ∀ k, k < m → 0 ≤ tail k)
    (hwsum : (Finset.range m).sum (fun k => w k) ≤ 1)
    (htailsum : (Finset.range m).sum (fun k => tail k) ≤ Rtail) :
    (Finset.range m).sum (fun k => w k * Real.sqrt (tail k))
      ≤ Real.sqrt Rtail := by
  have htail_sq :
      (Finset.range m).sum (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ))
        =
      (Finset.range m).sum (fun k => tail k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    exact Real.sq_sqrt (htail_nonneg k (by simpa using hk))
  have hcs :
      (Finset.range m).sum (fun k => w k * Real.sqrt (tail k))
        ≤
      Real.sqrt ((Finset.range m).sum (fun k => w k ^ (2 : ℕ))) *
        Real.sqrt
          ((Finset.range m).sum (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ))) :=
    Real.sum_mul_le_sqrt_mul_sqrt
      (s := Finset.range m) (f := w) (g := fun k => Real.sqrt (tail k))
  have hw_sq :
      (Finset.range m).sum (fun k => w k ^ (2 : ℕ)) ≤ 1 :=
    sum_sq_le_one_of_nonneg_sum_le_one m w hw_nonneg hwsum
  have hw_sqrt :
      Real.sqrt ((Finset.range m).sum (fun k => w k ^ (2 : ℕ))) ≤ 1 := by
    refine (Real.sqrt_le_iff).2 ?_
    exact ⟨by norm_num, by simpa using hw_sq⟩
  have htail_sqrt :
      Real.sqrt ((Finset.range m).sum (fun k => tail k)) ≤ Real.sqrt Rtail :=
    Real.sqrt_le_sqrt htailsum
  have hprod :
      Real.sqrt ((Finset.range m).sum (fun k => w k ^ (2 : ℕ))) *
          Real.sqrt
            ((Finset.range m).sum
              (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ)))
        ≤ Real.sqrt Rtail := by
    rw [htail_sq]
    calc
      Real.sqrt ((Finset.range m).sum (fun k => w k ^ (2 : ℕ))) *
          Real.sqrt ((Finset.range m).sum (fun k => tail k))
          ≤ 1 * Real.sqrt Rtail :=
            mul_le_mul hw_sqrt htail_sqrt (Real.sqrt_nonneg _) (by norm_num)
      _ = Real.sqrt Rtail := by ring
  exact le_trans hcs hprod

/-- If `0 ≤ R ≤ 1`, then `R ≤ sqrt R`. -/
theorem le_sqrt_of_nonneg_le_one {R : ℝ} (hR_nonneg : 0 ≤ R) (hR_le_one : R ≤ 1) :
    R ≤ Real.sqrt R := by
  refine (Real.le_sqrt hR_nonneg hR_nonneg).2 ?_
  nlinarith

/--
The corrected finite tail-aware Doob increment estimate.

The inputs are exactly the scalar budgets from the low-degree/tail split:
`a,b` are low-degree second moments, `h,n` are high-degree tail second moments,
`min aᵢ bᵢ ≤ τ` is the no-common low-degree influence condition, and the total
tail budget is `Σ hᵢ + Σ nᵢ ≤ Rtail`.
-/
theorem sum_tailAwareDoobMixedScale_le
    (m : ℕ) (a b h n : ℕ → ℝ) {K τ Rtail : ℝ}
    (hK_nonneg : 0 ≤ K)
    (ha_nonneg : ∀ k, k < m → 0 ≤ a k)
    (hb_nonneg : ∀ k, k < m → 0 ≤ b k)
    (hh_nonneg : ∀ k, k < m → 0 ≤ h k)
    (hn_nonneg : ∀ k, k < m → 0 ≤ n k)
    (hmin : ∀ k, k < m → min (a k) (b k) ≤ τ)
    (hasum : (Finset.range m).sum (fun k => a k) ≤ 1)
    (hbsum : (Finset.range m).sum (fun k => b k) ≤ 1)
    (htail_sum :
      (Finset.range m).sum (fun k => h k) +
          (Finset.range m).sum (fun k => n k) ≤ Rtail)
    (hRtail_le_one : Rtail ≤ 1) :
    (Finset.range m).sum
        (fun k => tailAwareDoobMixedScale K (a k) (b k) (h k) (n k))
      ≤ tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
  have hlow_mixed :
      (Finset.range m).sum (fun k => mixedMomentError (a k) (b k))
        ≤ 4 * Real.sqrt τ :=
    sum_mixedMomentError_le_four_sqrt_of_noCommon
      m a b ha_nonneg hb_nonneg hmin hasum hbsum
  have hlow :
      (Finset.range m).sum
          (fun k => 2 * K * mixedMomentError (a k) (b k))
        ≤ 8 * K * Real.sqrt τ := by
    have hcoef_nonneg : 0 ≤ 2 * K := by nlinarith
    calc
      (Finset.range m).sum
          (fun k => 2 * K * mixedMomentError (a k) (b k))
          = 2 * K * (Finset.range m).sum
              (fun k => mixedMomentError (a k) (b k)) := by
            rw [Finset.mul_sum]
      _ ≤ 2 * K * (4 * Real.sqrt τ) :=
            mul_le_mul_of_nonneg_left hlow_mixed hcoef_nonneg
      _ = 8 * K * Real.sqrt τ := by ring
  have htail_total_nonneg :
      0 ≤
        (Finset.range m).sum (fun k => h k) +
          (Finset.range m).sum (fun k => n k) := by
    exact add_nonneg
      (Finset.sum_nonneg fun k hk => hh_nonneg k (by simpa using hk))
      (Finset.sum_nonneg fun k hk => hn_nonneg k (by simpa using hk))
  have hRtail_nonneg : 0 ≤ Rtail :=
    le_trans htail_total_nonneg htail_sum
  have hhsum_le_Rtail :
      (Finset.range m).sum (fun k => h k) ≤ Rtail := by
    have hnsum_nonneg :
        0 ≤ (Finset.range m).sum (fun k => n k) :=
      Finset.sum_nonneg fun k hk => hn_nonneg k (by simpa using hk)
    linarith
  have hnsum_le_Rtail :
      (Finset.range m).sum (fun k => n k) ≤ Rtail := by
    have hhsum_nonneg :
        0 ≤ (Finset.range m).sum (fun k => h k) :=
      Finset.sum_nonneg fun k hk => hh_nonneg k (by simpa using hk)
    linarith
  have han :
      (Finset.range m).sum (fun k => a k * Real.sqrt (n k))
        ≤ Real.sqrt Rtail :=
    sum_mul_sqrt_tail_le_sqrt_tailBudget
      m a n ha_nonneg hn_nonneg hasum hnsum_le_Rtail
  have hbh :
      (Finset.range m).sum (fun k => b k * Real.sqrt (h k))
        ≤ Real.sqrt Rtail :=
    sum_mul_sqrt_tail_le_sqrt_tailBudget
      m b h hb_nonneg hh_nonneg hbsum hhsum_le_Rtail
  have hcross_inside :
      (Finset.range m).sum
          (fun k => a k * Real.sqrt (n k) + b k * Real.sqrt (h k))
        ≤ 2 * Real.sqrt Rtail := by
    rw [Finset.sum_add_distrib]
    linarith
  have hcross :
      (Finset.range m).sum
          (fun k => 2 * K *
            (a k * Real.sqrt (n k) + b k * Real.sqrt (h k)))
        ≤ 4 * K * Real.sqrt Rtail := by
    have hcoef_nonneg : 0 ≤ 2 * K := by nlinarith
    calc
      (Finset.range m).sum
          (fun k => 2 * K *
            (a k * Real.sqrt (n k) + b k * Real.sqrt (h k)))
          = 2 * K *
              (Finset.range m).sum
                (fun k => a k * Real.sqrt (n k) + b k * Real.sqrt (h k)) := by
            rw [Finset.mul_sum]
      _ ≤ 2 * K * (2 * Real.sqrt Rtail) :=
            mul_le_mul_of_nonneg_left hcross_inside hcoef_nonneg
      _ = 4 * K * Real.sqrt Rtail := by ring
  have htail_linear :
      (Finset.range m).sum (fun k => 2 * (h k + n k)) ≤ 2 * Rtail := by
    calc
      (Finset.range m).sum (fun k => 2 * (h k + n k))
          = 2 *
            ((Finset.range m).sum (fun k => h k) +
              (Finset.range m).sum (fun k => n k)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * Rtail :=
            mul_le_mul_of_nonneg_left htail_sum (by norm_num)
  have hsplit :
      (Finset.range m).sum
          (fun k => tailAwareDoobMixedScale K (a k) (b k) (h k) (n k))
        =
      (Finset.range m).sum
          (fun k => 2 * K * mixedMomentError (a k) (b k)) +
        (Finset.range m).sum
          (fun k => 2 * K *
            (a k * Real.sqrt (n k) + b k * Real.sqrt (h k))) +
        (Finset.range m).sum (fun k => 2 * (h k + n k)) := by
    unfold tailAwareDoobMixedScale
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hmain :
      (Finset.range m).sum
          (fun k => tailAwareDoobMixedScale K (a k) (b k) (h k) (n k))
        ≤
      8 * K * Real.sqrt τ + 4 * K * Real.sqrt Rtail + 2 * Rtail := by
    rw [hsplit]
    nlinarith
  have hR_le_sqrt : Rtail ≤ Real.sqrt Rtail :=
    le_sqrt_of_nonneg_le_one hRtail_nonneg hRtail_le_one
  have hsqrtt_nonneg : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hsqrtr_nonneg : 0 ≤ Real.sqrt Rtail := Real.sqrt_nonneg Rtail
  calc
    (Finset.range m).sum
        (fun k => tailAwareDoobMixedScale K (a k) (b k) (h k) (n k))
        ≤ 8 * K * Real.sqrt τ + 4 * K * Real.sqrt Rtail + 2 * Rtail :=
          hmain
    _ ≤ tailAwareDoobConstant K * (Real.sqrt τ + Real.sqrt Rtail) := by
          unfold tailAwareDoobConstant
          nlinarith

end

end UniqueGames.ConstantRegime
