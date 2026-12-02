import Mathlib.Tactic
import Invariance.Mossel.Condorcet.Arithmetic
import Invariance.Mossel.CorrelatedSpaces.MarkovOperator

/-!
# The rank-count law in Mossel's Condorcet calculation

In the proof of Lemma 7.3 of Mossel, "Gaussian bounds for noise correlation of functions", one
conditions on the number `s ∈ {0, ..., r-1}` of the inequalities
`σ(1) > σ(2), ..., σ(1) > σ(r)` that hold. Under this conditioning,
`P[σ(1) > σ(r+1)] = (s+1)/(r+1)`.

This file defines that reduced finite law and proves that its Markov operator has the
conditional expectation and second moment computed in the paper.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace Condorcet

/-- The new comparison in Mossel's Lemma 7.3. -/
inductive Comparison where
  | loses
  | wins
  deriving DecidableEq

instance : Fintype Comparison where
  elems := {.loses, .wins}
  complete x := by
    cases x <;> simp

namespace Comparison

/-- The centered sign observable: win is `1`, loss is `-1`. -/
def sign : Comparison → ℝ
  | loses => -1
  | wins => 1

theorem sum_eq (f : Comparison → ℝ) :
    (∑ c : Comparison, f c) = f loses + f wins := by
  rw [show (Finset.univ : Finset Comparison) = {loses, wins} by
    ext c
    cases c <;> simp]
  simp

end Comparison

/-- Conditional probability of a win given rank-count `s`. -/
def rankCountWinProb (r : ℕ) (s : Fin r) : ℝ :=
  ((s.val : ℝ) + 1) / ((r : ℝ) + 1)

/-- Conditional probability of a loss given rank-count `s`. -/
def rankCountLoseProb (r : ℕ) (s : Fin r) : ℝ :=
  ((r : ℝ) - (s.val : ℝ)) / ((r : ℝ) + 1)

theorem rankCountWinProb_add_loseProb
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    rankCountWinProb r s + rankCountLoseProb r s = 1 := by
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold rankCountWinProb rankCountLoseProb
  field_simp [hrp_ne]
  ring

theorem rankCountWinProb_sub_loseProb
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    rankCountWinProb r s - rankCountLoseProb r s =
      (2 * (s.val : ℝ) + 1 - (r : ℝ)) / ((r : ℝ) + 1) := by
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold rankCountWinProb rankCountLoseProb
  field_simp [hrp_ne]
  ring

namespace FiniteProbabilityMass

open Invariance.Mossel.FiniteProbabilityMass Probability

/--
The reduced joint law of `(s, comparison)` in the proof of
Mossel's Lemma 7.3.  The count `s` is uniform on `Fin r`,
and the conditional comparison law has probabilities `(s+1)/(r+1)` and
`(r-s)/(r+1)`.
-/
def condorcetRankCountJoint (r : ℕ) (hr : 0 < r) :
    FiniteProbabilityMass (Fin r × Comparison) where
  weight sc :=
    (1 / (r : ℝ)) *
      match sc.2 with
      | Comparison.loses => rankCountLoseProb r sc.1
      | Comparison.wins => rankCountWinProb r sc.1
  nonneg sc := by
    have hrpos : 0 < (r : ℝ) := by positivity
    have hrp_pos : 0 < (r : ℝ) + 1 := by positivity
    have hsle : (sc.1.val : ℝ) ≤ r := by
      exact_mod_cast Nat.le_of_lt sc.1.isLt
    have hwin : 0 ≤ rankCountWinProb r sc.1 := by
      unfold rankCountWinProb
      positivity
    have hlose : 0 ≤ rankCountLoseProb r sc.1 := by
      unfold rankCountLoseProb
      exact div_nonneg (sub_nonneg.mpr hsle) (le_of_lt hrp_pos)
    have hone_over_r : 0 ≤ 1 / (r : ℝ) := by positivity
    cases sc.2
    · exact mul_nonneg hone_over_r hlose
    · exact mul_nonneg hone_over_r hwin
  total := by
    classical
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type]
    calc
      (∑ s : Fin r, ∑ c : Comparison,
          (1 / (r : ℝ)) *
            match c with
            | Comparison.loses => rankCountLoseProb r s
            | Comparison.wins => rankCountWinProb r s)
          = ∑ s : Fin r, (1 / (r : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro s _hs
          rw [Comparison.sum_eq]
          rw [← mul_add]
          rw [add_comm (rankCountLoseProb r s)]
          rw [rankCountWinProb_add_loseProb hr s]
          ring
      _ = 1 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [hr_ne]

theorem condorcetRankCountJoint_weight_loses
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    (condorcetRankCountJoint r hr).weight (s, Comparison.loses) =
      (1 / (r : ℝ)) * rankCountLoseProb r s := by
  rfl

theorem condorcetRankCountJoint_weight_wins
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    (condorcetRankCountJoint r hr).weight (s, Comparison.wins) =
      (1 / (r : ℝ)) * rankCountWinProb r s := by
  rfl

theorem condorcetRankCountJoint_marginalLeft_weight
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    (marginalLeft (condorcetRankCountJoint r hr)).weight s =
      1 / (r : ℝ) := by
  classical
  unfold marginalLeft condorcetRankCountJoint
  change
    (∑ c : Comparison,
      (1 / (r : ℝ)) *
        match c with
        | Comparison.loses => rankCountLoseProb r s
        | Comparison.wins => rankCountWinProb r s)
      =
    1 / (r : ℝ)
  rw [Comparison.sum_eq]
  rw [← mul_add]
  rw [add_comm (rankCountLoseProb r s)]
  rw [rankCountWinProb_add_loseProb hr s]
  ring

theorem condorcetRankCountJoint_marginalLeft_weight_ne
    {r : ℕ} (hr : 0 < r) :
    ∀ s : Fin r,
      (marginalLeft (condorcetRankCountJoint r hr)).weight s ≠ 0 := by
  intro s
  rw [condorcetRankCountJoint_marginalLeft_weight hr s]
  positivity

theorem condorcetRankCountJoint_markov_sign
    {r : ℕ} (hr : 0 < r) (s : Fin r) :
    markovRightToLeft (condorcetRankCountJoint r hr) Comparison.sign s =
      (2 * (s.val : ℝ) + 1 - (r : ℝ)) / ((r : ℝ) + 1) := by
  classical
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  unfold markovRightToLeft
  rw [condorcetRankCountJoint_marginalLeft_weight hr s]
  rw [Comparison.sum_eq]
  simp [condorcetRankCountJoint, Comparison.sign]
  field_simp [hr_ne]
  rw [show -rankCountLoseProb r s + rankCountWinProb r s =
      rankCountWinProb r s - rankCountLoseProb r s by ring]
  have hsub := rankCountWinProb_sub_loseProb hr s
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hrp_ne] at hsub
  exact hsub

/--
The Markov second moment of the reduced Condorcet rank-count law equals the
quantity computed in Mossel's Lemma 7.3.
-/
theorem condorcetRankCountJoint_markovSecondMoment_sign
    {r : ℕ} (hr : 0 < r) :
    (marginalLeft (condorcetRankCountJoint r hr)).secondMoment
        (markovRightToLeft (condorcetRankCountJoint r hr) Comparison.sign)
      =
    ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)) := by
  classical
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  calc
    (marginalLeft (condorcetRankCountJoint r hr)).secondMoment
        (markovRightToLeft (condorcetRankCountJoint r hr) Comparison.sign)
        =
      ∑ s : Fin r,
        (1 / (r : ℝ)) *
          (((2 * (s.val : ℝ) + 1 - (r : ℝ)) /
              ((r : ℝ) + 1)) ^ (2 : ℕ)) := by
        unfold Probability.FiniteProbabilityMass.secondMoment
          Probability.FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro s _hs
        rw [condorcetRankCountJoint_marginalLeft_weight hr s]
        change
          (1 / (r : ℝ)) *
            (markovRightToLeft (condorcetRankCountJoint r hr) Comparison.sign s) ^
              (2 : ℕ)
            =
          (1 / (r : ℝ)) *
            (((2 * (s.val : ℝ) + 1 - (r : ℝ)) /
                ((r : ℝ) + 1)) ^ (2 : ℕ))
        rw [condorcetRankCountJoint_markov_sign hr s]
    _ =
      (1 / ((r : ℝ) * ((r : ℝ) + 1) ^ (2 : ℕ))) *
        (∑ s ∈ Finset.range r,
          (2 * (s : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ)) := by
        calc
          (∑ s : Fin r,
              (1 / (r : ℝ)) *
                (((2 * (s.val : ℝ) + 1 - (r : ℝ)) /
                    ((r : ℝ) + 1)) ^ (2 : ℕ)))
              =
            ∑ x ∈ Finset.range r,
              (1 / (r : ℝ)) *
                (((2 * (x : ℝ) + 1 - (r : ℝ)) /
                    ((r : ℝ) + 1)) ^ (2 : ℕ)) := by
            simpa using
              (Fin.sum_univ_eq_sum_range
                (fun x : ℕ =>
                  (1 / (r : ℝ)) *
                    (((2 * (x : ℝ) + 1 - (r : ℝ)) /
                        ((r : ℝ) + 1)) ^ (2 : ℕ)))
                r)
          _ =
            ∑ x ∈ Finset.range r,
              (1 / ((r : ℝ) * ((r : ℝ) + 1) ^ (2 : ℕ))) *
                (2 * (x : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            field_simp [hr_ne, hrp_ne]
          _ =
            (1 / ((r : ℝ) * ((r : ℝ) + 1) ^ (2 : ℕ))) *
              (∑ x ∈ Finset.range r,
                (2 * (x : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ)) := by
            rw [Finset.mul_sum]
    _ = ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)) :=
        conditionalExpectationSquareAverage hr

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
