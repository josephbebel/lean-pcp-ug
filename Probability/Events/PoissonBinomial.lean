import Probability.Events.Chernoff
import Probability.Average.Product

/-!
# A multiplicative lower tail for independent, non-identical finite variables

Lemma 3.1 of Goldreich–Sudan, *Locally testable codes and PCPs of almost-linear length* (ECCC
TR02-050), samples one marked entry independently at each point, but the disagreement probability
may vary from point to point.  This file proves the corresponding
Poisson-binomial Chernoff bound: for independent `[0,1]`-valued coordinates with mean sum `m`,
the sum falls below `m/2` with probability at most `exp(−m/10)`. It is stated for a uniformly
random function `I → Q` and for a uniformly random dependent function `(i : I) → Q i`.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace Chernoff

/-- **Multiplicative lower tail for non-identically distributed coordinates.**

If each `f i` takes values in `[0,1]`, then a uniformly random function `S : I → Q` satisfies

```
Pr[∑ i, f i (S i) < (1/2) ∑ i, E[f i]] ≤ exp(-(1/10) ∑ i, E[f i]).
```

The coordinate observables may differ with `i`; only their independent uniform inputs range over
the same finite type `Q`. -/
theorem eventProb_sum_lt_half_sum_avg_le
    {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [Nonempty Q]
    (f : I → Q → ℝ) (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) :
    Probability.eventProb (fun S : I → Q =>
        ∑ i : I, f i (S i) < (1 / 2 : ℝ) * ∑ i : I, Probability.avg (f i)) ≤
      Real.exp (-((1 / 10 : ℝ) * ∑ i : I, Probability.avg (f i))) := by
  classical
  let meanSum : ℝ := ∑ i : I, Probability.avg (f i)
  have hmeanNonneg : 0 ≤ meanSum := by
    dsimp [meanSum]
    exact Finset.sum_nonneg fun i _ => Probability.avg_nonneg fun y => (hf i y).1
  have hexpNegOne : Real.exp (-1) ≤ (2 / 5 : ℝ) := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2 / 5)]
    have hseries := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    norm_num at hseries ⊢
    exact hseries
  let w : I → Q → ℝ := fun i y => Real.exp (-(f i y))
  have hfactor :
      Probability.avg (fun S : I → Q => Real.exp (-(∑ i : I, f i (S i)))) =
        ∏ i : I, Probability.avg (w i) := by
    calc
      Probability.avg (fun S : I → Q => Real.exp (-(∑ i : I, f i (S i)))) =
          Probability.avg (fun S : I → Q => ∏ i : I, w i (S i)) := by
        apply congrArg Probability.avg
        funext S
        rw [show -(∑ i : I, f i (S i)) = ∑ i : I, -(f i (S i)) by
          rw [Finset.sum_neg_distrib]]
        rw [Real.exp_sum]
      _ = ∏ i : I, Probability.avg (w i) :=
        Probability.avg_randomFunction_prod_eq_prod_avg w
  have hmgf :
      Probability.avg (fun S : I → Q =>
          Real.exp ((1 : ℝ) * (-(∑ i : I, f i (S i))))) ≤
        Real.exp ((Real.exp (-1) - 1) * meanSum) := by
    simp only [one_mul]
    rw [hfactor]
    calc
      (∏ i : I, Probability.avg (w i)) ≤
          ∏ i : I, Real.exp ((Real.exp (-1) - 1) * Probability.avg (f i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Probability.avg_nonneg fun y => Real.exp_nonneg _
        · intro i _
          simpa [w] using avg_exp_mul_le_exp (f i) (hf i) (-1)
      _ = Real.exp ((Real.exp (-1) - 1) * meanSum) := by
        rw [← Real.exp_sum]
        congr 1
        dsimp [meanSum]
        rw [Finset.mul_sum]
  have htail := Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    (Ω := I → Q) (fun S : I → Q => -(∑ i : I, f i (S i)))
    (lam := (1 : ℝ)) (t := -(1 / 2 : ℝ) * meanSum)
    (M := (Real.exp (-1) - 1) * meanSum) (by norm_num) hmgf
  calc
    Probability.eventProb (fun S : I → Q =>
        ∑ i : I, f i (S i) < (1 / 2 : ℝ) * ∑ i : I, Probability.avg (f i)) =
        Probability.eventProb (fun S : I → Q =>
          -(1 / 2 : ℝ) * meanSum < -(∑ i : I, f i (S i))) := by
      apply congrArg Probability.eventProb
      funext S
      apply propext
      dsimp [meanSum]
      constructor <;> intro h <;> linarith
    _ ≤ Real.exp
        (-(1 : ℝ) * (-(1 / 2 : ℝ) * meanSum) +
          (Real.exp (-1) - 1) * meanSum) := htail
    _ ≤ Real.exp (-((1 / 10 : ℝ) * meanSum)) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- **Multiplicative lower tail for independent coordinates with different finite types.**

The bound of `eventProb_sum_lt_half_sum_avg_le` when the coordinate at `i` is sampled uniformly
from its own finite nonempty type `Q i`, independently across `i` (a uniformly random dependent
function). This is the form used for the relative-distance lower tails in the proof of
Goldreich–Sudan Lemma 3.1 (`PCP.GoldreichSudan.pointFirstRandomFn_relativeDistance_lowerTail`). -/
theorem eventProb_pi_sum_lt_half_sum_avg_le
    {I : Type*} {Q : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    (f : (i : I) → Q i → ℝ)
    (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) :
    Probability.eventProb (fun S : (i : I) → Q i =>
        ∑ i : I, f i (S i) < (1 / 2 : ℝ) * ∑ i : I, Probability.avg (f i)) ≤
      Real.exp (-((1 / 10 : ℝ) * ∑ i : I, Probability.avg (f i))) := by
  classical
  let meanSum : ℝ := ∑ i : I, Probability.avg (f i)
  have hmeanNonneg : 0 ≤ meanSum := by
    dsimp [meanSum]
    exact Finset.sum_nonneg fun i _ => Probability.avg_nonneg fun y => (hf i y).1
  have hexpNegOne : Real.exp (-1) ≤ (2 / 5 : ℝ) := by
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2 / 5)]
    have hseries := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    norm_num at hseries ⊢
    exact hseries
  let w : (i : I) → Q i → ℝ := fun i y => Real.exp (-(f i y))
  have hfactor :
      Probability.avg (fun S : (i : I) → Q i =>
          Real.exp (-(∑ i : I, f i (S i)))) =
        ∏ i : I, Probability.avg (w i) := by
    calc
      Probability.avg (fun S : (i : I) → Q i =>
          Real.exp (-(∑ i : I, f i (S i)))) =
          Probability.avg (fun S : (i : I) → Q i => ∏ i : I, w i (S i)) := by
        apply congrArg Probability.avg
        funext S
        rw [show -(∑ i : I, f i (S i)) = ∑ i : I, -(f i (S i)) by
          rw [Finset.sum_neg_distrib]]
        rw [Real.exp_sum]
      _ = ∏ i : I, Probability.avg (w i) :=
        Probability.avg_dependentFunction_prod_eq_prod_avg w
  have hmgf :
      Probability.avg (fun S : (i : I) → Q i =>
          Real.exp ((1 : ℝ) * (-(∑ i : I, f i (S i))))) ≤
        Real.exp ((Real.exp (-1) - 1) * meanSum) := by
    simp only [one_mul]
    rw [hfactor]
    calc
      (∏ i : I, Probability.avg (w i)) ≤
          ∏ i : I, Real.exp ((Real.exp (-1) - 1) * Probability.avg (f i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Probability.avg_nonneg fun y => Real.exp_nonneg _
        · intro i _
          simpa [w] using avg_exp_mul_le_exp (f i) (hf i) (-1)
      _ = Real.exp ((Real.exp (-1) - 1) * meanSum) := by
        rw [← Real.exp_sum]
        congr 1
        dsimp [meanSum]
        rw [Finset.mul_sum]
  have htail := Probability.HadLintest.eventProb_gt_le_exp_of_mgf_bound
    (Ω := (i : I) → Q i)
    (fun S : (i : I) → Q i => -(∑ i : I, f i (S i)))
    (lam := (1 : ℝ)) (t := -(1 / 2 : ℝ) * meanSum)
    (M := (Real.exp (-1) - 1) * meanSum) (by norm_num) hmgf
  calc
    Probability.eventProb (fun S : (i : I) → Q i =>
        ∑ i : I, f i (S i) < (1 / 2 : ℝ) * ∑ i : I, Probability.avg (f i)) =
        Probability.eventProb (fun S : (i : I) → Q i =>
          -(1 / 2 : ℝ) * meanSum < -(∑ i : I, f i (S i))) := by
      apply congrArg Probability.eventProb
      funext S
      apply propext
      dsimp [meanSum]
      constructor <;> intro h <;> linarith
    _ ≤ Real.exp
        (-(1 : ℝ) * (-(1 / 2 : ℝ) * meanSum) +
          (Real.exp (-1) - 1) * meanSum) := htail
    _ ≤ Real.exp (-((1 / 10 : ℝ) * meanSum)) := by
      apply Real.exp_le_exp.mpr
      nlinarith

end Chernoff

end

end Probability
