import Invariance.Mossel.CorrelatedSpaces.MarkovOptimizer

/-!
# Conditional expectation characterization of finite maximal correlation

This file proves the finite operator-norm form of Lemma 2.8 of Mossel, "Gaussian bounds for
noise correlation of functions": maximal correlation at most `ρ` is equivalent to the bound
`E[(Tg)²] ≤ ρ² E[g²]` on the conditional expectation operator `T` for centered right
observables `g`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sqrt_sq_mul_secondMoment_eq
    {ρ t : ℝ} (hρ : 0 ≤ ρ) :
    Real.sqrt (ρ ^ (2 : ℕ) * t) = ρ * Real.sqrt t := by
  rw [Real.sqrt_mul (sq_nonneg ρ) t]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hρ]

/--
Operator-norm direction of Mossel's Lemma 2.8.

If every centered right observable has `E[(Tg)^2] ≤ ρ² E[g²]`, then the joint
law has maximal correlation at most `ρ`.
-/
theorem pairMaximalCorrelationAtMost_of_markovSecondMoment_le
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmarkov : ∀ g : Y → ℝ,
      (marginalRight P).avg g = 0 →
        (marginalLeft P).secondMoment (markovRightToLeft P g)
          ≤ ρ ^ (2 : ℕ) * (marginalRight P).secondMoment g) :
    P.PairMaximalCorrelationAtMost ρ := by
  intro A B hA hB
  have hbase :=
    abs_pairAvg_le_sqrt_secondMoment_mul_sqrt_markovSecondMoment
      P hleft A B
  have hB_marginal : (marginalRight P).avg B = 0 := by
    calc
      (marginalRight P).avg B
          = P.rightAvg B := by
          exact marginalRight_avg P B
      _ = 0 := hB
  have hmarkovB := hmarkov B hB_marginal
  have hsqrt_markov :
      Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P B))
        ≤ ρ * Real.sqrt ((marginalRight P).secondMoment B) := by
    calc
      Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P B))
          ≤ Real.sqrt (ρ ^ (2 : ℕ) * (marginalRight P).secondMoment B) :=
          Real.sqrt_le_sqrt hmarkovB
      _ = ρ * Real.sqrt ((marginalRight P).secondMoment B) :=
          sqrt_sq_mul_secondMoment_eq hρ
  have hleft_sqrt_nonneg :
      0 ≤ Real.sqrt ((marginalLeft P).secondMoment A) :=
    Real.sqrt_nonneg _
  calc
    |P.pairProductAvg A B|
        = |pairAvg P A B| := by
        rfl
    _ ≤
      Real.sqrt ((marginalLeft P).secondMoment A) *
        Real.sqrt ((marginalLeft P).secondMoment (markovRightToLeft P B)) :=
        hbase
    _ ≤
      Real.sqrt ((marginalLeft P).secondMoment A) *
        (ρ * Real.sqrt ((marginalRight P).secondMoment B)) :=
        mul_le_mul_of_nonneg_left hsqrt_markov hleft_sqrt_nonneg
    _ =
      ρ *
        (Real.sqrt (P.leftSecondMoment A) *
          Real.sqrt (P.rightSecondMoment B)) := by
        rw [leftSecondMoment_eq_marginalLeft_secondMoment]
        rw [rightSecondMoment_eq_marginalRight_secondMoment]
        ring

/--
Mossel's Lemma 2.8, finite form.

For nonnegative `ρ`, maximal correlation at most `ρ` is equivalent to
`E[(Tg)^2] ≤ ρ² E[g²]` for every centered right observable `g`.
-/
theorem pairMaximalCorrelationAtMost_iff_markovSecondMoment_le
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.PairMaximalCorrelationAtMost ρ ↔
      ∀ g : Y → ℝ,
        (marginalRight P).avg g = 0 →
          (marginalLeft P).secondMoment (markovRightToLeft P g)
            ≤ ρ ^ (2 : ℕ) * (marginalRight P).secondMoment g := by
  constructor
  · intro hP g hg
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      P hleft hP g hg
  · intro hmarkov
    exact pairMaximalCorrelationAtMost_of_markovSecondMoment_le
      P hleft hρ hmarkov

end FiniteProbabilityMass

end

end Invariance.Mossel
