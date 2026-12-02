import Invariance.Mossel.CorrelatedSpaces.Basic

/-!
# Finite Markov operators for correlated spaces

This file defines the Markov operator `Tg(x) = E[g(Y) | X = x]` of a finite correlated space
whose left marginal has no zero atoms, and proves the adjointness formula, preservation of
means, and the contraction `E[(Tg)²] ≤ ρ² E[g²]` on centered `g` when the maximal correlation
is at most `ρ`. This is the finite form of Definition 2.1 and Lemma 2.8 of Mossel, "Gaussian
bounds for noise correlation of functions".
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Markov operator `Tg(x)=E[g(Y)|X=x]`, the finite weighted form of Mossel's Definition 2.1. -/
def markovRightToLeft (P : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) (x : X) : ℝ :=
  (∑ y : Y, P.weight (x, y) * g y) / (marginalLeft P).weight x

theorem marginalLeft_weight_mul_markovRightToLeft
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (g : Y → ℝ) (x : X) :
    (marginalLeft P).weight x * markovRightToLeft P g x
      = ∑ y : Y, P.weight (x, y) * g y := by
  unfold markovRightToLeft
  field_simp [hleft x]

theorem markovRightToLeft_const
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (x : X) :
    markovRightToLeft P (fun _ : Y => (1 : ℝ)) x = 1 := by
  unfold markovRightToLeft
  have hnum :
      (∑ y : Y, P.weight (x, y) * (1 : ℝ)) = (marginalLeft P).weight x := by
    simp [marginalLeft]
  rw [hnum]
  field_simp [hleft x]

/-- Adjointness of the finite conditional expectation operator. -/
theorem marginalLeft_avg_mul_markovRightToLeft
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (f : X → ℝ) (g : Y → ℝ) :
    (marginalLeft P).avg (fun x : X => f x * markovRightToLeft P g x)
      = pairAvg P f g := by
  classical
  unfold Probability.FiniteProbabilityMass.avg pairAvg markovRightToLeft
  calc
    (∑ x : X,
        (marginalLeft P).weight x *
          (f x * ((∑ y : Y, P.weight (x, y) * g y) /
            (marginalLeft P).weight x)))
        =
      ∑ x : X, f x * (∑ y : Y, P.weight (x, y) * g y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        field_simp [hleft x]
    _ = ∑ x : X, ∑ y : Y, P.weight (x, y) * (f x * g y) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ = ∑ p : X × Y, P.weight p * (f p.1 * g p.2) := by
        rw [Fintype.sum_prod_type]

/-- The Markov operator preserves expectations. -/
theorem marginalLeft_avg_markovRightToLeft
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (g : Y → ℝ) :
    (marginalLeft P).avg (markovRightToLeft P g)
      = (marginalRight P).avg g := by
  calc
    (marginalLeft P).avg (markovRightToLeft P g)
        =
      (marginalLeft P).avg
        (fun x : X => (1 : ℝ) * markovRightToLeft P g x) := by
        simp
    _ = pairAvg P (fun _ : X => (1 : ℝ)) g :=
        marginalLeft_avg_mul_markovRightToLeft P hleft (fun _ : X => (1 : ℝ)) g
    _ = (marginalRight P).avg g := by
        rw [marginalRight_avg]
        simp [pairAvg, Probability.FiniteProbabilityMass.avg]

theorem marginalLeft_avg_markovRightToLeft_eq_zero
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {g : Y → ℝ} (hg : (marginalRight P).avg g = 0) :
    (marginalLeft P).avg (markovRightToLeft P g) = 0 := by
  rw [marginalLeft_avg_markovRightToLeft P hleft g, hg]

theorem marginalLeft_secondMoment_markovRightToLeft_eq_pairAvg
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    (g : Y → ℝ) :
    (marginalLeft P).secondMoment (markovRightToLeft P g)
      = pairAvg P (markovRightToLeft P g) g := by
  rw [← marginalLeft_avg_mul_markovRightToLeft P hleft
    (markovRightToLeft P g) g]
  unfold Probability.FiniteProbabilityMass.secondMoment
  refine Finset.sum_congr rfl ?_
  intro x _hx
  ring

theorem sq_sqrt_contraction
    {s t ρ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s ≤ ρ * (Real.sqrt s * Real.sqrt t)) :
    s ≤ ρ ^ (2 : ℕ) * t := by
  by_cases hszero : s = 0
  · subst s
    exact mul_nonneg (sq_nonneg ρ) ht
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hszero)
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
    have hs_sqrt : Real.sqrt s ^ (2 : ℕ) = s := Real.sq_sqrt hs
    have ht_sqrt : Real.sqrt t ^ (2 : ℕ) = t := Real.sq_sqrt ht
    have hlinear : Real.sqrt s ≤ ρ * Real.sqrt t := by
      have hmul :
          Real.sqrt s * Real.sqrt s
            ≤ Real.sqrt s * (ρ * Real.sqrt t) := by
        calc
          Real.sqrt s * Real.sqrt s = s := by
            rw [← sq, hs_sqrt]
          _ ≤ ρ * (Real.sqrt s * Real.sqrt t) := h
          _ = Real.sqrt s * (ρ * Real.sqrt t) := by ring
      exact le_of_mul_le_mul_left hmul hsqrt_pos
    have hsquare :
        (Real.sqrt s) ^ (2 : ℕ) ≤ (ρ * Real.sqrt t) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ (Real.sqrt_nonneg s) hlinear 2
    calc
      s = (Real.sqrt s) ^ (2 : ℕ) := by rw [hs_sqrt]
      _ ≤ (ρ * Real.sqrt t) ^ (2 : ℕ) := hsquare
      _ = ρ ^ (2 : ℕ) * t := by
          rw [mul_pow, ht_sqrt]

/--
Finite maximal-correlation contraction for the Markov operator:
`E[(Tg)^2] ≤ ρ² E[g²]` for centered `g`.
-/
theorem marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0)
    {ρ : ℝ}
    (hP : Probability.FiniteProbabilityMass.PairMaximalCorrelationAtMost P ρ)
    (g : Y → ℝ)
    (hg : (marginalRight P).avg g = 0) :
    (marginalLeft P).secondMoment (markovRightToLeft P g)
      ≤ ρ ^ (2 : ℕ) * (marginalRight P).secondMoment g := by
  let Tg : X → ℝ := markovRightToLeft P g
  have hTg_center : Probability.FiniteProbabilityMass.leftAvg P Tg = 0 := by
    calc
      Probability.FiniteProbabilityMass.leftAvg P Tg
          = (marginalLeft P).avg Tg := by
          exact (marginalLeft_avg P Tg).symm
      _ = 0 := marginalLeft_avg_markovRightToLeft_eq_zero P hleft hg
  have hg_center : Probability.FiniteProbabilityMass.rightAvg P g = 0 := by
    calc
      Probability.FiniteProbabilityMass.rightAvg P g
          = (marginalRight P).avg g := by
          exact (marginalRight_avg P g).symm
      _ = 0 := hg
  have hcorr := hP Tg g hTg_center hg_center
  have hpair :
      Probability.FiniteProbabilityMass.pairProductAvg P Tg g
        = (marginalLeft P).secondMoment Tg := by
    calc
      Probability.FiniteProbabilityMass.pairProductAvg P Tg g
          = pairAvg P Tg g := by
          rfl
      _ = (marginalLeft P).secondMoment Tg := by
          exact (marginalLeft_secondMoment_markovRightToLeft_eq_pairAvg
            P hleft g).symm
  have hleft_second :
      Probability.FiniteProbabilityMass.leftSecondMoment P Tg
        = (marginalLeft P).secondMoment Tg := by
    exact leftSecondMoment_eq_marginalLeft_secondMoment P Tg
  have hright_second :
      Probability.FiniteProbabilityMass.rightSecondMoment P g
        = (marginalRight P).secondMoment g := by
    exact rightSecondMoment_eq_marginalRight_secondMoment P g
  have hs_nonneg :
      0 ≤ (marginalLeft P).secondMoment Tg :=
    (marginalLeft P).secondMoment_nonneg Tg
  have ht_nonneg :
      0 ≤ (marginalRight P).secondMoment g :=
    (marginalRight P).secondMoment_nonneg g
  have hmain :
      (marginalLeft P).secondMoment Tg
        ≤ ρ *
          (Real.sqrt ((marginalLeft P).secondMoment Tg) *
            Real.sqrt ((marginalRight P).secondMoment g)) := by
    rw [hpair, hleft_second, hright_second] at hcorr
    rwa [abs_of_nonneg hs_nonneg] at hcorr
  exact sq_sqrt_contraction hs_nonneg ht_nonneg hmain

end FiniteProbabilityMass

end

end Invariance.Mossel
