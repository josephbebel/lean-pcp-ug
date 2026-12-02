import Invariance.Mossel.CorrelatedSpaces.MarkovOperator

/-!
# L2 contraction for finite Markov operators

This file proves the `L²` contraction `E[(Tg)²] ≤ E[g²]` of the finite Markov operator of
Definition 2.1 of Mossel, "Gaussian bounds for noise correlation of functions", with no
centering hypothesis. The contraction by the maximal correlation on centered functions is
`marginalLeft_secondMoment_markovRightToLeft_le_rho_sq` in
`Invariance.Mossel.CorrelatedSpaces.MarkovOperator`; the bound here is the one applied to the
coordinates outside an Efron-Stein component when it passes through the tensor Markov operator.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- Finite `L²` norm induced by a finite probability mass. -/
def l2Norm (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (P.secondMoment f)

theorem l2Norm_nonneg
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    0 ≤ l2Norm P f :=
  Real.sqrt_nonneg _

/--
Take square roots in a finite second-moment estimate: `E_P[f²] ≤ c² E_Q[g²]` with `c ≥ 0`
gives `‖f‖₂ ≤ c ‖g‖₂`. This turns squared `L²` contractions into the norm contractions stated in
Mossel's paper.
-/
theorem l2Norm_le_of_secondMoment_le_sq_mul
    {Ω' : Type*} [Fintype Ω']
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ω')
    (f : Ω → ℝ) (g : Ω' → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (h : P.secondMoment f ≤ c ^ (2 : ℕ) * Q.secondMoment g) :
    l2Norm P f ≤ c * l2Norm Q g := by
  unfold l2Norm
  have hsqrt_rhs :
      Real.sqrt (c ^ (2 : ℕ) * Q.secondMoment g) =
        c * Real.sqrt (Q.secondMoment g) := by
    rw [pow_two]
    rw [Real.sqrt_mul (mul_self_nonneg c)]
    rw [Real.sqrt_mul_self hc]
  calc
    Real.sqrt (P.secondMoment f)
        ≤ Real.sqrt (c ^ (2 : ℕ) * Q.secondMoment g) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt (Q.secondMoment g) := hsqrt_rhs

/-- Jensen/Cauchy-Schwarz form for finite weighted probability spaces. -/
theorem avg_sq_le_secondMoment
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.avg f ^ (2 : ℕ) ≤ P.secondMoment f := by
  have hcs :
      |P.avg (fun ω : Ω => (1 : ℝ) * f ω)|
        ≤ Real.sqrt (P.secondMoment (fun _ : Ω => (1 : ℝ))) *
          Real.sqrt (P.secondMoment f) :=
    P.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun _ : Ω => (1 : ℝ)) f
  have hone : P.secondMoment (fun _ : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    simp [Probability.FiniteProbabilityMass.avg_const]
  have havg : P.avg (fun ω : Ω => (1 : ℝ) * f ω) = P.avg f := by
    simp
  have habs : |P.avg f| ≤ Real.sqrt (P.secondMoment f) := by
    simpa [havg, hone] using hcs
  have hsquare := pow_le_pow_left₀ (abs_nonneg (P.avg f)) habs 2
  have hleft : |P.avg f| ^ (2 : ℕ) = P.avg f ^ (2 : ℕ) := by
    rw [sq_abs]
  have hright :
      (Real.sqrt (P.secondMoment f)) ^ (2 : ℕ) = P.secondMoment f :=
    Real.sq_sqrt (P.secondMoment_nonneg f)
  rwa [hleft, hright] at hsquare

/--
Conditional law of the right endpoint given a left endpoint with positive
left marginal.
-/
def conditionalRightGivenLeft
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0) (x : X) :
    FiniteProbabilityMass Y where
  weight y := P.weight (x, y) / (marginalLeft P).weight x
  nonneg y := div_nonneg (P.nonneg (x, y)) ((marginalLeft P).nonneg x)
  total := by
    have hden : (∑ y : Y, P.weight (x, y)) ≠ 0 := by
      simpa [marginalLeft] using hleft x
    unfold marginalLeft
    calc
      (∑ y : Y, P.weight (x, y) / ∑ y : Y, P.weight (x, y))
          =
        ∑ y : Y, P.weight (x, y) *
          ((∑ y : Y, P.weight (x, y))⁻¹) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          ring
      _ =
        (∑ y : Y, P.weight (x, y)) *
          ((∑ y : Y, P.weight (x, y))⁻¹) := by
          rw [Finset.sum_mul]
      _ = 1 := by
          field_simp [hden]

/-- Conditional averages are exactly the finite Markov operator. -/
theorem conditionalRightGivenLeft_avg
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0) (x : X) (g : Y → ℝ) :
    (conditionalRightGivenLeft P hleft x).avg g =
      markovRightToLeft P g x := by
  unfold conditionalRightGivenLeft markovRightToLeft
  calc
    (∑ y : Y, P.weight (x, y) / (marginalLeft P).weight x * g y)
        =
      ∑ y : Y, (P.weight (x, y) * g y) *
        ((marginalLeft P).weight x)⁻¹ := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        ring
    _ =
      (∑ y : Y, P.weight (x, y) * g y) / (marginalLeft P).weight x := by
        rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
    _ = (∑ y : Y, P.weight (x, y) * g y) / (marginalLeft P).weight x := rfl

/-- Pointwise Jensen inequality for the Markov operator. -/
theorem markovRightToLeft_sq_le_markovRightToLeft_sq
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0) (g : Y → ℝ) (x : X) :
    markovRightToLeft P g x ^ (2 : ℕ)
      ≤ markovRightToLeft P (fun y : Y => g y ^ (2 : ℕ)) x := by
  let Q : FiniteProbabilityMass Y := conditionalRightGivenLeft P hleft x
  have hbase := avg_sq_le_secondMoment Q g
  have havg : Q.avg g = markovRightToLeft P g x := by
    exact conditionalRightGivenLeft_avg P hleft x g
  have hsq :
      Q.avg (fun y : Y => g y ^ (2 : ℕ)) =
        markovRightToLeft P (fun y : Y => g y ^ (2 : ℕ)) x := by
    exact conditionalRightGivenLeft_avg P hleft x
      (fun y : Y => g y ^ (2 : ℕ))
  unfold Probability.FiniteProbabilityMass.secondMoment at hbase
  rwa [havg, hsq] at hbase

/--
Unconditional `L²` contraction of the finite Markov operator:
`E[(Tg)^2] ≤ E[g^2]`.
-/
theorem marginalLeft_secondMoment_markovRightToLeft_le
    (P : FiniteProbabilityMass (X × Y))
    (hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0) (g : Y → ℝ) :
    (marginalLeft P).secondMoment (markovRightToLeft P g)
      ≤ (marginalRight P).secondMoment g := by
  have hpoint :
      ∀ x : X,
        markovRightToLeft P g x ^ (2 : ℕ)
          ≤ markovRightToLeft P (fun y : Y => g y ^ (2 : ℕ)) x := by
    intro x
    exact markovRightToLeft_sq_le_markovRightToLeft_sq P hleft g x
  calc
    (marginalLeft P).secondMoment (markovRightToLeft P g)
        =
      (marginalLeft P).avg
        (fun x : X => markovRightToLeft P g x ^ (2 : ℕ)) := rfl
    _ ≤
      (marginalLeft P).avg
        (markovRightToLeft P (fun y : Y => g y ^ (2 : ℕ))) :=
        (marginalLeft P).avg_le_of_pointwise hpoint
    _ =
      (marginalRight P).secondMoment g := by
        rw [marginalLeft_avg_markovRightToLeft P hleft]
        rfl

end FiniteProbabilityMass

end

end Invariance.Mossel
