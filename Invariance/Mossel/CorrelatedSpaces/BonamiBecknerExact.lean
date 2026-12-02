import Invariance.Mossel.CorrelatedSpaces.BonamiBeckner

/-!
# The Bonami–Beckner correlated pair has maximal correlation exactly `ρ`

`Invariance.Mossel.CorrelatedSpaces.BonamiBeckner` proves that the finite
Bonami–Beckner joint law (a pair that is equal with probability `ρ` and independent otherwise)
has maximal correlation at most `ρ`.  This file proves the matching lower bound: if the base
probability space has a centered observable with positive second moment (for instance, two
distinct atoms of positive mass), the joint law has maximal correlation at most `τ` exactly when
`ρ ≤ τ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem pairMaximalCorrelationAtMost_mono
    {X Y : Type*} [Fintype X] [Fintype Y]
    {P : FiniteProbabilityMass (X × Y)} {ρ τ : ℝ}
    (hP : P.PairMaximalCorrelationAtMost ρ) (hρτ : ρ ≤ τ) :
    P.PairMaximalCorrelationAtMost τ := by
  intro A B hA hB
  have hbase := hP A B hA hB
  have hprod_nonneg :
      0 ≤ Real.sqrt (P.leftSecondMoment A) *
        Real.sqrt (P.rightSecondMoment B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact hbase.trans (mul_le_mul_of_nonneg_right hρτ hprod_nonneg)

/--
A finite probability space with two distinct atoms of positive mass has a centered observable
with positive second moment.
-/
theorem exists_centered_secondMoment_pos_of_two_positive_atoms
    (P : FiniteProbabilityMass Ω) {a b : Ω}
    (hab : a ≠ b) (ha : 0 < P.weight a) (hb : 0 < P.weight b) :
    ∃ f : Ω → ℝ, P.avg f = 0 ∧ 0 < P.secondMoment f := by
  classical
  let f : Ω → ℝ :=
    fun x : Ω =>
      (if x = a then P.weight b else 0) -
        if x = b then P.weight a else 0
  refine ⟨f, ?_, ?_⟩
  · have hleft :
        (∑ x : Ω, P.weight x * (if x = a then P.weight b else 0))
          = P.weight a * P.weight b := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _hx hxa
        simp [hxa]
      · intro ha_not_mem
        exact False.elim (ha_not_mem (Finset.mem_univ a))
    have hright :
        (∑ x : Ω, P.weight x * (if x = b then P.weight a else 0))
          = P.weight b * P.weight a := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _hx hxb
        simp [hxb]
      · intro hb_not_mem
        exact False.elim (hb_not_mem (Finset.mem_univ b))
    unfold Probability.FiniteProbabilityMass.avg f
    calc
      (∑ x : Ω,
          P.weight x *
            ((if x = a then P.weight b else 0) -
              if x = b then P.weight a else 0))
          =
        (∑ x : Ω, P.weight x * (if x = a then P.weight b else 0)) -
          ∑ x : Ω, P.weight x * (if x = b then P.weight a else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          ring
      _ = 0 := by
          rw [hleft, hright]
          ring
  · have hfa : f a = P.weight b := by
      simp [f, hab]
    have hterm_pos : 0 < P.weight a * f a ^ (2 : ℕ) := by
      rw [hfa]
      exact mul_pos ha (sq_pos_of_ne_zero hb.ne')
    unfold Probability.FiniteProbabilityMass.secondMoment
      Probability.FiniteProbabilityMass.avg
    exact hterm_pos.trans_le
      (Finset.single_le_sum
        (fun x _hx => mul_nonneg (P.nonneg x) (sq_nonneg (f x)))
        (Finset.mem_univ a))

/--
If `f` is centered with positive second moment and `τ < ρ`, the Bonami–Beckner joint law does not
have maximal correlation at most `τ`: the pair `(f, f)` has correlation ratio exactly `ρ`.
-/
theorem bonamiBecknerJoint_not_pairMaximalCorrelationAtMost_lt
    (P : FiniteProbabilityMass Ω) {ρ τ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : Ω → ℝ} (hf_mean : P.avg f = 0)
    (hf_second_pos : 0 < P.secondMoment f)
    (hτρ : τ < ρ) :
    ¬ (bonamiBecknerJoint P ρ hρ0 hρ1).PairMaximalCorrelationAtMost τ := by
  intro hmax
  have hf_left :
      (bonamiBecknerJoint P ρ hρ0 hρ1).leftAvg f = 0 := by
    rw [bonamiBecknerJoint_leftAvg P hρ0 hρ1 f]
    exact hf_mean
  have hf_right :
      (bonamiBecknerJoint P ρ hρ0 hρ1).rightAvg f = 0 := by
    rw [bonamiBecknerJoint_rightAvg P hρ0 hρ1 f]
    exact hf_mean
  have hbound := hmax f f hf_left hf_right
  have hsecond_nonneg : 0 ≤ P.secondMoment f :=
    P.secondMoment_nonneg f
  have hsqrt_mul :
      Real.sqrt (P.secondMoment f) * Real.sqrt (P.secondMoment f)
        = P.secondMoment f := by
    rw [← sq, Real.sq_sqrt hsecond_nonneg]
  rw [bonamiBecknerJoint_pairProductAvg_centered P hρ0 hρ1 hf_mean hf_mean] at hbound
  rw [bonamiBecknerJoint_leftSecondMoment P hρ0 hρ1 f] at hbound
  rw [bonamiBecknerJoint_rightSecondMoment P hρ0 hρ1 f] at hbound
  rw [hsqrt_mul] at hbound
  have havg_mul :
      P.avg (fun x : Ω => f x * f x) = P.secondMoment f := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    refine congrArg P.avg ?_
    funext x
    ring
  rw [havg_mul] at hbound
  rw [abs_of_nonneg (mul_nonneg hρ0 hsecond_nonneg)] at hbound
  nlinarith

/--
If the base space has a centered observable with positive second moment, the Bonami–Beckner joint
law with parameter `ρ ∈ [0, 1]` has maximal correlation at most `τ` if and only if `ρ ≤ τ`.
-/
theorem bonamiBecknerJoint_pairMaximalCorrelationAtMost_iff
    (P : FiniteProbabilityMass Ω) {ρ τ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hnontrivial :
      ∃ f : Ω → ℝ, P.avg f = 0 ∧ 0 < P.secondMoment f) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).PairMaximalCorrelationAtMost τ ↔
      ρ ≤ τ := by
  constructor
  · intro hmax
    rcases hnontrivial with ⟨f, hf_mean, hf_second_pos⟩
    by_contra hnot
    exact bonamiBecknerJoint_not_pairMaximalCorrelationAtMost_lt
      P hρ0 hρ1 hf_mean hf_second_pos (lt_of_not_ge hnot) hmax
  · intro hρτ
    exact pairMaximalCorrelationAtMost_mono
      (bonamiBecknerJoint_pairMaximalCorrelationAtMost P hρ0 hρ1) hρτ

/--
The Bonami–Beckner joint law with parameter `ρ ∈ [0, 1]` over a base law with two distinct atoms of
positive mass has maximal correlation at most `τ` if and only if `ρ ≤ τ`.
-/
theorem bonamiBecknerJoint_pairMaximalCorrelationAtMost_iff_of_two_positive_atoms
    (P : FiniteProbabilityMass Ω) {ρ τ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {a b : Ω} (hab : a ≠ b)
    (ha : 0 < P.weight a) (hb : 0 < P.weight b) :
    (bonamiBecknerJoint P ρ hρ0 hρ1).PairMaximalCorrelationAtMost τ ↔
      ρ ≤ τ := by
  exact bonamiBecknerJoint_pairMaximalCorrelationAtMost_iff
    P hρ0 hρ1
    (exists_centered_secondMoment_pos_of_two_positive_atoms P hab ha hb)

end FiniteProbabilityMass

end

end Invariance.Mossel
