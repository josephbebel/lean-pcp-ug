import Invariance.Mossel.Truncation.Expectation

/-!
# Moment bounds for expected truncation tails

This file bounds the expected tails from the proof of Mossel's Theorem 4.2 by coordinate second
moments, using Cauchy-Schwarz: the `ζ` tail `E ∑ᵢ(|aᵢbᵢ|+bᵢ²)` by
`∑ᵢ (√E[aᵢ²] √E[bᵢ²] + E[bᵢ²])`, and the `χ` tail `E ∑ᵢ |bᵢ|` by `∑ᵢ √E[bᵢ²]`. Composed with the
expectation estimates of `Invariance.Mossel.Truncation.Expectation`, this bounds the change of
`E ζ` and `E χ` under adding a tail `b` in terms of the second moments of `b`, which are small
when `b` is the high-degree part of a function.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

theorem avg_finset_sum {ι : Type*} (P : FiniteProbabilityMass Ω)
    (s : Finset ι) (F : Ω → ι → ℝ) :
    P.avg (fun ω : Ω => ∑ i ∈ s, F ω i)
      = ∑ i ∈ s, P.avg (fun ω : Ω => F ω i) := by
  classical
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * ∑ i ∈ s, F ω i)
        = ∑ ω : Ω, ∑ i ∈ s, P.weight ω * F ω i := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ ω : Ω, P.weight ω * F ω i := by
        rw [Finset.sum_comm]

theorem secondMoment_abs (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.secondMoment (fun ω : Ω => |f ω|) = P.secondMoment f := by
  unfold Probability.FiniteProbabilityMass.secondMoment
    Probability.FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  simp [sq_abs]

theorem avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
    (P : FiniteProbabilityMass Ω) (f g : Ω → ℝ) :
    P.avg (fun ω : Ω => |f ω * g ω|)
      ≤ Real.sqrt (P.secondMoment f) * Real.sqrt (P.secondMoment g) := by
  have hcs :=
    P.abs_avg_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment
      (fun ω : Ω => |f ω|) (fun ω : Ω => |g ω|)
  have hnon :
      0 ≤ P.avg (fun ω : Ω => |f ω| * |g ω|) := by
    exact P.avg_nonneg fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hleft :
      P.avg (fun ω : Ω => |f ω * g ω|)
        = P.avg (fun ω : Ω => |f ω| * |g ω|) := by
    unfold Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    simp [abs_mul]
  rw [hleft]
  rw [abs_of_nonneg hnon] at hcs
  simpa [secondMoment_abs P f, secondMoment_abs P g] using hcs

theorem avg_abs_le_sqrt_secondMoment
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => |f ω|)
      ≤ Real.sqrt (P.secondMoment f) := by
  have h :=
    avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment P
      (fun _ω : Ω => (1 : ℝ)) f
  have hone : P.secondMoment (fun _ω : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    rw [Probability.FiniteProbabilityMass.avg_const]
    norm_num
  simpa [hone] using h

/--
The expected tail for `ζ` is bounded by coordinate second moments:
`E ∑ᵢ(|aᵢbᵢ|+bᵢ²) ≤ ∑ᵢ (√E[aᵢ²] √E[bᵢ²] + E[bᵢ²])`.
-/
theorem avg_sum_abs_mul_add_sq_tail_le_secondMoments
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (a b : Ω → Fin k → ℝ) :
    P.avg (fun ω : Ω =>
        ∑ i : Fin k, (|a ω i * b ω i| + b ω i ^ (2 : ℕ)))
      ≤
    ∑ i : Fin k,
      (Real.sqrt (P.secondMoment fun ω : Ω => a ω i) *
          Real.sqrt (P.secondMoment fun ω : Ω => b ω i) +
        P.secondMoment fun ω : Ω => b ω i) := by
  rw [avg_finset_sum]
  exact Finset.sum_le_sum fun i _hi => by
    rw [Probability.FiniteProbabilityMass.avg_add]
    have hmul :=
      avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment P
        (fun ω : Ω => a ω i) (fun ω : Ω => b ω i)
    have hsq :
        P.avg (fun ω : Ω => b ω i ^ (2 : ℕ))
          = P.secondMoment (fun ω : Ω => b ω i) := by
      rfl
    linarith

/--
Moment form of the expected `ζ` tail perturbation bound: if `a + b` lies in `[0,1]^k` pointwise,
then `|E ζ(a+b) - E ζ(a)| ≤ ∑ᵢ (√E[aᵢ²] √E[bᵢ²] + E[bᵢ²])`.
-/
theorem abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (a b : Ω → Fin k → ℝ)
    (hmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ a ω i + b ω i ∧ a ω i + b ω i ≤ 1) :
    |P.avg (fun ω : Ω => trunc (fun i : Fin k => a ω i + b ω i)) -
        P.avg (fun ω : Ω => trunc (a ω))|
      ≤
    ∑ i : Fin k,
      (Real.sqrt (P.secondMoment fun ω : Ω => a ω i) *
          Real.sqrt (P.secondMoment fun ω : Ω => b ω i) +
        P.secondMoment fun ω : Ω => b ω i) := by
  exact (abs_avg_trunc_add_sub_avg_trunc_le_avg_tail P a b hmem).trans
    (avg_sum_abs_mul_add_sq_tail_le_secondMoments P a b)

/-- The expected tail for `χ` is bounded by coordinate second moments:
`E ∑ᵢ |bᵢ| ≤ ∑ᵢ √E[bᵢ²]`. -/
theorem avg_sum_abs_tail_le_sum_sqrt_secondMoments
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (b : Ω → Fin k → ℝ) :
    P.avg (fun ω : Ω => ∑ i : Fin k, |b ω i|)
      ≤ ∑ i : Fin k, Real.sqrt (P.secondMoment fun ω : Ω => b ω i) := by
  rw [avg_finset_sum]
  exact Finset.sum_le_sum fun i _hi =>
    avg_abs_le_sqrt_secondMoment P (fun ω : Ω => b ω i)

/--
Moment form of the expected `χ` tail perturbation bound:
`|E χ(a+b) - E χ(a)| ≤ ∑ᵢ √E[bᵢ²]`.
-/
theorem abs_avg_truncProd_add_sub_avg_truncProd_le_secondMoment_tail
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (a b : Ω → Fin k → ℝ) :
    |P.avg (fun ω : Ω => truncProd (fun i : Fin k => a ω i + b ω i)) -
        P.avg (fun ω : Ω => truncProd (a ω))|
      ≤ ∑ i : Fin k, Real.sqrt (P.secondMoment fun ω : Ω => b ω i) := by
  exact (abs_avg_truncProd_add_sub_avg_truncProd_le_avg_tail P a b).trans
    (avg_sum_abs_tail_le_sum_sqrt_secondMoments P b)

end FiniteProbabilityMass

end

end Invariance.Mossel
