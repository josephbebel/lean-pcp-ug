import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Elementary sum bounds for influence terms

Real inequalities used to bound sums of third-moment terms by sums of influences:
`√(x³) ≤ √τ · x` for `0 ≤ x ≤ τ`, its summed form, and `∑ C_i^q ≤ |ι| · B^q` under a pointwise
bound.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real

noncomputable section

namespace InfluenceSumBounds

lemma sqrt_pow_three_le_sqrt_mul_self_of_le
    {τ x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ τ) :
    Real.sqrt (x ^ (3 : ℕ)) ≤ Real.sqrt τ * x := by
  have hsqrt_x3 : Real.sqrt (x ^ (3 : ℕ)) = x * Real.sqrt x := by
    have hx3 : x ^ (3 : ℕ) = (x ^ (2 : ℕ)) * x := by
      simp [pow_succ, mul_assoc]
    have hsqrt_x2 : Real.sqrt (x ^ (2 : ℕ)) = x := by
      simpa [pow_two, abs_of_nonneg hx_nonneg] using (Real.sqrt_sq_eq_abs x)
    calc
      Real.sqrt (x ^ (3 : ℕ))
          = Real.sqrt ((x ^ (2 : ℕ)) * x) := by simp [hx3]
      _ = Real.sqrt (x ^ (2 : ℕ)) * Real.sqrt x := by
            simpa using (Real.sqrt_mul (show 0 ≤ x ^ (2 : ℕ) by positivity) x)
      _ = x * Real.sqrt x := by simp [hsqrt_x2]
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt τ := Real.sqrt_le_sqrt hx_le
  have hmul_le : x * Real.sqrt x ≤ x * Real.sqrt τ := by
    exact mul_le_mul_of_nonneg_left hsqrt_le hx_nonneg
  calc
    Real.sqrt (x ^ (3 : ℕ)) = x * Real.sqrt x := hsqrt_x3
    _ ≤ x * Real.sqrt τ := hmul_le
    _ = Real.sqrt τ * x := by ring

lemma sqrt_mul_pow_three_le_sqrtA_sqrtτ_mul_self
    {A τ x : ℝ}
    (hA_nonneg : 0 ≤ A)
    (hx_nonneg : 0 ≤ x)
    (hx_le : x ≤ τ) :
    Real.sqrt (A * x ^ (3 : ℕ)) ≤ Real.sqrt A * Real.sqrt τ * x := by
  have hsqrt_mul :
      Real.sqrt (A * x ^ (3 : ℕ)) = Real.sqrt A * Real.sqrt (x ^ (3 : ℕ)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Real.sqrt_mul hA_nonneg (x ^ (3 : ℕ)))
  have hsqrt_pow :
      Real.sqrt (x ^ (3 : ℕ)) ≤ Real.sqrt τ * x :=
    sqrt_pow_three_le_sqrt_mul_self_of_le hx_nonneg hx_le
  calc
    Real.sqrt (A * x ^ (3 : ℕ))
        = Real.sqrt A * Real.sqrt (x ^ (3 : ℕ)) := hsqrt_mul
    _ ≤ Real.sqrt A * (Real.sqrt τ * x) := by
          exact mul_le_mul_of_nonneg_left hsqrt_pow (Real.sqrt_nonneg A)
    _ = Real.sqrt A * Real.sqrt τ * x := by ring

lemma sum_le_sqrtA_sqrtτ_mul_sumI_of_pointwise_cuberoot
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A τ T : ℝ} {C I : ι → ℝ}
    (hA_nonneg : 0 ≤ A)
    (hI_nonneg : ∀ i, 0 ≤ I i)
    (hI_le : ∀ i, I i ≤ τ)
    (hSumI : (∑ i, I i) ≤ T)
    (hC_le : ∀ i, C i ≤ Real.sqrt (A * (I i) ^ (3 : ℕ))) :
    (∑ i, C i) ≤ (Real.sqrt A * Real.sqrt τ) * T := by
  have hC_linear :
      ∀ i, C i ≤ Real.sqrt A * Real.sqrt τ * I i := by
    intro i
    exact le_trans (hC_le i)
      (sqrt_mul_pow_three_le_sqrtA_sqrtτ_mul_self hA_nonneg (hI_nonneg i) (hI_le i))
  have hsum :
      (∑ i, C i) ≤ ∑ i, (Real.sqrt A * Real.sqrt τ * I i) := by
    exact Finset.sum_le_sum (fun i _ => hC_linear i)
  have hpull :
      (∑ i, (Real.sqrt A * Real.sqrt τ * I i)) =
        (Real.sqrt A * Real.sqrt τ) * (∑ i, I i) := by
    calc
      (∑ i, (Real.sqrt A * Real.sqrt τ * I i))
          = ∑ i, ((Real.sqrt A * Real.sqrt τ) * I i) := by
              simp [mul_assoc]
      _ = (Real.sqrt A * Real.sqrt τ) * (∑ i, I i) := by
            simpa using
              (Finset.mul_sum (s := Finset.univ) (a := Real.sqrt A * Real.sqrt τ) (f := I)).symm
  have hconst_nonneg : 0 ≤ Real.sqrt A * Real.sqrt τ := by
    exact mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg τ)
  calc
    (∑ i, C i) ≤ ∑ i, (Real.sqrt A * Real.sqrt τ * I i) := hsum
    _ = (Real.sqrt A * Real.sqrt τ) * (∑ i, I i) := hpull
    _ ≤ (Real.sqrt A * Real.sqrt τ) * T := by
          exact mul_le_mul_of_nonneg_left hSumI hconst_nonneg

lemma sum_rpow_le_card_mul_rpow_of_nonneg
    {ι : Type*} [Fintype ι]
    {C : ι → ℝ} {B q : ℝ}
    (hC_nonneg : ∀ i : ι, 0 ≤ C i)
    (hC_le : ∀ i : ι, C i ≤ B)
    (hq_nonneg : 0 ≤ q) :
    (∑ i : ι, (C i) ^ q) ≤ (Fintype.card ι : ℝ) * B ^ q := by
  have hpoint : ∀ i : ι, (C i) ^ q ≤ B ^ q := by
    intro i
    exact Real.rpow_le_rpow (hC_nonneg i) (hC_le i) hq_nonneg
  calc
    (∑ i : ι, (C i) ^ q) ≤ ∑ _i : ι, B ^ q := by
      exact Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (Fintype.card ι : ℝ) * B ^ q := by simp

end InfluenceSumBounds

end
