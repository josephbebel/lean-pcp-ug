import ForMathlib.Algebra.Order.ProductDeficit
import Slice.SymmetricGroup.PBiased.Multiplicity

/-!
# A linear loss bound for the biased permutation lift

A support coordinate of multiplicity `m` costs at most `mp` relative to
the weight `p`. The deficits sum to `4dp` over the whole configuration,
giving the lower factor `1 - 4dp`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

theorem pBiasedCentralMoment_ge_mul_one_sub_mul {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₄ : 4 * p ≤ 1) {m : ℕ} (hm₂ : 2 ≤ m) (hm₄ : m ≤ 4) :
    p * (1 - (m : ℝ) * p) ≤ pBiasedCentralMoment p m := by
  interval_cases m
  · rw [pBiasedCentralMoment_two]
    push_cast
    nlinarith only [sq_nonneg p]
  · rw [pBiasedCentralMoment_three]
    push_cast
    nlinarith only [pow_nonneg hp₀ 3]
  · rw [pBiasedCentralMoment_four]
    push_cast
    have h := mul_nonneg (pow_nonneg hp₀ 3) (by linarith : 0 ≤ 2 - p)
    nlinarith only [h]

/-- Bound the joint moment by the product of the reference weights and a
single factor for the total multiplicity. -/
theorem linear_loss_mul_pow_card_pairConfigSupport_le_prod
    {d n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₄ : 4 * p ≤ 1)
    {c : PairConfig d n} (hc : c ∈ pairConfigNoSingleton d n) :
    (1 - 4 * (d : ℝ) * p) * p ^ #(pairConfigSupport c)
      ≤ ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
  classical
  let S := pairConfigSupport c
  have hupper (q : Fin (n * n)) : (pairConfigMult c q : ℝ) * p ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast pairConfigMult_le_four c q) hp₀).trans hp₄
  have hcount : (∑ q ∈ S, (pairConfigMult c q : ℝ)) = 4 * (d : ℝ) := by
    exact_mod_cast sum_pairConfigMult_support c
  have hprod := ForMathlib.one_sub_sum_le_prod S (fun q => (pairConfigMult c q : ℝ) * p)
    (fun q _ => mul_nonneg (Nat.cast_nonneg _) hp₀) (fun q _ => hupper q)
  rw [← sum_mul, hcount] at hprod
  calc
    _ ≤ (∏ q ∈ S, (1 - (pairConfigMult c q : ℝ) * p)) * p ^ S.card :=
      mul_le_mul_of_nonneg_right hprod (pow_nonneg hp₀ _)
    _ = ∏ q ∈ S, p * (1 - (pairConfigMult c q : ℝ) * p) := by
      rw [prod_mul_distrib, prod_const, mul_comm]
    _ ≤ ∏ q ∈ S, pBiasedCentralMoment p (pairConfigMult c q) := by
      refine prod_le_prod₀ (fun q _ => mul_nonneg hp₀ (sub_nonneg.mpr (hupper q))) ?_
      intro q hq
      have h0 := (mem_pairConfigSupport c q).mp hq
      have h1 := (mem_pairConfigNoSingleton.mp hc) q
      exact pBiasedCentralMoment_ge_mul_one_sub_mul hp₀ hp₄ (by omega)
        (pairConfigMult_le_four c q)
    _ = _ := by
      refine prod_subset (subset_univ S) fun q _ hq => ?_
      have h0 : pairConfigMult c q = 0 := Classical.not_not.mp (mt
        (mem_pairConfigSupport c q).mpr hq)
      rw [h0, pBiasedCentralMoment_zero]

/-- Fourth-moment lower bound for nonnegative coefficients with a loss at
most `4dp` relative to the no-singleton sum weighted by `p` per coordinate. -/
theorem symmetricGroupPBiasedLift_fourth_moment_ge_linear
    {d n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₄ : 4 * p ≤ 1)
    (a : CoefficientArray d n) (ha : ∀ S T, 0 ≤ a S T) :
    (1 - 4 * (d : ℝ) * p) *
        (∑ c ∈ pairConfigNoSingleton d n,
          p ^ #(pairConfigSupport c) * ∏ r : Fin 4, a (c r).1 (c r).2)
      ≤ ∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) p x *
          symmetricGroupPBiasedLift p a x ^ 4 := by
  classical
  rw [sum_cubeWeight_mul_symmetricGroupPBiasedLift_pow_four, mul_sum]
  have hcoef (c : PairConfig d n) : 0 ≤ ∏ r : Fin 4, a (c r).1 (c r).2 :=
    prod_nonneg fun r _ => ha _ _
  calc
    _ ≤ ∑ c ∈ pairConfigNoSingleton d n,
        (∏ r : Fin 4, a (c r).1 (c r).2) *
          ∏ q : Fin (n * n), pBiasedCentralMoment p (pairConfigMult c q) := by
      refine sum_le_sum fun c hc => ?_
      rw [← mul_assoc, mul_comm (∏ r : Fin 4, a (c r).1 (c r).2) _]
      exact mul_le_mul_of_nonneg_right
        (linear_loss_mul_pow_card_pairConfigSupport_le_prod hp₀ hp₄ hc) (hcoef c)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => ?_
      exact mul_nonneg (hcoef c) (prod_pBiasedCentralMoment_nonneg hp₀ (by linarith) c)

/-- At `p = 1/n`, the fourth-moment lower bound loses at most `4d/n`. -/
theorem symmetricGroupPBiasedLift_fourth_moment_ge_one_div_linear
    {d n : ℕ} (hn : 4 ≤ n) (a : CoefficientArray d n) (ha : ∀ S T, 0 ≤ a S T) :
    (1 - 4 * (d : ℝ) / n) *
        (∑ c ∈ pairConfigNoSingleton d n,
          ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, a (c r).1 (c r).2)
      ≤ ∑ x : Fin (n * n) → Bool,
          Boolean.MultilinearPoly.cubeWeight (n * n) (1 / (n : ℝ)) x *
            symmetricGroupPBiasedLift (1 / (n : ℝ)) a x ^ 4 := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp₄ : 4 * (1 / (n : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one₀ hn₀]
    exact_mod_cast hn
  simpa only [div_eq_mul_inv, one_mul, inv_pow] using
    symmetricGroupPBiasedLift_fourth_moment_ge_linear (one_div_nat_nonneg n) hp₄ a ha

end

end Slice.SymmetricGroup
