import Slice.SymmetricGroup.PBiased.LinearLowerBound
import Slice.SymmetricGroup.PBiased.PatternBounds

/-!
# Comparison with the biased moment for individual pattern layers

The no-singleton layer and the minimum-support singleton layer each
admit explicit bounds in terms of the fourth moment of the biased lift.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
open Slice.SymmetricGroup.AnalyticContraction

noncomputable section

/-- The fourth moment at `p = 1/n` of the lift of the absolute coefficients. -/
def absolutePBiasedLiftFourthMoment {d n : ℕ} (a : CoefficientArray d n) : ℝ :=
  ∑ x : Fin (n * n) → Bool, Boolean.MultilinearPoly.cubeWeight (n * n) (1 / (n : ℝ)) x *
    symmetricGroupPBiasedLift (1 / (n : ℝ)) (fun S T => |a S T|) x ^ 4

/-- Transfer any upper bound through the no-singleton mass to a bound
through the biased moment, with explicit scale factor. -/
theorem le_mul_absolutePBiasedLiftFourthMoment_of_le_pairConfigNoSingleton_sum
    {d n : ℕ} (hn : 4 ≤ n) (hdn : 4 * d < n) (a : CoefficientArray d n)
    {A K : ℝ} (hK : 0 ≤ K)
    (hA : A ≤ K * ∑ c ∈ pairConfigNoSingleton d n,
      ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|) :
    A ≤ (K / (1 - 4 * (d : ℝ) / n)) * absolutePBiasedLiftFourthMoment a := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < 1 - 4 * (d : ℝ) / n := by
    rw [sub_pos, div_lt_one₀ hn₀]
    exact_mod_cast hdn
  have hlower := symmetricGroupPBiasedLift_fourth_moment_ge_one_div_linear
    hn (fun S T => |a S T|) (fun S T => abs_nonneg (a S T))
  have hmass : (∑ c ∈ pairConfigNoSingleton d n,
        ((n : ℝ) ^ #(pairConfigSupport c))⁻¹ * ∏ r : Fin 4, |a (c r).1 (c r).2|)
      ≤ absolutePBiasedLiftFourthMoment a / (1 - 4 * (d : ℝ) / n) := by
    apply (le_div_iff₀ hden).2
    rw [mul_comm]
    exact hlower
  exact hA.trans ((mul_le_mul_of_nonneg_left hmass hK).trans_eq (by ring))

theorem four_mul_degree_lt_of_quadratic_bound {d n : ℕ} (hn : 0 < n)
    (hsize : 32 * d ^ 2 ≤ n) : 4 * d < n := by
  by_cases hd : d = 0
  · simp [hd, hn]
  have hd' : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hdd : d ≤ d ^ 2 := by simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left d hd'
  calc
    4 * d < 32 * d := by omega
    _ ≤ 32 * d ^ 2 := Nat.mul_le_mul_left _ hdd
    _ ≤ n := hsize

/-- The no-singleton part of the permutation fourth moment is controlled
by the biased fourth moment. -/
theorem nonsingleton_pattern_sum_abs_le_pBiasedLift_fourthMoment
    {d n : ℕ} (hn : 4 ≤ n) (hsize : 32 * d ^ 2 ≤ n)
    (a : CoefficientArray d n) [Fintype (Setoid (Fin 4 × Fin d))] :
    |∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin d))).filter
      (fun p => ¬∃ r₀ j₀, ∀ r j,
        Quotient.mk p (r, j) = Quotient.mk p (r₀, j₀) → r = r₀ ∧ j = j₀),
      ((Nat.factorial (n - Fintype.card (Quotient p)) : ℝ) / Nat.factorial n) *
      ∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
        rawCoefficient a (fun j => u (Quotient.mk p (r, j)))
          (fun j => v (Quotient.mk p (r, j)))| ≤
    ((1 + 32 * (d : ℝ) ^ 2 / n) / (1 - 4 * (d : ℝ) / n)) *
      absolutePBiasedLiftFourthMoment a := by
  have hn₀ : 0 < n := by omega
  exact le_mul_absolutePBiasedLiftFourthMoment_of_le_pairConfigNoSingleton_sum
    hn (four_mul_degree_lt_of_quadratic_bound hn₀ hsize) a (by positivity)
      (nonsingleton_pattern_sum_abs_le_noSingleton_sum hn₀ hsize a)

/-- The same biased moment bounds the minimum-support singleton layer
for a normalized coefficient array. -/
theorem minimal_singleton_pattern_sum_le_pBiasedLift_fourthMoment
    (k n : ℕ) (hsize : 32 * (k + 1) ^ 2 ≤ n)
    (a : CoefficientArray (k + 1) n) (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin (k + 1)))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin (k + 1)))).filter
        (fun p => Fintype.card (Quotient p) = k + 2 ∧
          ∃ r₀ j₀, ∀ r j,
            Quotient.mk p (r, j) = Quotient.mk p (r₀, j₀) → r = r₀ ∧ j = j₀),
      ((Nat.factorial (n - Fintype.card (Quotient p)) : ℝ) / Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
          rawCoefficient a (fun j => u (Quotient.mk p (r, j)))
            (fun j => v (Quotient.mk p (r, j)))|) ≤
    ((2 * (Fintype.card (Setoid (Fin 4 × Fin (k + 1))) : ℝ) / n) /
      (1 - 4 * ((k + 1 : ℕ) : ℝ) / n)) * absolutePBiasedLiftFourthMoment a := by
  have hk : 1 ≤ (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hn : 4 ≤ n := by omega
  exact le_mul_absolutePBiasedLiftFourthMoment_of_le_pairConfigNoSingleton_sum
    hn (four_mul_degree_lt_of_quadratic_bound (by omega) hsize) a (by positivity)
      (minimal_singleton_pattern_sum_le k n hsize a ha)

/-- The high-support singleton layer also has an explicit biased moment
bound for a normalized coefficient array. -/
theorem highSupport_pattern_sum_le_pBiasedLift_fourthMoment
    (k n : ℕ) (hsize : 32 * (k + 1) ^ 2 ≤ n)
    (a : CoefficientArray (k + 1) n) (ha : IsNormalizedRepresentation a)
    [Fintype (Setoid (Fin 4 × Fin (k + 1)))] :
    (∑ p ∈ (univ : Finset (Setoid (Fin 4 × Fin (k + 1)))).filter
        (fun p => 2 * (k + 1) + 1 ≤ Fintype.card (Quotient p)),
      ((Nat.factorial (n - Fintype.card (Quotient p)) : ℝ) / Nat.factorial n) *
        |∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n,
          ∏ r, rawCoefficient a
            (fun j => u (Quotient.mk p (r, j))) (fun j => v (Quotient.mk p (r, j)))|) ≤
    (((((4 * (k + 1) : ℕ) : ℝ) ^ (4 * (k + 1)) * (2 : ℝ) ^ ((4 * (k + 1)) ^ 2 + 1)) / n) /
      (1 - 4 * ((k + 1 : ℕ) : ℝ) / n)) * absolutePBiasedLiftFourthMoment a := by
  have hk : 1 ≤ (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hn : 4 ≤ n := by omega
  refine le_mul_absolutePBiasedLiftFourthMoment_of_le_pairConfigNoSingleton_sum
    hn (four_mul_degree_lt_of_quadratic_bound (by omega) hsize) a (by positivity) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact highSupport_pattern_sum_le_noSingleton hsize a ha

end

end Slice.SymmetricGroup
