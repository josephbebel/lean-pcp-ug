import Mathlib
import Boolean.Polynomial.Basic

/-!
# Restriction of a multilinear polynomial to a line

A multilinear polynomial of degree at most `d`, restricted to a line `t ↦ a + t v`, is a real
polynomial in `t` of degree at most `d` (`exists_line_poly`).
-/

namespace Gaussian
section
namespace CarberyWright
open Boolean

open Polynomial

noncomputable section

/-- The affine factor `a + v X` has degree at most one. -/
theorem natDegree_affine_factor_le (a v : ℝ) : (C a + C v * X : ℝ[X]).natDegree ≤ 1 := by
  compute_degree

/-- A product of `|S|` affine factors has degree at most `|S|`. -/
theorem natDegree_prod_affine_le {n : ℕ} (S : Finset (Fin n)) (a v : Fin n → ℝ) :
    (∏ i ∈ S, (C (a i) + C (v i) * X : ℝ[X])).natDegree ≤ S.card := by
  calc (∏ i ∈ S, (C (a i) + C (v i) * X : ℝ[X])).natDegree
      ≤ ∑ i ∈ S, (C (a i) + C (v i) * X : ℝ[X]).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => natDegree_affine_factor_le _ _
    _ = S.card := by simp

/-- A multilinear polynomial of degree at most `d` restricted to a line is a real polynomial of
degree at most `d`. -/
theorem exists_line_poly {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hq : q.hasDegreeAtMost d)
    (a v : Fin n → ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t : ℝ, q.eval (a + t • v) = P.eval t := by
  refine ⟨∑ S : Finset (Fin n), C (q.coeff S) * ∏ i ∈ S, (C (a i) + C (v i) * X), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    by_cases hS : d < S.card
    · simp [hq S hS]
    · push Not at hS
      exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_affine_le S a v).trans hS)
  · intro t
    simp only [MultilinearPoly.eval, eval_finsetSum, eval_mul, eval_C, eval_prod, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

end

end CarberyWright
end
end Gaussian
