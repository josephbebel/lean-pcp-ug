import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Boolean.Polynomial.LindebergSwap
import Slice.Harmonic.Derivative
open Finset

/-!
# `polySplitB` is a discrete derivative

For a multilinear polynomial `p`, the coefficient `polySplitB p k x` of `x_k` in the Lindeberg
split `p(x) = polySplitA p k x + polySplitB p k x · x_k` is the evaluation at `x` of the
discrete-derivative polynomial `discreteDerivativePoly p k`
(`polySplitB_eq_discreteDerivativePoly_eval`). This identity lets the Lindeberg error terms of the
invariance principle of Filmus, Kindler, Mossel and Wimmer be bounded by influences.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real

namespace Lindeberg
open Boolean Boolean.Lindeberg Slice

open scoped BigOperators

/-- `polySplitB p k x = ∑_{S ∋ k} p̂(S) ∏_{i ∈ S \ {k}} x_i` equals the evaluation at `x` of the
discrete derivative `discreteDerivativePoly p k`. -/
lemma polySplitB_eq_discreteDerivativePoly_eval {n : ℕ} (p : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    polySplitB p k x = (discreteDerivativePoly p k).eval x := by
  classical
  -- Both sides are the same sum, by the bijection `T ↦ insert k T` between `k ∉ T` and `k ∈ S`.
  have hL :
      polySplitB p k x =
        Finset.sum
            (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => k ∈ S)))
            (fun S => p.coeff S * ∏ i ∈ S.erase k, x i) := by
    simp [polySplitB, Finset.sum_filter, ite_mul, zero_mul]
  have hR :
      (discreteDerivativePoly p k).eval x =
        Finset.sum
            (((Finset.univ : Finset (Finset (Fin n))).filter (fun T => k ∉ T)))
            (fun T => p.coeff (insert k T) * ∏ i ∈ T, x i) := by
    unfold discreteDerivativePoly MultilinearPoly.eval
    simp [Finset.sum_filter, ite_mul, zero_mul]
  rw [hL, hR]
  -- Bijection between `{T | k ∉ T}` and `{S | k ∈ S}` given by `insert k`.
  symm
  refine Finset.sum_bij' (fun T _ => insert k T) (fun S _ => S.erase k) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact Finset.mem_insert_self k T
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.notMem_erase k S
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.erase_insert hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp [Finset.erase_insert hT]

end Lindeberg

end Invariance.FKMW
