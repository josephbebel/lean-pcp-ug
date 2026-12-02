import Grassmann.Affine.PrimeField.UnivariateBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Newton basis over prime fields

The one-variable Newton basis polynomials over `ZMod p`, used in the Gregory–Newton expansion
that represents functions of bounded finite-difference degree by polynomials. For `k < p` the
basis polynomial

`∏_{j < k} (X - j) / k!`

has degree at most `k` and evaluates at `x ∈ ZMod p` to the binomial coefficient
`x.val.choose k`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

/-- The `k`th Newton basis polynomial `∏_{j < k} (X - j) · (k!)⁻¹` over `ZMod p`. For `k ≥ p`,
`k! = 0` in `ZMod p`, so it is the zero polynomial. -/
def zmodNewtonBasis (p k : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  (∏ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (j : ZMod p))) *
    Polynomial.C ((k.factorial : ZMod p)⁻¹)

/-- The Newton basis polynomial has ordinary degree at most its index. -/
theorem zmodNewtonBasis_natDegree_le
    (p k : ℕ) [Fact p.Prime] :
    (zmodNewtonBasis p k).natDegree ≤ k := by
  classical
  unfold zmodNewtonBasis
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  refine (Polynomial.natDegree_prod_le (Finset.range k)
    (fun j => Polynomial.X - Polynomial.C (j : ZMod p))).trans ?_
  calc
    (∑ x ∈ Finset.range k,
        (Polynomial.X - Polynomial.C (x : ZMod p)).natDegree) ≤
        ∑ x ∈ Finset.range k, 1 := by
          apply Finset.sum_le_sum
          intro x _hx
          exact Polynomial.natDegree_X_sub_C_le (x : ZMod p)
    _ = k := by simp

/--
For `k < p`, the `k`th Newton basis polynomial evaluates at `x ∈ ZMod p` to
`x.val.choose k`. The hypothesis `k < p` makes `k!` invertible in `ZMod p`.
-/
theorem zmodNewtonBasis_eval
    {p k : ℕ} [Fact p.Prime] (hk : k < p) (x : ZMod p) :
    Polynomial.eval x (zmodNewtonBasis p k) =
      (x.val.choose k : ZMod p) := by
  classical
  unfold zmodNewtonBasis
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hxk : x.val < k
  · have hprod_zero :
        Polynomial.eval x
            (∏ j ∈ Finset.range k,
              (Polynomial.X - Polynomial.C (j : ZMod p))) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hxk)
        (by simp)
    rw [hprod_zero]
    simp [Nat.choose_eq_zero_of_lt hxk]
  · have hkx : k ≤ x.val := Nat.le_of_not_gt hxk
    have hprod :
        Polynomial.eval x
          (∏ j ∈ Finset.range k,
              (Polynomial.X - Polynomial.C (j : ZMod p))) =
          (x.val.descFactorial k : ZMod p) := by
      rw [Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j hj
      have hjle : j ≤ x.val := (Nat.le_of_lt (Finset.mem_range.mp hj)).trans hkx
      calc
        Polynomial.eval x (Polynomial.X - Polynomial.C (j : ZMod p)) =
            x - (j : ZMod p) := by simp
        _ = (x.val : ZMod p) - (j : ZMod p) := by
            rw [ZMod.natCast_zmod_val]
        _ = (x.val - j : ℕ) := by
            rw [Nat.cast_sub hjle]
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
    have hfact_ne : (k.factorial : ZMod p) ≠ 0 :=
      zmod_natCast_factorial_ne_zero (p := p) hk
    rw [Nat.cast_mul]
    calc
      ((k.factorial : ZMod p) * (x.val.choose k : ZMod p)) *
          (k.factorial : ZMod p)⁻¹ =
          (x.val.choose k : ZMod p) *
            ((k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹) := by
            ring
      _ = (x.val.choose k : ZMod p) := by
            rw [mul_inv_cancel₀ hfact_ne, mul_one]

end FiniteDifference

end

end Grassmann.Affine
