import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Bounds from the coordinates of a multilinear form

For a real multilinear form on finite coordinate spaces, a bound on its values at
tuples of basis vectors controls its value on arbitrary inputs by the product of
their coordinate ℓ¹ norms.
-/

namespace ForMathlib

open scoped BigOperators

theorem abs_multilinear_apply_le_prod_sum_abs {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : ι => κ → ℝ) ℝ) (C : ℝ)
    (hC : ∀ a : ι → κ, |T (fun i => Pi.single (a i) 1)| ≤ C)
    (x : ι → κ → ℝ) :
    |T x| ≤ C * ∏ i : ι, ∑ j : κ, |x i j| := by
  classical
  let e := Pi.basisFun ℝ κ
  have hcoords : (fun i => ∑ j, x i j • e j) = x := by
    funext i
    simpa only [e, Pi.basisFun_repr] using e.sum_repr (x i)
  have hexpand : T x = ∑ a : ι → κ, (∏ i, x i (a i)) * T (fun i => Pi.single (a i) 1) := by
    calc
      T x = T (fun i => ∑ j, x i j • e j) := congrArg (fun y => T y) hcoords.symm
      _ = ∑ a : ι → κ, T (fun i => x i (a i) • e (a i)) :=
        T.map_sum (fun i j => x i j • e j)
      _ = _ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simpa only [RingHom.id_apply, smul_eq_mul, e, Pi.basisFun_apply] using
          T.map_smul_univ (fun i => x i (a i)) (fun i => e (a i))
  rw [hexpand]
  calc
    _ ≤ ∑ a : ι → κ, |(∏ i, x i (a i)) * T (fun i => Pi.single (a i) 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι → κ, C * ∏ i, |x i (a i)| := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, Finset.abs_prod, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC a) (Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Fintype.prod_sum]

end ForMathlib
