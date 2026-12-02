import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Uniform linear bounds for a finite family of deficits

In a finite family, a uniform linear penalty can dominate any fixed bound
on all the positive deficits.
-/

namespace ForMathlib

open scoped BigOperators

/-- A nonnegative constant times any positive deficit in a finite family dominates the
given bound. The index type can be empty, and deficits equal to zero are permitted. -/
theorem exists_le_mul_of_pos_on_finite {ι R : Type*} [Fintype ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (deficit : ι → R) (hdeficit : ∀ i, 0 ≤ deficit i) {B : R} (hB : 0 ≤ B) :
    ∃ C : R, 0 ≤ C ∧ ∀ i, 0 < deficit i → B ≤ C * deficit i := by
  classical
  refine ⟨∑ i, B / deficit i, Finset.sum_nonneg (fun i _ => div_nonneg hB (hdeficit i)), ?_⟩
  intro i hi
  apply (div_le_iff₀ hi).mp
  exact Finset.single_le_sum (fun j _ => div_nonneg hB (hdeficit j)) (Finset.mem_univ i)

end ForMathlib
