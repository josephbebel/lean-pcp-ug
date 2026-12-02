import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Reconstructing coefficients with zero fiber sums

Choosing one representative in each fiber allows a coefficient vector
with zero fiber sums to be expressed as differences with those representatives.
-/

namespace ForMathlib

/-- The difference of two coordinates in the same fiber has zero sum in
every fiber. -/
theorem fiberSum_single_sub_single_eq_zero
    {R ι β : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (f : ι → β) {i j : ι} (hij : f i = f j) (b : β) :
    (∑ k, if f k = b then (Pi.single i 1 : ι → R) k - (Pi.single j 1 : ι → R) k else 0)
      = 0 := by
  have hsingle (a : ι) :
      (∑ k, if f k = b then (Pi.single a 1 : ι → R) k else 0) =
        if f a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  calc
    _ = ∑ k, ((if f k = b then (Pi.single i 1 : ι → R) k else 0) -
        (if f k = b then (Pi.single j 1 : ι → R) k else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : f k = b <;> simp [hk]
    _ = 0 := by rw [Finset.sum_sub_distrib, hsingle, hsingle, hij, sub_self]

/-- Move each coefficient to its fiber representative with the opposite
sign. The representative corrections vanish when all fiber sums are zero. -/
theorem linearCombination_single_sub_single_of_fiberSums_eq_zero
    {R ι β : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (f : ι → β) (rep : β → ι) (hrep : ∀ b, f (rep b) = b) (c : ι → R)
    (hzero : ∀ b, (∑ j, if f j = b then c j else 0) = 0) :
    Fintype.linearCombination R
      (fun j => Pi.single j 1 - Pi.single (rep (f j)) 1 : ι → ι → R) c = c := by
  funext k
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]
  suffices h : (∑ j, if k = rep (f j) then c j else 0) = 0 by rw [h, sub_zero]
  by_cases hk : k = rep (f k)
  · have heq (j) : k = rep (f j) ↔ f j = f k := by
      constructor
      · intro hj
        rw [hj, hrep]
      · intro hj
        rw [hj, ← hk]
    simpa only [heq] using hzero (f k)
  · apply Finset.sum_eq_zero
    intro j _
    have hn : k ≠ rep (f j) := by
      intro hj
      apply hk
      have hfj : f k = f j := (congrArg f hj).trans (hrep (f j))
      rwa [hfj]
    rw [ite_eq_right hn]

end ForMathlib
