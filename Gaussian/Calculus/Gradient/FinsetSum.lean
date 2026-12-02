import Gaussian.OU.Differentiation.Block

/-!
# Coordinate gradient of a finite sum

The coordinate gradient `gradient'` is additive over a finite sum of functions that are
differentiable at the point.
-/

open Finset

namespace Gaussian

open BigOperators Real

/-- If every `A i` (`i ∈ s`) is differentiable at `x`, the `j`-th coordinate gradient of
`∑ i ∈ s, A i` at `x` is the sum of the `j`-th coordinate gradients of the `A i`. -/
lemma gradient_finset_sum {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n)
    (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) x) :
    gradient' (fun x' => s.sum (fun i => A i x')) x j =
      s.sum (fun i => gradient' (A i) x j) := by
  classical
  have hfun :
      (fun x' => s.sum (fun i => A i x')) = (∑ i ∈ s, A i) := by
    ext x'
    simp [Finset.sum_apply]
  have hdiff : DifferentiableAt ℝ (∑ i ∈ s, A i) x :=
    DifferentiableAt.sum (u := s) (A := A) (x := x) hA
  have hfderiv :
      fderiv ℝ (∑ i ∈ s, A i) x = ∑ i ∈ s, fderiv ℝ (A i) x :=
    fderiv_sum (u := s) (A := A) (x := x) hA
  calc
    gradient' (fun x' => s.sum (fun i => A i x')) x j
        = gradient' (∑ i ∈ s, A i) x j := by simp [hfun]
    _ = (fderiv ℝ (∑ i ∈ s, A i) x) (Pi.single j 1) := by
      simpa using (gradient_eq_fderiv (n := n) j hdiff)
    _ = ((∑ i ∈ s, fderiv ℝ (A i) x) : (Fin n → ℝ) →L[ℝ] ℝ)
        (Pi.single j 1) := by
      simp [hfderiv]
    _ = ∑ i ∈ s, (fderiv ℝ (A i) x) (Pi.single j 1) := by
      simp
    _ = ∑ i ∈ s, gradient' (A i) x j := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact (gradient_eq_fderiv (n := n) j (hA i hi)).symm

end Gaussian
