import Gaussian.Perimeter.Basic

/-!
# Pointwise `l2Norm` bound for sums with disjoint supports

Let `φ i` be real functions with pairwise disjoint topological supports and `c i` constant
vectors. If `|φ i| ≤ A` and `‖c i‖₂ ≤ B`, then `‖∑ i, φ i x • c i‖₂ ≤ A * B` at every point, since
at most one term is nonzero at `x`.

This preserves the constraint `l2Norm ≤ 1` when simple vector fields are approximated by smooth
compactly supported ones (using disjoint supports rather than a nonsmooth projection onto the unit
ball).
-/

namespace Gaussian

open scoped BigOperators

noncomputable section

namespace GaussianTestField

variable {ι : Type*} {X : Type*} [TopologicalSpace X]
variable {n : ℕ}

/-- If the `φ i` (`i ∈ t`) have pairwise disjoint topological supports, `|φ i| ≤ A` and
`‖c i‖₂ ≤ B` with `0 ≤ A, B`, then `‖∑ i ∈ t, φ i x • c i‖₂ ≤ A * B` for every `x`. -/
theorem l2Norm_sum_smul_const_le_of_pairwiseDisjoint
    (t : Finset ι)
    (φ : ι → C(X, ℝ)) (c : ι → (Fin n → ℝ))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ : ∀ i ∈ t, ∀ x, |φ i x| ≤ A)
    (hc : ∀ i ∈ t, l2Norm (n := n) (c i) ≤ B)
    (hdisj : (t : Set ι).Pairwise (fun i j =>
      Disjoint (tsupport (φ i : X → ℝ)) (tsupport (φ j : X → ℝ)))) :
    ∀ x, l2Norm (n := n) (Finset.sum t fun i => (φ i x) • c i) ≤ A * B := by
  classical
  intro x
  by_cases hx : ∃ i ∈ t, x ∈ tsupport (φ i : X → ℝ)
  · rcases hx with ⟨i, hi, hxi⟩
    have hxj0 : ∀ j ∈ t, j ≠ i → φ j x = 0 := by
      intro j hj hji
      have hxj : x ∉ tsupport (φ j : X → ℝ) := by
        intro hxj
        exact (Set.disjoint_left.1 (hdisj hi hj (Ne.symm hji))) hxi hxj
      exact image_eq_zero_of_notMem_tsupport hxj
    have hsum :
        (Finset.sum t fun j => (φ j x) • c j) = (φ i x) • c i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j hj hji
        simp [hxj0 j hj hji]
      · intro hnot
        exact (hnot hi).elim
    have hbound : l2Norm (n := n) ((φ i x) • c i) ≤ A * B := by
      have hφi : |φ i x| ≤ A := hφ i hi x
      have hci : l2Norm (n := n) (c i) ≤ B := hc i hi
      have hci0 : 0 ≤ l2Norm (n := n) (c i) := by simp [l2Norm]
      calc
        l2Norm (n := n) ((φ i x) • c i) = |φ i x| * l2Norm (n := n) (c i) := by
          simpa using (l2Norm_smul (n := n) (c := φ i x) (v := c i))
        _ ≤ A * l2Norm (n := n) (c i) := by gcongr
        _ ≤ A * B := by gcongr
    simpa [hsum] using hbound
  · have hx0 : ∀ j ∈ t, φ j x = 0 := by
      intro j hj
      have : x ∉ tsupport (φ j : X → ℝ) := by
        intro hxj
        exact hx ⟨j, hj, hxj⟩
      exact image_eq_zero_of_notMem_tsupport this
    have hsum0 : (Finset.sum t fun j => (φ j x) • c j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      simp [hx0 j hj]
    have : l2Norm (n := n) (0 : Fin n → ℝ) ≤ A * B := by
      simpa [l2Norm] using (mul_nonneg hA hB)
    simpa [hsum0] using this

/-- The case `A = B = 1` of `l2Norm_sum_smul_const_le_of_pairwiseDisjoint`. -/
theorem l2Norm_sum_smul_const_le_one_of_pairwiseDisjoint
    (t : Finset ι)
    (φ : ι → C(X, ℝ)) (c : ι → (Fin n → ℝ))
    (hφ : ∀ i ∈ t, ∀ x, |φ i x| ≤ (1 : ℝ))
    (hc : ∀ i ∈ t, l2Norm (n := n) (c i) ≤ (1 : ℝ))
    (hdisj : (t : Set ι).Pairwise (fun i j =>
      Disjoint (tsupport (φ i : X → ℝ)) (tsupport (φ j : X → ℝ)))) :
    ∀ x, l2Norm (n := n) (Finset.sum t fun i => (φ i x) • c i) ≤ 1 := by
  simpa using
    (l2Norm_sum_smul_const_le_of_pairwiseDisjoint (X := X) (ι := ι) (n := n)
      (t := t) (φ := φ) (c := c) (A := (1 : ℝ)) (B := (1 : ℝ))
      (by simp) (by simp) hφ hc hdisj)

end GaussianTestField

end

end Gaussian
