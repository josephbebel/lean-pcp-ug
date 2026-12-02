import Grassmann.BilinearForms.Tensor.QuadraticSupport
import Grassmann.BilinearForms.Tensor.RankOneWalk

/-!
# Rank-two support in a binary tensor slice family

For a binary three-tensor `A`, the middle-coordinate slices `A(·, b, ·)` (for `b ∈ F₂^r`) are
`p × q` matrices whose entries are linear in `b`. Applying the quadratic support lemma to their
`2 × 2` minors, this file shows that if one slice has rank at least two then at least a quarter of
all slices do (`quarter_le_avg_tensorContractV_rank_ge_two_indicator`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The entry `(i, k)` of the middle-coordinate contraction `A(·, b, ·)`, as a linear functional
of `b`. -/
def tensorContractVEntryLinearMap {p r q : ℕ} (A : TensorSpace p r q)
    (i : Fin p) (k : Fin q) : (Fin r → F2) →ₗ[F2] F2 where
  toFun b := tensorContractV b A i k
  map_add' b b' := by
    simp [tensorContractV, add_mul, Finset.sum_add_distrib]
  map_smul' s b := by
    simp [tensorContractV, Finset.mul_sum, mul_assoc]

@[simp] theorem tensorContractVEntryLinearMap_apply {p r q : ℕ}
    (A : TensorSpace p r q) (i : Fin p) (k : Fin q)
    (b : Fin r → F2) :
    tensorContractVEntryLinearMap A i k b = tensorContractV b A i k := by
  rfl

/-- The `2 × 2` minor of the slice `A(·, b, ·)` in rows `i, i'` and columns `k, k'` is the binary
quadratic minor of the four entry functionals at `b`. -/
theorem binaryQuadraticMinor_tensorContractVEntryLinearMap {p r q : ℕ}
    (A : TensorSpace p r q) (i i' : Fin p) (k k' : Fin q)
    (b : Fin r → F2) :
    binaryQuadraticMinor
        (tensorContractVEntryLinearMap A i k)
        (tensorContractVEntryLinearMap A i k')
        (tensorContractVEntryLinearMap A i' k)
        (tensorContractVEntryLinearMap A i' k') b =
      binaryMatrixMinor (tensorContractV b A) i i' k k' := by
  rfl

/-- If one middle-coordinate slice `A(·, b, ·)` has rank at least two, then at least a quarter
of all such slices have rank at least two. -/
theorem quarter_le_avg_tensorContractV_rank_ge_two_indicator
    {p r q : ℕ} (A : TensorSpace p r q)
    (hexists : ∃ b : Fin r → F2, 2 ≤ (tensorContractV b A).rank) :
    1 / 4 ≤ Probability.avg (fun b : Fin r → F2 =>
      if 2 ≤ (tensorContractV b A).rank then (1 : ℝ) else 0) := by
  obtain ⟨b₀, hb₀⟩ := hexists
  obtain ⟨i, i', k, k', hminor⟩ :=
    exists_binaryMatrixMinor_ne_zero_of_two_le_rank (tensorContractV b₀ A) hb₀
  let a := tensorContractVEntryLinearMap A i k
  let b := tensorContractVEntryLinearMap A i k'
  let c := tensorContractVEntryLinearMap A i' k
  let d := tensorContractVEntryLinearMap A i' k'
  have hquadratic : binaryQuadraticMinor a b c d b₀ ≠ 0 := by
    change binaryMatrixMinor (tensorContractV b₀ A) i i' k k' ≠ 0
    exact hminor
  have hquarter :=
    quarter_le_avg_binaryQuadraticMinor_ne_zero_indicator a b c d b₀ hquadratic
  calc
    1 / 4 ≤ Probability.avg (fun x : Fin r → F2 =>
        if binaryQuadraticMinor a b c d x ≠ 0 then (1 : ℝ) else 0) := hquarter
    _ ≤ Probability.avg (fun x : Fin r → F2 =>
        if 2 ≤ (tensorContractV x A).rank then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro x
      by_cases hminorX : binaryQuadraticMinor a b c d x = 0
      · by_cases hrank : 2 ≤ (tensorContractV x A).rank <;>
          simp [hminorX, hrank]
      · have hrank : 2 ≤ (tensorContractV x A).rank := by
          apply two_le_rank_of_binaryMatrixMinor_ne_zero
          change binaryQuadraticMinor a b c d x ≠ 0
          exact hminorX
        simp [hminorX, hrank]

end
end Grassmann.BilinearForms
