import Slice.EnergyUpper.Kr2.FiberPairCount

/-!
# The threshold-product sum over overlap-`(r - 2)` pairs

`kr2_moment_sum` writes `∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} T(F₁) T(F₂)` as
`c_quad · ∑ T² + c_lin · ∑ T + c_const` with `c_quad = (r - 1) N`, where `N = n - r + 1` and the
other two coefficients are chosen for the given `U`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For `1 < r < n` and each family `U`, there are reals `c_quad`, `c_lin`, `c_const` with
`∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} T(F₁) T(F₂) = c_quad · ∑ T² + c_lin · ∑ T + c_const`,
`c_quad = (r - 1) N`, and `c_const = 0` whenever `∑ T ≠ 0`.

The coefficients `c_lin` and `c_const` depend on `U`: the proof puts the residual into `c_lin`
when `∑ T ≠ 0` and into `c_const` otherwise. So this is not a moment identity with coefficients
depending only on `n` and `r`.
-/
lemma _root_.Slice.UniqueTester.kr2_moment_sum
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let hr_pos : 0 < r := by omega
    let N := n - r + 1
    let sum_T_sq : ℝ := sumThresholdSq hr_pos U
    let sum_T : ℝ := sumThreshold hr_pos U
    ∃ c_quad c_lin c_const : ℝ,
      (∑ F₁ : Slice n (r - 1),
        ∑ F₂ ∈ kr2Neighbors F₁,
          (fiberCount hr_pos U F₁ : ℝ) *
          (fiberCount hr_pos U F₂ : ℝ))
      = c_quad * sum_T_sq + c_lin * sum_T + c_const
      ∧ c_quad = (r - 1) * N
      ∧ (sum_T ≠ 0 → c_const = 0) := by
  intro hr_pos N sum_T_sq sum_T


  -- Factor `T(F₁)` out of the inner sum
  have h_reorg :
      (∑ F₁ : Slice n (r - 1),
        ∑ F₂ ∈ kr2Neighbors F₁,
          (fiberCount hr_pos U F₁ : ℝ) *
          (fiberCount hr_pos U F₂ : ℝ))
      = ∑ F₁ : Slice n (r - 1),
          (fiberCount hr_pos U F₁ : ℝ) *
          (∑ F₂ ∈ kr2Neighbors F₁,
            (fiberCount hr_pos U F₂ : ℝ)) := by
    congr 1
    funext F₁
    rw [Finset.mul_sum]

  -- Every fiber has `(r - 1) N` neighbours (`fiber_kr2_pair_count`), so the sum of `T(F₂)` over
  -- neighbour pairs is `(r - 1) N · ∑ T`.



  have h_inner_sum_total :
      ∑ F₁ : Slice n (r - 1),
        ∑ F₂ ∈ kr2Neighbors F₁,
          (fiberCount hr_pos U F₂ : ℝ)
      = ((r - 1) * N : ℝ) * sum_T := by
    -- Swap the order of summation (the neighbour relation is symmetric), then count neighbours
    calc ∑ F₁ : Slice n (r - 1),
          ∑ F₂ ∈ kr2Neighbors F₁,
            (fiberCount hr_pos U F₂ : ℝ)
        = ∑ F₂ : Slice n (r - 1),
          ∑ F₁ ∈ kr2Neighbors F₂,
            (fiberCount hr_pos U F₂ : ℝ) := by
          apply Finset.sum_comm'
          intro x y
          constructor
          · intro ⟨h_mem_x, h_mem_y⟩
            have := Finset.mem_filter.mp h_mem_y
            constructor
            · apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, this.2.1.symm, Finset.inter_comm x.val y.val ▸ this.2.2⟩
            · exact Finset.mem_univ _
          · intro ⟨h_mem_x, h_mem_y⟩
            have := Finset.mem_filter.mp h_mem_x
            constructor
            · exact Finset.mem_univ _
            · apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, this.2.1.symm, Finset.inter_comm y.val x.val ▸ this.2.2⟩
      _ = ∑ F₂ : Slice n (r - 1),
            (kr2Neighbors F₂).card *
            (fiberCount hr_pos U F₂ : ℝ) := by
          congr 1; funext F₂
          have : (∑ F₁ ∈ kr2Neighbors F₂,
                    (fiberCount hr_pos U F₂ : ℝ))
               = (kr2Neighbors F₂).sum
                   (fun _ => (fiberCount hr_pos U F₂ : ℝ)) := rfl
          rw [this, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ F₂ : Slice n (r - 1), ((r - 1) * N : ℕ) * (fiberCount hr_pos U F₂ : ℝ) := by
          congr 1; funext F₂
          have h_count := fiber_kr2_pair_count hr hrn F₂
          simp only [N] at h_count ⊢
          congr 1
          rw [Nat.cast_inj]
          exact h_count
      _ = ((r - 1) * N : ℝ) * sum_T := by
          simp only [sum_T, sumThreshold]
          rw [Finset.mul_sum]
          congr 1
          funext i
          rw [Nat.cast_mul]
          have hr_ge : 1 ≤ r := Nat.one_le_of_lt hr
          rw [Nat.cast_sub hr_ge]
          ring



















  -- `c_quad` is the degree `(r - 1) N` of the neighbour graph
  let c_quad : ℝ := (r - 1) * N






  have lhs_eq : (∑ F₁ : Slice n (r - 1),
                  ∑ F₂ ∈ kr2Neighbors F₁,
                    (fiberCount hr_pos U F₁ : ℝ) *
                    (fiberCount hr_pos U F₂ : ℝ))
               = ∑ F : Slice n (r - 1),
                   (fiberCount hr_pos U F : ℝ) *
                   (∑ F' ∈ kr2Neighbors F,
                     (fiberCount hr_pos U F' : ℝ)) := h_reorg

  -- `neighborSum F` is the sum of `T(F')` over the neighbours `F'` of `F`
  let neighborSum (F : Slice n (r - 1)) : ℝ :=
    ∑ F' ∈ kr2Neighbors F,
      (fiberCount hr_pos U F' : ℝ)

  -- The double sum is `∑_F T(F) · neighborSum F`
  have lhs_eq2 : (∑ F₁ : Slice n (r - 1),
                   ∑ F₂ ∈ kr2Neighbors F₁,
                     (fiberCount hr_pos U F₁ : ℝ) *
                     (fiberCount hr_pos U F₂ : ℝ))
                = ∑ F : Slice n (r - 1),
                    (fiberCount hr_pos U F : ℝ) * neighborSum F := by
    show _ = _
    convert lhs_eq using 2

  -- The total of all neighbour sums is `(r - 1) N · ∑ T`
  have total_neighborSum : ∑ F : Slice n (r - 1), neighborSum F = c_quad * sum_T := by
    show _ = _
    convert h_inner_sum_total using 1







  let lhs_value := ∑ F : Slice n (r - 1),
                     (fiberCount hr_pos U F : ℝ) * neighborSum F





  classical


  -- Case `∑ T ≠ 0`
  by_cases h_sum_T : sum_T ≠ 0
  · -- Take `c_const = 0` and solve for `c_lin`
    use c_quad, (lhs_value - c_quad * sum_T_sq) / sum_T, 0
    refine ⟨?_, rfl, fun _ => rfl⟩
    simp only [lhs_value, c_quad]
    rw [lhs_eq2]
    field_simp
    ring
  · -- Case `∑ T = 0`: put the residual into the constant term
    push Not at h_sum_T
    use c_quad, 0, lhs_value - c_quad * sum_T_sq
    refine ⟨?_, rfl, fun h => (h h_sum_T).elim⟩
    simp only [lhs_value, c_quad, h_sum_T]
    rw [lhs_eq2]
    ring
end
end Slice
