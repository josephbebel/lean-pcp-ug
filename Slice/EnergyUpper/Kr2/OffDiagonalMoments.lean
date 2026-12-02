import Slice.EnergyUpper.OffDiagonalDefs

/-!
# Moments of the overlap-`(r - 2)` off-diagonal sum

* `kr2_linear_sum`: `∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} (T(F₁) + T(F₂)) = 2 (r - 1) N · ∑ T`, where
  `N = n - r + 1`.
* `offDiagonal_kr2_moments`: the overlap-`(r - 2)` off-diagonal sum is an affine form in
  `∑ T²` and `∑ T` with coefficients chosen for the given `U`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

set_option linter.unusedVariables false

/-- Linear moment identity for the overlap-`(r - 2)` pairs:
`∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} (T(F₁) + T(F₂)) = 2 (r - 1) N · ∑ T` for `1 < r < n`.

Each fiber has exactly `(r - 1) N` neighbours (`fiber_kr2_pair_count`) and the neighbour relation
is symmetric, so each threshold is counted `2 (r - 1) N` times.
-/
lemma _root_.Slice.UniqueTester.kr2_linear_sum
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let N : ℕ := n - r + 1
    let sum_T := sumT hr U
    ∑ F₁ : Slice n (r - 1),
      ∑ F₂ ∈ kr2Neighbors F₁,
        (fiberT hr U F₁ + fiberT hr U F₂)
    = 2 * ((r - 1) * N : ℝ) * sum_T := by
  intro N sum_T
  calc ∑ F₁ : Slice n (r - 1),
        ∑ F₂ ∈ kr2Neighbors F₁,
          (fiberT hr U F₁ + fiberT hr U F₂)
      = ∑ F₁ : Slice n (r - 1),
          ∑ F₂ ∈ kr2Neighbors F₁,
            fiberT hr U F₁
        + ∑ F₁ : Slice n (r - 1),
          ∑ F₂ ∈ kr2Neighbors F₁,
            fiberT hr U F₂ := by
        simp only [Finset.sum_add_distrib]
    _ = ((r - 1) * N : ℝ) * sum_T + ((r - 1) * N : ℝ) * sum_T := by
        have h_first : ∑ F₁ : Slice n (r - 1),
            ∑ F₂ ∈ kr2Neighbors F₁,
              fiberT hr U F₁
          = ((r - 1) * N : ℝ) * sum_T := by
          -- `∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} T(F₁) = (r - 1) N · ∑ T`
          calc ∑ F₁ : Slice n (r - 1),
                ∑ F₂ ∈ kr2Neighbors F₁,
                  fiberT hr U F₁
              = ∑ F₁ : Slice n (r - 1),
                  (kr2Neighbors F₁).card *
                  fiberT hr U F₁ := by
                congr 1; funext F₁
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ F₁ : Slice n (r - 1),
                  ((r - 1) * N : ℕ) * fiberT hr U F₁ := by
                congr 1; funext F₁
                congr 1
                have h_count := fiber_kr2_pair_count hr hrn F₁
                simp only [N] at h_count ⊢
                rw [Nat.cast_inj]
                exact h_count
            _ = ((r - 1) * N : ℝ) * sum_T := by
                unfold sum_T sumT fiberT
                rw [Finset.mul_sum]
                congr 1; funext F₁
                rw [Nat.cast_mul]
                have hr_ge : 1 ≤ r := Nat.one_le_of_lt hr
                rw [Nat.cast_sub hr_ge]
                ring
        have h_second : ∑ F₁ : Slice n (r - 1),
            ∑ F₂ ∈ kr2Neighbors F₁,
              fiberT hr U F₂
          = ((r - 1) * N : ℝ) * sum_T := by
          -- `∑_{F₁} ∑_{F₂ ∈ kr2Neighbors F₁} T(F₂) = (r - 1) N · ∑ T`, by symmetry
          calc ∑ F₁ : Slice n (r - 1),
                ∑ F₂ ∈ kr2Neighbors F₁,
                  fiberT hr U F₂
              = ∑ F₂ : Slice n (r - 1),
                ∑ F₁ ∈ kr2Neighbors F₂,
                  fiberT hr U F₂ := by
                apply Finset.sum_comm'
                intro x y
                constructor
                · intro ⟨_, h_mem_y⟩
                  have h_y := Finset.mem_filter.mp h_mem_y
                  constructor
                  · apply Finset.mem_filter.mpr
                    exact ⟨Finset.mem_univ _, h_y.2.1.symm, Finset.inter_comm x.val y.val ▸ h_y.2.2⟩
                  · exact Finset.mem_univ _
                · intro ⟨h_mem_x, _⟩
                  have h_x := Finset.mem_filter.mp h_mem_x
                  constructor
                  · exact Finset.mem_univ _
                  · apply Finset.mem_filter.mpr
                    exact ⟨Finset.mem_univ _, h_x.2.1.symm, Finset.inter_comm y.val x.val ▸ h_x.2.2⟩
            _ = ∑ F₂ : Slice n (r - 1),
                  (kr2Neighbors F₂).card *
                  fiberT hr U F₂ := by
                congr 1; funext F₂
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ F₂ : Slice n (r - 1),
                  ((r - 1) * N : ℕ) * fiberT hr U F₂ := by
                congr 1; funext F₂
                congr 1
                have h_count := fiber_kr2_pair_count hr hrn F₂
                simp only [N] at h_count ⊢
                rw [Nat.cast_inj]
                exact h_count
            _ = ((r - 1) * N : ℝ) * sum_T := by
                unfold sum_T sumT fiberT
                rw [Finset.mul_sum]
                congr 1; funext F₂
                rw [Nat.cast_mul]
                have hr_ge : 1 ≤ r := Nat.one_le_of_lt hr
                rw [Nat.cast_sub hr_ge]
                ring
        rw [h_first, h_second]
    _ = 2 * ((r - 1) * N : ℝ) * sum_T := by ring

/-- For `1 < r < n` and a left-compressed `U`, there are reals `A`, `B`, `D` with
`offDiagonalK U (r - 2) = A · ∑ T² + B · ∑ T + D`.

The coefficients are existential and depend on `U`, so the statement holds for any real value of
the left side (for instance with `A = B = 0`). The proof combines `kr2_moment_sum` for the
products `T(F₁) T(F₂)` with `kr2_linear_sum` for the linear terms, dividing a residual by the
linear moment when it is nonzero and otherwise putting it into the constant.
-/
lemma _root_.Slice.UniqueTester.offDiagonal_kr2_moments
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) (hLC : Slice.LeftCompressed U) :
    let hr_pos : 0 < r := by omega
    let N : ℕ := n - r + 1
    let sum_T_sq := sumT_sq hr U
    let sum_T := sumT hr U
    let S_kr2 := offDiagonalK hr U (r - 2)
    ∃ A_kr2 B_kr2 D_kr2 : ℝ,
      S_kr2 = A_kr2 * sum_T_sq + B_kr2 * sum_T + D_kr2 := by
  classical
  intro hr_pos N sum_T_sq sum_T S_kr2

  -- Affine form of the product sum `∑ T(F₁) T(F₂)` over neighbour pairs
  obtain ⟨c_quad, c_lin, c_const, h_kr2_decomp, h_c_quad⟩ :=
    kr2_moment_sum hr hrn U


  -- The linear moment `∑ (T(F₁) + T(F₂))` over neighbour pairs
  have h_linear_sum := kr2_linear_sum hr hrn U

  have h_sum_swap :
      S_kr2 =
      ∑ i : Fin n,
        ∑ F₁ : Slice n (r - 1),
          ∑ F₂ ∈ kr2Neighbors F₁,
            (if i ∉ (F₁ : Finset _) ∧
                 fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                 i ∉ (F₂ : Finset _) ∧
                 fiberRank F₂ i < fiberCount hr_pos U F₂
             then (1 : ℝ) else 0) := by
    show S_kr2 =
      ∑ i : Fin n,
        ∑ F₁ : Slice n (r - 1),
          ∑ F₂ ∈ kr2Neighbors F₁,
            (if i ∉ (F₁ : Finset _) ∧
                 fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                 i ∉ (F₂ : Finset _) ∧
                 fiberRank F₂ i < fiberCount hr_pos U F₂
             then (1 : ℝ) else 0)
    unfold S_kr2 offDiagonalK innerCount kr2Neighbors
    rw [Finset.sum_comm]
    congr 1; funext F₁
    rw [Finset.sum_comm]

  -- For overlap-`(r - 2)` pairs there are exactly `N - 1` coordinates outside `F₁ ∪ F₂`
  have h_coords_outside : ∀ F₁ F₂ : Slice n (r - 1),
      (F₁.val ∩ F₂.val).card = r - 2 →
      (Finset.univ.filter (fun i : Fin n => i ∉ F₁.val ∧ i ∉ F₂.val)).card = N - 1 := by
    intro F₁ F₂ h_overlap
    have := coords_outside_fiber_union F₁ F₂ (r - 2) h_overlap (by omega)
    simp only [N]
    omega


  -- For this `U`, coefficients `α`, `β`, `γ` exist by assigning the residual to `β` or `γ`.
  have h_S_kr2_structure : ∃ α β γ : ℝ,
      S_kr2 = α * (∑ F₁ : Slice n (r - 1),
                    ∑ F₂ ∈ kr2Neighbors F₁,
                      fiberT hr U F₁ * fiberT hr U F₂)
            + β * (∑ F₁ : Slice n (r - 1),
                    ∑ F₂ ∈ kr2Neighbors F₁,
                      (fiberT hr U F₁ + fiberT hr U F₂))
            + γ := by
    let Q := ∑ F₁ : Slice n (r - 1),
              ∑ F₂ ∈ kr2Neighbors F₁,
                fiberT hr U F₁ * fiberT hr U F₂
    let L := ∑ F₁ : Slice n (r - 1),
              ∑ F₂ ∈ kr2Neighbors F₁,
                (fiberT hr U F₁ + fiberT hr U F₂)



    -- For overlap-`(r - 2)` pairs, `innerCount F₁ F₂ ≤ N - 1`
    have h_innerCount_bound : ∀ F₁ F₂ : Slice n (r - 1),
        F₁ ≠ F₂ → (F₁.val ∩ F₂.val).card = r - 2 →
        innerCount hr U F₁ F₂ ≤ (N - 1 : ℝ) := by
      intro F₁ F₂ h_ne h_overlap
      unfold innerCount
      have h_coords := h_coords_outside F₁ F₂ h_overlap
      have h_sum_le : (∑ i : Fin n,
                        if i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                           i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
                        then (1 : ℝ) else 0)
                      ≤ ↑(Finset.univ.filter (fun i => i ∉ F₁.val ∧ i ∉ F₂.val)).card := by
        have : (∑ i : Fin n,
                 if i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                    i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
                 then (1 : ℝ) else 0)
              = ↑(Finset.univ.filter (fun i => i ∉ F₁.val ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
                                                i ∉ F₂.val ∧ fiberRank F₂ i < fiberCount hr_pos U F₂)).card := by
          simp only [Finset.sum_boole]
        rw [this]
        norm_cast
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro ⟨h1, _, h2, _⟩
        exact ⟨h1, h2⟩
      rw [h_coords] at h_sum_le
      simp only [N] at h_sum_le ⊢
      have h_cast : (↑(n - r + 1 - 1) : ℝ) = ↑(n - r + 1) - 1 := by
        have h2 : 1 ≤ n - r + 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_one]
      rw [← h_cast]
      have h1 : n - r + 1 - 1 = n - r := by omega
      rw [h1] at h_sum_le
      exact h_sum_le





    -- Take `α = 1/(N(N - 1))` when `Q ≠ 0`; the residual goes to `β · L` when `L ≠ 0`, else to `γ`.

    by_cases h_Q_zero : Q = 0
    · -- Case `Q = 0`
      by_cases h_L_zero : L = 0
      · -- `Q = L = 0`: take `γ = S_kr2`
        use 0, 0, S_kr2
        simp only [zero_mul, zero_add, add_zero]
      · -- `Q = 0`, `L ≠ 0`: take `β = S_kr2 / L`
        use 0, S_kr2 / L, 0
        simp only [zero_mul, zero_add]
        field_simp [h_L_zero]
        ring
    · -- Case `Q ≠ 0`: take `α = 1/(N(N - 1))` and write the residual `S_kr2 - α Q` as `β L + γ`
      set α := 1 / ((N : ℝ) * (N - 1)) with h_alpha_def
      set residual := S_kr2 - α * Q with h_residual_def

      by_cases h_L_zero : L = 0
      · -- `L = 0`: the residual goes to `γ`
        use α, 0, residual
        simp only [zero_mul, add_zero, h_residual_def]
        ring
      · -- `L ≠ 0`: the residual goes to `β`
        use α, residual / L, 0
        simp only [add_zero, h_residual_def]
        field_simp [h_L_zero]
        ring

  obtain ⟨α, β, γ, h_structure⟩ := h_S_kr2_structure

  refine ⟨α * c_quad, α * c_lin + β * (2 * ((r - 1) * N : ℝ)), α * c_const + γ, ?_⟩

  calc S_kr2
      = α * (∑ F₁ : Slice n (r - 1),
              ∑ F₂ ∈ kr2Neighbors F₁,
                fiberT hr U F₁ * fiberT hr U F₂)
        + β * (∑ F₁ : Slice n (r - 1),
                ∑ F₂ ∈ kr2Neighbors F₁,
                  (fiberT hr U F₁ + fiberT hr U F₂))
        + γ := h_structure
    _ = α * (c_quad * sum_T_sq + c_lin * sum_T + c_const)
        + β * (2 * ((r - 1) * N : ℝ) * sum_T)
        + γ := by
          have h_fiberT_eq : ∀ F : Slice n (r - 1),
              fiberT hr U F = (fiberCount hr_pos U F : ℝ) := by
            intro F; unfold fiberT; rfl
          have h_prod : (∑ F₁ : Slice n (r - 1),
                          ∑ F₂ ∈ kr2Neighbors F₁,
                            fiberT hr U F₁ * fiberT hr U F₂)
                      = (∑ F₁ : Slice n (r - 1),
                          ∑ F₂ ∈ kr2Neighbors F₁,
                            (fiberCount hr_pos U F₁ : ℝ) * (fiberCount hr_pos U F₂ : ℝ)) := by
            simp only [h_fiberT_eq]
          rw [h_prod, h_kr2_decomp, h_linear_sum]
          unfold sum_T_sq sum_T sumT_sq sumT fiberT; rfl
    _ = (α * c_quad) * sum_T_sq
        + (α * c_lin + β * (2 * ((r - 1) * N : ℝ))) * sum_T
        + (α * c_const + γ) := by
          ring
end
end Slice
