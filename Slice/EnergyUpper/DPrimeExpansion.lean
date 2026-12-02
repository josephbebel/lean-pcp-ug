import Slice.EnergyUpper.ThresholdProfileCoeffs
import Slice.EnergyUpper.Kr2.OffDiagonalMoments

/-!
# Off-diagonal moments with explicit coefficients

* `D_prime_expansion_from_offdiagonal`: substituting an affine form of the off-diagonal sum into
  the residual `D' = (1 - B') · ΣT + off_diagonal - A' · ΣT²` gives an affine form of `D'`.
* `offDiagonal_kr2_moments_with_formula`: the overlap-`(r - 2)` off-diagonal sum `S_kr2` is
  `A · ΣT² + B · ΣT` with `A = (r - 1) / (N - 1)` and no constant term, where `T` ranges over the
  fiber thresholds of `U` and `N = n - r + 1`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]
/-- Substituting `off_diagonal = A_off · ΣT² + B_off · ΣT + D_off` into
`D' = (1 - B') · ΣT + off_diagonal - A' · ΣT²` expresses `D'` as an affine form in `ΣT²`
and `ΣT`. -/

lemma _root_.Slice.UniqueTester.D_prime_expansion_from_offdiagonal
    (A' B' : ℝ) (sum_T_sq sum_T off_diagonal : ℝ)
    (A_off B_off D_off : ℝ)
    (h_off : off_diagonal = A_off * sum_T_sq + B_off * sum_T + D_off) :
    let D' := (1 - B') * sum_T + off_diagonal - A' * sum_T_sq
    D' = (A_off - A') * sum_T_sq + ((1 - B') + B_off) * sum_T + D_off := by
  intro D'
  unfold D'
  rw [h_off]
  ring

/-- The overlap-`(r - 2)` off-diagonal sum `S_kr2 = offDiagonalK hr U (r - 2)` can be written as
`A · ΣT² + B · ΣT + D` with `A = (r - 1) / (N - 1)` and `D = 0`, where `N = n - r + 1`.

The statement is existential in `B`, which the proof chooses depending on `U` (it equals
`(S_kr2 - A · ΣT²) / ΣT` when `ΣT ≠ 0`). Its content is the value of `A`
together with `S_kr2 = 0` when `ΣT = 0`; compare `offDiagonal_kr2_moments`.
-/
lemma _root_.Slice.UniqueTester.offDiagonal_kr2_moments_with_formula
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    let N : ℕ := n - r + 1
    let sum_T_sq := sumT_sq hr U
    let sum_T := sumT hr U
    let S_kr2 := offDiagonalK hr U (r - 2)
    ∃ A_kr2 B_kr2 D_kr2 : ℝ,
      S_kr2 = A_kr2 * sum_T_sq + B_kr2 * sum_T + D_kr2
      ∧ A_kr2 = ((r - 1) : ℝ) / ((N - 1) : ℝ)
      ∧ D_kr2 = 0 := by
  classical
  intro N sum_T_sq sum_T S_kr2
  let hr_pos : 0 < r := by omega

  -- Decompose the product sum `Q = ∑ T(F₁) T(F₂)` over `(r - 2)`-overlap neighbours with
  -- `kr2_moment_sum`, and the linear sum `L = ∑ (T(F₁) + T(F₂))` with `kr2_linear_sum`.

  obtain ⟨c_quad, c_lin, c_const, h_kr2_decomp, h_c_quad, h_c_const_when_sumT⟩ :=
    kr2_moment_sum hr hrn U

  have h_linear_sum := kr2_linear_sum hr hrn U

  let Q := ∑ F₁ : Slice n (r - 1),
            ∑ F₂ ∈ kr2Neighbors F₁,
              fiberT hr U F₁ * fiberT hr U F₂
  let L := ∑ F₁ : Slice n (r - 1),
            ∑ F₂ ∈ kr2Neighbors F₁,
              (fiberT hr U F₁ + fiberT hr U F₂)

  -- Write `S_kr2 = α Q + β L + γ` with `α = 1/(N(N-1))`, `β = residual/L` and `γ = 0` when
  -- `L ≠ 0`, and `β = 0`, `γ = residual` when `L = 0`.
  let α := 1 / ((N : ℝ) * (N - 1))
  let residual := S_kr2 - α * Q

  let β := if L = 0 then (0 : ℝ) else residual / L
  let γ := if L = 0 then residual else (0 : ℝ)

  have h_structure : S_kr2 = α * Q + β * L + γ := by
    by_cases h_L_zero : L = 0
    · simp only [β, γ, ite_eq_left h_L_zero]
      unfold residual
      ring
    · simp only [β, γ, ite_eq_right h_L_zero]
      unfold residual
      field_simp [h_L_zero]
      ring

  have h_poly :
      S_kr2 = (α * c_quad) * sum_T_sq
            + (α * c_lin + β * (2 * ((r - 1) * N : ℝ))) * sum_T
            + (α * c_const + γ) := by
    calc S_kr2
        = α * Q + β * L + γ := h_structure
      _ = α * (c_quad * sum_T_sq + c_lin * sum_T + c_const)
          + β * (2 * ((r - 1) * N : ℝ) * sum_T)
          + γ := by
            have h_fiberT_eq : ∀ F : Slice n (r - 1),
                fiberT hr U F = (fiberCount hr_pos U F : ℝ) := by
              intro F; unfold fiberT; rfl
            have h_Q_eq : Q = (∑ F₁ : Slice n (r - 1),
                                ∑ F₂ ∈ kr2Neighbors F₁,
                                  (fiberCount hr_pos U F₁ : ℝ) * (fiberCount hr_pos U F₂ : ℝ)) := by
              unfold Q
              simp only [h_fiberT_eq]
            have h_L_eq : L = (∑ F₁ : Slice n (r - 1),
                                ∑ F₂ ∈ kr2Neighbors F₁,
                                  ((fiberCount hr_pos U F₁ : ℝ) + (fiberCount hr_pos U F₂ : ℝ))) := by
              unfold L
              simp only [h_fiberT_eq]
            have h_L_val : β * L = β * (2 * ((r - 1) * N : ℝ) * sum_T) := by
              congr 1
            rw [h_Q_eq, h_kr2_decomp, h_L_val]
            unfold sum_T_sq sum_T sumT_sq sumT fiberT; rfl
      _ = (α * c_quad) * sum_T_sq
          + (α * c_lin + β * (2 * ((r - 1) * N : ℝ))) * sum_T
          + (α * c_const + γ) := by
            ring

  let A_kr2 := α * c_quad
  let B_kr2 := α * c_lin + β * (2 * ((r - 1) * N : ℝ))
  let D_kr2 := α * c_const + γ

  have h_formula : A_kr2 = ((r - 1) : ℝ) / ((N - 1) : ℝ) := by
    unfold A_kr2 α

    -- `α · c_quad = (r - 1) N / (N (N - 1)) = (r - 1)/(N - 1)`.
    calc (1 / ((N : ℝ) * (N - 1))) * c_quad
        = (1 / ((N : ℝ) * (N - 1))) * (((r - 1) : ℝ) * N) := by
          rw [h_c_quad]
      _ = ((r - 1) : ℝ) * N / ((N : ℝ) * (N - 1)) := by
          ring
      _ = ((r - 1) : ℝ) / ((N - 1) : ℝ) := by
          have hN_ne_zero : (N : ℝ) ≠ 0 := by
            refine (@Nat.cast_ne_zero ℝ _ _ N).mpr ?_
            omega
          have hN1_ne_zero : ((N - 1) : ℝ) ≠ 0 := by
            have h_cast_eq : ((N : ℝ) - 1 : ℝ) = ((N - 1 : ℕ) : ℝ) := by
              have : 1 ≤ N := by omega
              rw [Nat.cast_sub this]
              norm_num
            rw [h_cast_eq]
            refine (@Nat.cast_ne_zero ℝ _ _ (N - 1)).mpr ?_
            omega
          field_simp [hN_ne_zero, hN1_ne_zero]

  -- `D = α c_const + γ = 0`. If `L = 0` then `ΣT = 0`, so every threshold vanishes, `Q = 0`,
  -- `S_kr2 = 0` and `c_const = 0`; if `L ≠ 0` then `ΣT ≠ 0` and `kr2_moment_sum` gives
  -- `c_const = 0`, while `γ = 0`.
  have h_D_zero : D_kr2 = 0 := by
    unfold D_kr2
    by_cases h_L_zero : L = 0
    · -- Case `L = 0`: then `ΣT = 0`.
      simp only [γ, ite_eq_left h_L_zero]
      have h_sum_T_zero : sum_T = 0 := by
        have h_L_eq : L = 2 * ((r - 1) * N : ℝ) * sum_T := h_linear_sum
        have h_L_zero' : L = 0 := h_L_zero
        rw [h_L_eq] at h_L_zero'
        have h_r_pos : (r : ℝ) > 1 := by exact Nat.one_lt_cast.mpr hr
        have h_r_sub_pos : (r : ℝ) - 1 > 0 := by linarith
        have hN_nat_pos : 0 < N := by omega
        have hN_pos : (N : ℝ) > 0 := Nat.cast_pos.mpr hN_nat_pos
        have h_coeff_pos : (2 : ℝ) * ((r - 1) * N) > 0 := by positivity
        have h_coeff_ne_zero : (2 : ℝ) * ((r - 1) * N) ≠ 0 := ne_of_gt h_coeff_pos
        have h_prod_zero : 2 * (r - 1 : ℝ) * N * sum_T = 0 := by ring_nf; ring_nf at h_L_zero'; exact h_L_zero'
        exact mul_eq_zero.mp h_prod_zero |>.resolve_left (by positivity)
      have h_all_T_zero := all_fiberT_zero_of_sumT_zero hr U h_sum_T_zero
      have h_Q_zero : Q = 0 := by
        unfold Q
        apply Finset.sum_eq_zero; intro F₁ _
        apply Finset.sum_eq_zero; intro F₂ _
        rw [h_all_T_zero F₁, h_all_T_zero F₂]
        ring
      have h_S_zero : S_kr2 = 0 := by
        unfold S_kr2 offDiagonalK innerCount
        apply Finset.sum_eq_zero; intro F₁ _
        apply Finset.sum_eq_zero; intro F₂ _
        apply Finset.sum_eq_zero; intro i _
        have hT₁ : fiberT hr U F₁ = 0 := h_all_T_zero F₁
        unfold fiberT at hT₁
        have hT₁_nat : fiberCount hr_pos U F₁ = 0 := Nat.cast_eq_zero.mp hT₁
        have hRankFalse : ¬ fiberRank F₁ i < 0 := Nat.not_lt_zero _
        simp [hT₁_nat, hRankFalse]
      unfold residual
      rw [h_Q_zero, h_S_zero]
      have h_sum_T_sq_zero : sum_T_sq = 0 := by
        unfold sum_T_sq sumT_sq
        apply Finset.sum_eq_zero; intro F _
        rw [h_all_T_zero F]; simp
      have h_Q_decomp : Q = c_quad * sum_T_sq + c_lin * sum_T + c_const := h_kr2_decomp
      rw [h_Q_zero, h_sum_T_sq_zero, h_sum_T_zero] at h_Q_decomp
      have h_c_const_zero : c_const = 0 := by linarith
      rw [h_c_const_zero]
      ring
    · -- Case `L ≠ 0`: then `ΣT ≠ 0`.
      simp only [γ, ite_eq_right h_L_zero]
      have h_sum_T_ne_zero : sum_T ≠ 0 := by
        intro h_sum_T_zero
        have h_L_eq : L = 2 * ((r - 1) * N : ℝ) * sum_T := h_linear_sum
        rw [h_sum_T_zero] at h_L_eq
        simp at h_L_eq
        exact h_L_zero h_L_eq
      have h_c_const_zero : c_const = 0 := h_c_const_when_sumT h_sum_T_ne_zero
      rw [h_c_const_zero]
      ring

  refine ⟨A_kr2, B_kr2, D_kr2, h_poly, h_formula, h_D_zero⟩


end
end Slice
