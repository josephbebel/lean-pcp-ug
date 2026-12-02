import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
import Slice.Fourier.AnnihilatingPoly
import Slice.Fourier.Parseval
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Heat operator and regularization

On the Johnson slice, the heat operator `heatOp ρ = T_ρ` multiplies the degree-`s` component
`f^{=s} = degreeProj s f` by `ρ^s`, and the regularization `regularize ρ d` keeps only the damped
components of degree `≤ d`. For `0 < ρ < 1` the file bounds the L² error `‖f - regularize ρ d f‖²`
by a damping term plus a truncation term (`regularize_l2_error`), and by the damping term alone
when there is no truncation (`regularize_l2_error_simple`).
-/

namespace Slice.Fourier
open Probability

/-- The heat operator `T_ρ f = ∑_{s ≤ maxDeg n r} ρ^s · f^{=s}`, which damps the degree-`s`
component by `ρ^s`. -/
noncomputable def heatOp (ρ : ℝ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), ρ^s * (degreeProj s f S)

notation "T_" ρ:max => heatOp ρ

/-- `T_ρ` multiplies a degree-`s` component by `ρ^s`. -/
lemma heatOp_degreeProj (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    heatOp ρ (degreeProj s f) = fun S => ρ^s * (degreeProj s f S) := by
  ext S
  unfold heatOp
  -- Only the term `t = s` survives.
  rw [Finset.sum_eq_single s]
  ·
    -- `degreeProj s (degreeProj s f) = degreeProj s f`.
    congr 1
    rw [degreeProj_idempotent hr hrn s hs f]
  · intro t ht hts
    -- `degreeProj t (degreeProj s f) = 0` for `t ≠ s`, by orthogonality.
    have ht_bound : t ≤ maxDeg n r := by
      have : t < maxDeg n r + 1 := Finset.mem_range.mp ht
      omega
    have h_orthog := degreeProj_orthog hr hrn t s hts ht_bound hs f
    rw [h_orthog]
    simp
  · -- `s` lies in the range since `s ≤ maxDeg n r`.
    intro hs_not
    have : s ∈ Finset.range (maxDeg n r + 1) := by
      rw [Finset.mem_range]
      omega
    contradiction

/-- Degree-`d` regularization: the damped components of degree at most `d`,
`∑_{s ≤ min(d, maxDeg n r)} ρ^s · f^{=s}`. -/
noncomputable def regularize (ρ : ℝ) (d : ℕ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), ρ^s * (degreeProj s f S)

/-- L² error bound for regularization: for `0 < ρ < 1`,

  ‖f - regularize ρ d f‖₂² ≤ ∑_s (1 - ρ^{2s})·‖f^{=s}‖₂² + ∑_{d < s ≤ maxDeg n r} ρ^{2s}·‖f^{=s}‖₂².

By orthogonality of the degree components the left side is
`∑_{s ≤ d} (1-ρ^s)² ‖f^{=s}‖² + ∑_{s > d} ‖f^{=s}‖²`, and `(1 - ρ^s)² ≤ 1 - ρ^{2s}`. -/
lemma regularize_l2_error (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) (f : Slice n r → ℝ) :
    l2NormSq (fun S => f S - regularize ρ d f S) ≤
      ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
      ∑ s ∈ Finset.Ico (d+1) (maxDeg n r + 1), ρ^(2*s) * l2NormSq (degreeProj s f) := by

  -- `(1 - ρ^s)² ≤ 1 - ρ^{2s}`.
  have key_ineq : ∀ s : ℕ, (1 - ρ^s)^2 ≤ 1 - ρ^(2*s) := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · have s_pos : 0 < s := Nat.pos_of_ne_zero hs
      have expand : (1 - ρ^s)^2 = 1 - 2*ρ^s + ρ^(2*s) := by ring
      rw [expand]
      suffices 2*ρ^(2*s) ≤ 2*ρ^s by linarith
      suffices ρ^(2*s) ≤ ρ^s by linarith
      have ρs_lt_1 : ρ^s < 1 := pow_lt_one₀ (le_of_lt hρ) hρ1 hs
      have ρs_nonneg : 0 ≤ ρ^s := pow_nonneg (le_of_lt hρ) s
      have : ρ^(2*s) = ρ^s * ρ^s := by ring
      rw [this]
      calc ρ^s * ρ^s
          ≤ ρ^s * 1 := mul_le_mul_of_nonneg_left (le_of_lt ρs_lt_1) ρs_nonneg
        _ = ρ^s := by ring

  have f_decomp := degreeProj_complete hr hrn f

  -- `f - regularize ρ d f = ∑_{s < m} (1 - ρ^s) f^{=s} + ∑_{m ≤ s ≤ maxDeg} f^{=s}`, where
  -- `m = min(d + 1, maxDeg + 1)`.
  have diff_expr : (fun S => f S - regularize ρ d f S) = fun S =>
      ∑ s ∈ Finset.range (min (d+1) (maxDeg n r + 1)), (1 - ρ^s) * degreeProj s f S +
      ∑ s ∈ Finset.Ico (min (d+1) (maxDeg n r + 1)) (maxDeg n r + 1), degreeProj s f S := by
    ext S
    have hf := congrFun (degreeProj_complete hr hrn f) S
    rw [hf]
    unfold regularize
    let m := min (d + 1) (maxDeg n r + 1)
    have hm_le : m ≤ maxDeg n r + 1 := min_le_right _ _
    have h_split : Finset.range (maxDeg n r + 1) = Finset.range m ∪ Finset.Ico m (maxDeg n r + 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have h_disj : Disjoint (Finset.range m) (Finset.Ico m (maxDeg n r + 1)) := by
      simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Ico]
      intro x hx
      omega
    conv_lhs => arg 1; rw [h_split, Finset.sum_union h_disj]
    have rearrange : ∀ (a b c : ℝ), (a + b) - c = (a - c) + b := by intro a b c; ring
    rw [rearrange]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring

  -- Compute the squared norm by orthogonality of the degree components.
  rw [diff_expr, l2NormSq]

  have lhs_eq : l2Inner (fun S => ∑ s ∈ Finset.range (min (d+1) (maxDeg n r + 1)), (1 - ρ^s) * degreeProj s f S +
                                   ∑ s ∈ Finset.Ico (min (d+1) (maxDeg n r + 1)) (maxDeg n r + 1), degreeProj s f S)
                         (fun S => ∑ s ∈ Finset.range (min (d+1) (maxDeg n r + 1)), (1 - ρ^s) * degreeProj s f S +
                                   ∑ s ∈ Finset.Ico (min (d+1) (maxDeg n r + 1)) (maxDeg n r + 1), degreeProj s f S) =
      ∑ s ∈ Finset.range (min (d+1) (maxDeg n r + 1)), (1 - ρ^s)^2 * l2NormSq (degreeProj s f) +
      ∑ s ∈ Finset.Ico (min (d+1) (maxDeg n r + 1)) (maxDeg n r + 1), l2NormSq (degreeProj s f) := by
    let m := min (d + 1) (maxDeg n r + 1)
    let M := maxDeg n r + 1
    let A : Slice n r → ℝ := fun S => ∑ s ∈ Finset.range m, (1 - ρ^s) * degreeProj s f S
    let B : Slice n r → ℝ := fun S => ∑ s ∈ Finset.Ico m M, degreeProj s f S

    have l2Inner_add_left : ∀ (f₁ f₂ g : Slice n r → ℝ),
        l2Inner (fun S => f₁ S + f₂ S) g = l2Inner f₁ g + l2Inner f₂ g := by
      intro f₁ f₂ g
      unfold l2Inner avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      ring
    have l2Inner_add_right : ∀ (f g₁ g₂ : Slice n r → ℝ),
        l2Inner f (fun S => g₁ S + g₂ S) = l2Inner f g₁ + l2Inner f g₂ := by
      intro f g₁ g₂
      unfold l2Inner avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      ring

    have expand : l2Inner (fun S => A S + B S) (fun S => A S + B S) =
        l2Inner A A + l2Inner A B + l2Inner B A + l2Inner B B := by
      rw [l2Inner_add_left, l2Inner_add_right, l2Inner_add_right]
      ring

    have l2Inner_smul_left : ∀ (c : ℝ) (f g : Slice n r → ℝ),
        l2Inner (fun S => c * f S) g = c * l2Inner f g := by
      intro c f g
      unfold l2Inner avg
      rw [show (∑ S, (c * f S) * g S) = c * (∑ S, f S * g S) by
        rw [Finset.mul_sum]; congr 1; funext S; ring]
      rw [mul_div_assoc]

    -- The cross terms vanish.
    have AB_zero : l2Inner A B = 0 := by
      show l2Inner (fun S => ∑ s ∈ Finset.range m, (1 - ρ^s) * degreeProj s f S)
                   (fun S => ∑ s ∈ Finset.Ico m M, degreeProj s f S) = 0
      rw [l2Inner_sum_left]
      apply Finset.sum_eq_zero
      intro s hs
      rw [l2Inner_smul_left, l2Inner_sum_right]
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro t ht
      have hst : s ≠ t := by
        have hs' : s < m := Finset.mem_range.mp hs
        have ht' : m ≤ t := (Finset.mem_Ico.mp ht).1
        omega
      have hs_le : s ≤ maxDeg n r := by
        have hs' : s < m := Finset.mem_range.mp hs
        have hm_le : m ≤ maxDeg n r + 1 := Nat.min_le_right _ _
        omega
      have ht_le : t ≤ maxDeg n r := by
        have ht' := (Finset.mem_Ico.mp ht).2
        omega
      exact l2Inner_degreeProj_orthog hr hrn s t hst hs_le ht_le f f

    have BA_zero : l2Inner B A = 0 := by
      show l2Inner (fun S => ∑ s ∈ Finset.Ico m M, degreeProj s f S)
                   (fun S => ∑ s ∈ Finset.range m, (1 - ρ^s) * degreeProj s f S) = 0
      rw [l2Inner_sum_left]
      apply Finset.sum_eq_zero
      intro t ht
      rw [l2Inner_sum_right]
      apply Finset.sum_eq_zero
      intro s hs
      rw [l2Inner_smul_right]
      rw [mul_eq_zero]; right
      have hts : t ≠ s := by
        have hs' : s < m := Finset.mem_range.mp hs
        have ht' : m ≤ t := (Finset.mem_Ico.mp ht).1
        omega
      have hs_le : s ≤ maxDeg n r := by
        have hs' : s < m := Finset.mem_range.mp hs
        have hm_le : m ≤ maxDeg n r + 1 := Nat.min_le_right _ _
        omega
      have ht_le : t ≤ maxDeg n r := by
        have ht' := (Finset.mem_Ico.mp ht).2
        omega
      exact l2Inner_degreeProj_orthog hr hrn t s hts ht_le hs_le f f

    -- Compute l2Inner A A using orthogonality within the sum
    have AA_eq : l2Inner A A =
        ∑ s ∈ Finset.range m, (1 - ρ^s)^2 * l2NormSq (degreeProj s f) := by
      show l2Inner (fun S => ∑ s ∈ Finset.range m, (1 - ρ^s) * degreeProj s f S)
                   (fun S => ∑ s ∈ Finset.range m, (1 - ρ^s) * degreeProj s f S) = _
      rw [l2Inner_sum_left]
      apply Finset.sum_congr rfl
      intro s hs
      rw [l2Inner_smul_left, l2Inner_sum_right]
      have diag_only : ∑ t ∈ Finset.range m, l2Inner (degreeProj s f) (fun S => (1 - ρ^t) * degreeProj t f S) =
          l2Inner (degreeProj s f) (fun S => (1 - ρ^s) * degreeProj s f S) := by
        rw [Finset.sum_eq_single s]
        · intro t ht hts
          rw [l2Inner_smul_right, mul_eq_zero]; right
          have hs_le : s ≤ maxDeg n r := by
            have hs' : s < m := Finset.mem_range.mp hs
            have hm_le : m ≤ maxDeg n r + 1 := Nat.min_le_right _ _
            omega
          have ht_le : t ≤ maxDeg n r := by
            have ht' : t < m := Finset.mem_range.mp ht
            have hm_le : m ≤ maxDeg n r + 1 := Nat.min_le_right _ _
            omega
          exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f
        · intro hs_not
          exact absurd hs hs_not
      rw [diag_only, l2Inner_smul_right]
      unfold l2NormSq
      ring

    -- Compute l2Inner B B using orthogonality
    have BB_eq : l2Inner B B =
        ∑ s ∈ Finset.Ico m M, l2NormSq (degreeProj s f) := by
      show l2Inner (fun S => ∑ s ∈ Finset.Ico m M, degreeProj s f S)
                   (fun S => ∑ s ∈ Finset.Ico m M, degreeProj s f S) = _
      rw [l2Inner_sum_left]
      apply Finset.sum_congr rfl
      intro s hs
      rw [l2Inner_sum_right]
      have diag_only : ∑ t ∈ Finset.Ico m M, l2Inner (degreeProj s f) (degreeProj t f) =
          l2Inner (degreeProj s f) (degreeProj s f) := by
        rw [Finset.sum_eq_single s]
        · intro t ht hts
          have hs_le : s ≤ maxDeg n r := by
            have hs' := (Finset.mem_Ico.mp hs).2
            omega
          have ht_le : t ≤ maxDeg n r := by
            have ht' := (Finset.mem_Ico.mp ht).2
            omega
          exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f
        · intro hs_not
          exact absurd hs hs_not
      rw [diag_only]
      rfl
    rw [expand, AB_zero, BA_zero, AA_eq, BB_eq]
    ring

  rw [lhs_eq]

  -- Compare term by term: on `s < m` use `(1 - ρ^s)² ≤ 1 - ρ^{2s}`; on `m ≤ s ≤ maxDeg` use
  -- `1 = (1 - ρ^{2s}) + ρ^{2s}` (when `m = d + 1`; otherwise this range is empty).

  let m := min (d + 1) (maxDeg n r + 1)
  let M := maxDeg n r + 1

  have hm_le_M : m ≤ M := min_le_right _ _
  have rhs_split : Finset.range M = Finset.range m ∪ Finset.Ico m M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro hx
      by_cases hxm : x < m
      · left; exact hxm
      · right; exact ⟨Nat.le_of_not_lt hxm, hx⟩
    · intro hx
      cases hx with
      | inl h => exact Nat.lt_of_lt_of_le h hm_le_M
      | inr h => exact h.2
  have h_disj_rhs : Disjoint (Finset.range m) (Finset.Ico m M) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have : x < m := Finset.mem_range.mp hx
    have : m ≤ x := (Finset.mem_Ico.mp hx').1
    omega

  have h_range_le : ∑ s ∈ Finset.range m, (1 - ρ^s)^2 * l2NormSq (degreeProj s f) ≤
                    ∑ s ∈ Finset.range m, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) := by
    apply Finset.sum_le_sum
    intro s _
    have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := by
      unfold l2NormSq l2Inner avg
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro S _
        exact mul_self_nonneg (degreeProj s f S)
      · exact Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (key_ineq s) hnorm_nonneg


  have h_Ico_eq : ∑ s ∈ Finset.Ico m M, l2NormSq (degreeProj s f) ≤
      ∑ s ∈ Finset.Ico m M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
      ∑ s ∈ Finset.Ico (d+1) M, ρ^(2*s) * l2NormSq (degreeProj s f) := by
    have hm_le_d1 : m ≤ d + 1 := min_le_left _ _
    have h_subset : Finset.Ico (d + 1) M ⊆ Finset.Ico m M := by
      intro x hx
      simp only [Finset.mem_Ico] at hx ⊢
      exact ⟨Nat.le_trans hm_le_d1 hx.1, hx.2⟩
    by_cases h_empty : m = M
    · -- If `m = M`, the left side is `0`.
      simp only [h_empty, Finset.Ico_self, Finset.sum_empty]
      apply add_nonneg
      · exact le_refl 0
      · apply Finset.sum_nonneg
        intro s _
        apply mul_nonneg
        · apply pow_nonneg (le_of_lt hρ)
        · unfold l2NormSq l2Inner avg
          apply div_nonneg
          · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
          · exact Nat.cast_nonneg _
    · have hm_lt_M : m < M := Nat.lt_of_le_of_ne hm_le_M h_empty
      by_cases h_d_le : d + 1 ≤ M
      · -- Case `d + 1 ≤ M`, so `m = d + 1`.
        have hm_eq : m = d + 1 := min_eq_left h_d_le
        rw [hm_eq]
        have combine : ∀ s ∈ Finset.Ico (d + 1) M, l2NormSq (degreeProj s f) =
            (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) + ρ^(2*s) * l2NormSq (degreeProj s f) := by
          intro s _
          ring
        calc ∑ s ∈ Finset.Ico (d + 1) M, l2NormSq (degreeProj s f)
            = ∑ s ∈ Finset.Ico (d + 1) M, ((1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
                                           ρ^(2*s) * l2NormSq (degreeProj s f)) := by
              apply Finset.sum_congr rfl combine
          _ = ∑ s ∈ Finset.Ico (d + 1) M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
              ∑ s ∈ Finset.Ico (d + 1) M, ρ^(2*s) * l2NormSq (degreeProj s f) := by
              rw [Finset.sum_add_distrib]
          _ ≤ _ := le_refl _
      · -- Case `M < d + 1` forces `m = M`.
        have h_d_gt : M < d + 1 := Nat.lt_of_not_le h_d_le
        have hm_eq : m = M := min_eq_right (le_of_lt h_d_gt)
        exact absurd hm_eq h_empty

  have rhs_combine : ∑ s ∈ Finset.range m, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
                     ∑ s ∈ Finset.Ico m M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) =
                     ∑ s ∈ Finset.range M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) := by
    rw [← Finset.sum_union h_disj_rhs, ← rhs_split]

  calc ∑ s ∈ Finset.range m, (1 - ρ^s)^2 * l2NormSq (degreeProj s f) +
       ∑ s ∈ Finset.Ico m M, l2NormSq (degreeProj s f)
      ≤ ∑ s ∈ Finset.range m, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
        (∑ s ∈ Finset.Ico m M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
         ∑ s ∈ Finset.Ico (d+1) M, ρ^(2*s) * l2NormSq (degreeProj s f)) := by
        linarith [h_range_le, h_Ico_eq]
    _ = (∑ s ∈ Finset.range m, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
         ∑ s ∈ Finset.Ico m M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f)) +
        ∑ s ∈ Finset.Ico (d+1) M, ρ^(2*s) * l2NormSq (degreeProj s f) := by ring
    _ = ∑ s ∈ Finset.range M, (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) +
        ∑ s ∈ Finset.Ico (d+1) M, ρ^(2*s) * l2NormSq (degreeProj s f) := by
        rw [rhs_combine]

/-- L² error bound without truncation: when `d ≥ maxDeg n r` and `0 < ρ < 1`, the regularization
error is at most the damping term `∑_s (1 - ρ^{2s})·‖f^{=s}‖₂²`. -/
lemma regularize_l2_error_simple (hr : 0 < r) (hrn : r < n)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ)
    (hd : maxDeg n r ≤ d) (f : Slice n r → ℝ) :
    l2NormSq (fun S => f S - regularize ρ d f S) ≤
      ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^(2*s)) * l2NormSq (degreeProj s f) := by
  -- For `d ≥ maxDeg n r`, `regularize ρ d f = T_ρ f`.
  have h_reg_eq_heat : regularize ρ d f = heatOp ρ f := by
    ext S
    unfold regularize heatOp
    have h_min : min (d + 1) (maxDeg n r + 1) = maxDeg n r + 1 := by omega
    rw [h_min]

  have h_diff : (fun S => f S - regularize ρ d f S) =
                (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^s) * degreeProj s f S) := by
    ext S
    rw [h_reg_eq_heat]
    unfold heatOp
    have h_f := degreeProj_complete hr hrn f
    conv_lhs => arg 1; rw [h_f]
    simp only []
    rw [← Finset.sum_sub_distrib]
    congr 1
    funext s
    ring

  rw [h_diff, l2NormSq]

  -- Pythagoras: `‖∑ c_s f^{=s}‖² = ∑ c_s² ‖f^{=s}‖²`.
  have pythagorean : l2Inner (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^s) * degreeProj s f S)
                             (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^s) * degreeProj s f S) =
      ∑ s ∈ Finset.range (maxDeg n r + 1), (1 - ρ^s)^2 * l2NormSq (degreeProj s f) := by
    let M := maxDeg n r + 1
    have l2Inner_add_left : ∀ (f₁ f₂ g : Slice n r → ℝ),
        l2Inner (fun S => f₁ S + f₂ S) g = l2Inner f₁ g + l2Inner f₂ g := by
      intro f₁ f₂ g
      unfold l2Inner avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro S _; ring
    have l2Inner_add_right : ∀ (f g₁ g₂ : Slice n r → ℝ),
        l2Inner f (fun S => g₁ S + g₂ S) = l2Inner f g₁ + l2Inner f g₂ := by
      intro f g₁ g₂
      unfold l2Inner avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro S _; ring
    have l2Inner_smul_left : ∀ (c : ℝ) (f g : Slice n r → ℝ),
        l2Inner (fun S => c * f S) g = c * l2Inner f g := by
      intro c f g
      unfold l2Inner avg
      rw [show (∑ S, (c * f S) * g S) = c * (∑ S, f S * g S) by
        rw [Finset.mul_sum]; congr 1; funext S; ring]
      rw [mul_div_assoc]
    rw [l2Inner_sum_left]
    apply Finset.sum_congr rfl
    intro s hs
    rw [l2Inner_smul_left, l2Inner_sum_right]
    have diag_only : ∑ t ∈ Finset.range M, l2Inner (degreeProj s f) (fun S => (1 - ρ^t) * degreeProj t f S) =
        l2Inner (degreeProj s f) (fun S => (1 - ρ^s) * degreeProj s f S) := by
      rw [Finset.sum_eq_single s]
      · intro t ht hts
        rw [l2Inner_smul_right, mul_eq_zero]; right
        have hs_le : s ≤ maxDeg n r := by
          have hs' : s < M := Finset.mem_range.mp hs
          omega
        have ht_le : t ≤ maxDeg n r := by
          have ht' : t < M := Finset.mem_range.mp ht
          omega
        exact l2Inner_degreeProj_orthog hr hrn s t hts.symm hs_le ht_le f f
      · intro hs_not
        exact absurd hs hs_not
    rw [diag_only, l2Inner_smul_right]
    unfold l2NormSq
    ring

  rw [pythagorean]

  -- `(1 - ρ^s)² ≤ 1 - ρ^{2s}` term by term.
  apply Finset.sum_le_sum
  intro s hs
  have hnorm_nonneg : 0 ≤ l2NormSq (degreeProj s f) := by
    unfold l2NormSq l2Inner avg
    apply div_nonneg
    · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
    · exact Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
  by_cases hs0 : s = 0
  · simp only [hs0, pow_zero, sub_self, sq, mul_zero]
    exact le_refl 0
  · have s_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have expand : (1 - ρ^s)^2 = 1 - 2*ρ^s + ρ^(2*s) := by ring
    rw [expand]
    suffices 2*ρ^(2*s) ≤ 2*ρ^s by linarith
    suffices ρ^(2*s) ≤ ρ^s by linarith
    have ρs_lt_1 : ρ^s < 1 := pow_lt_one₀ (le_of_lt hρ) hρ1 hs0
    have ρs_nonneg : 0 ≤ ρ^s := pow_nonneg (le_of_lt hρ) s
    have : ρ^(2*s) = ρ^s * ρ^s := by ring
    rw [this]
    calc ρ^s * ρ^s ≤ ρ^s * 1 := mul_le_mul_of_nonneg_left (le_of_lt ρs_lt_1) ρs_nonneg
      _ = ρ^s := by ring


end Slice.Fourier
