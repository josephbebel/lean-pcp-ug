import Mathlib.Algebra.BigOperators.Field
import Slice.Fiber.Count
import Slice.Card
import Slice.Walk
open Finset

/-! # Mean-threshold identity

For a family `U` of `r`-subsets of `Fin n` with mean `μ = 𝔼[1_U]`,
`μ = 𝔼_F[T(F) / N]` (`mean_threshold_identity`), where the average is over `(r-1)`-sets `F`,
`T(F) = fiberCount hr U F` and `N = n - r + 1` is the fiber size; equivalently
`𝔼_F[T(F)] = μ · N` (`avg_threshold_equals_muN`).
-/

namespace Slice
open Probability

open BigOperators

variable {n r : ℕ}

noncomputable section

variable [DecidableEq (Fin n)]
variable (hr : 0 < r) (hrn : r < n)

/--
**Mean-threshold identity**: for `r ≤ n`,
`𝔼[1_U] = 𝔼_F[T(F) / N]`, where `T(F) = fiberCount hr U F` and `N = n - r + 1` is the fiber size.

The identity follows from a double-counting argument: each pair `(S, x)` with `S ∈ U` and
`x ∈ S` corresponds to the pair `(F, x)` with `F = S \ {x}`, so `∑_F T(F) = |U| · r`
(`sum_fiberCount`); together with `|Slice n (r-1)| · N = r · |Slice n r|` this gives the formula.
-/
lemma mean_threshold_identity
    (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (N : ℕ) (hN : N = n - r + 1) :
    mean (indicator U) =
      avg (fun F : Slice n (r - 1) =>
        (fiberCount hr U F : ℝ) / (N : ℝ)) := by
  classical

  -- Sum of fiber counts equals |U| · r
  have h_sum_fiber : (∑ F : Slice n (r - 1), (fiberCount hr U F : ℝ)) = (U.card : ℝ) * r := by
    have := sum_fiberCount hr U
    norm_cast

  -- Binomial identity: |Ω_{n,r-1}| · N = r · |Ω_{n,r}|
  have h_binom : (Fintype.card (Slice n (r - 1)) : ℝ) * (N : ℝ) =
      (r : ℝ) * (Fintype.card (Slice n r) : ℝ) := by
    have h_nat := slice_card_mul_identity (n:=n) hr
    have h_N_eq : (N : ℕ) = n - (r - 1) := by
      rw [hN]
      have hr_ge_1 : 1 ≤ r := hr
      omega
    norm_cast at h_nat ⊢
    rw [h_N_eq]
    exact h_nat

  unfold mean avg
  rw [← Finset.sum_div, h_sum_fiber]

  have h_mean_eq : (Finset.univ.sum (indicator U)) / (Fintype.card (Slice n r) : ℝ) =
      (U.card : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
    unfold indicator
    rw [Finset.sum_ite_mem]
    simp

  rw [h_mean_eq]

  have h_card_r_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
    norm_cast
    have : Fintype.card (Slice n r) = Nat.choose n r := by
      rw [Fintype.card_finset_len]
      simp [Fintype.card_fin]
    rw [this]
    exact Nat.choose_pos hrn

  have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr

  have h_card_r1_pos : (0 : ℝ) < Fintype.card (Slice n (r - 1)) := by
    norm_cast
    have : Fintype.card (Slice n (r - 1)) = Nat.choose n (r - 1) := by
      rw [Fintype.card_finset_len]
      simp [Fintype.card_fin]
    rw [this]
    have hr1_le_n : r - 1 ≤ n := by omega
    exact Nat.choose_pos hr1_le_n

  have h_N_pos : (0 : ℝ) < N := by
    rw [hN]
    norm_cast
    omega

  field_simp [h_card_r_pos.ne', h_r_pos.ne', h_card_r1_pos.ne', h_N_pos.ne']
  -- After clearing denominators, use `h_binom`.
  calc (U.card : ℝ) * (N : ℝ) * (Fintype.card (Slice n (r - 1)) : ℝ)
      = (U.card : ℝ) * ((Fintype.card (Slice n (r - 1)) : ℝ) * (N : ℝ)) := by ring
    _ = (U.card : ℝ) * ((r : ℝ) * (Fintype.card (Slice n r) : ℝ)) := by rw [h_binom]
    _ = (U.card : ℝ) * (r : ℝ) * (Fintype.card (Slice n r) : ℝ) := by ring
    _ = (U.card : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r : ℝ) := by ring

/--
**Rescaled mean-threshold identity**: `𝔼_F[T(F)] = μ · N` for `μ = 𝔼[1_U]`, `r ≤ n` and
`N = n - r + 1`; `mean_threshold_identity` multiplied by `N`.
-/
lemma avg_threshold_equals_muN
  (hrn : r ≤ n)
  (U : Finset (Slice n r))
  (μ : ℝ) (hμ : μ = mean (indicator U))
  (N : ℕ) (hN : N = n - r + 1) :
  avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ))
  = μ * (N : ℝ) := by
  classical
  have h_mean := mean_threshold_identity hr hrn U N hN
  have h_avg_div : avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ) / (N : ℝ)) * (N : ℝ) =
      avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ)) := by
    unfold avg
    rw [← Finset.sum_div]
    -- `N ≥ 1` since `r ≤ n`.
    have hN_pos : (0 : ℝ) < N := by
      rw [hN]
      norm_cast
      omega
    field_simp [hN_pos.ne']
  calc avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ))
      = avg (fun F : Slice n (r - 1) => (fiberCount hr U F : ℝ) / (N : ℝ)) * (N : ℝ) := by
        rw [h_avg_div]
    _ = mean (indicator U) * (N : ℝ) := by
        rw [h_mean]
    _ = μ * (N : ℝ) := by
        rw [← hμ]


end
end Slice
