import Slice.Fiber.CardIdentities
import Slice.Fiber.EdgeSumIndicator
open Finset

/-! # Energy of an indicator through fiber counts

For every family `U` of `r`-subsets of `Fin n` (`0 < r < n`),
`ℰ(1_U) = (1 / (N(N-1))) · 𝔼_F[T(F) · (N - T(F))]`, where `N = n - r + 1`, the average is over
`(r-1)`-sets `F`, and `T(F) = fiberCount hr U F`. The proof rests on the fiber decomposition of
the edge sum, `edgeSum_indicator_via_fibers`.
-/

namespace Slice
open Probability

open BigOperators

variable {n r : ℕ}

noncomputable section

variable [DecidableEq (Fin n)]

/--
**Energy-threshold identity**: for `0 < r < n` and any family `U` of `r`-sets,
`ℰ(1_U) = (1 / (N(N-1))) · 𝔼_F[T(F) · (N - T(F))]`, where `N = n - r + 1` and
`T(F) = fiberCount hr U F`.

Each edge `(S, S')` of the Johnson graph corresponds to a fiber `F` and two distinct elements
`p, q ∉ F` with `S = F ∪ {p}` and `S' = F ∪ {q}`; it contributes to the energy iff exactly one
endpoint is in `U`. Within the fiber over `F` there are exactly `T(F) · (N - T(F))` such unordered
pairs. For left-compressed `U`, `T(F)` is the threshold of
`leftCompressed_threshold_characterization`.
-/
lemma energy_threshold_identity
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (N : ℕ) (hN : N = n - r + 1) :
    energy (indicator U) =
      (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
      avg (fun F : Slice n (r - 1) =>
        let T := (fiberCount hr U F : ℝ)
        T * ((N : ℝ) - T)) := by
  classical
  -- The normalizing denominator of the energy is positive.
  have hden_pos :
      (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ) :=
    energy_denom_pos hr hrn
  have hden_ne :
      (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ)) ≠ 0 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have : (0 : ℝ) < (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) :=
      mul_pos h2 hden_pos
    linarith

  rw [energy_eq_of_denom_ne_zero (f := indicator U) hden_ne]

  -- Decompose the edge sum over `(r-1)`-fibers.
  have hEdge := edgeSum_indicator_via_fibers hr U


  have hCard := slice_card_energy_identity hr hrn N hN

  calc edgeSum (indicator U) /
        ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ)))
      = (∑ F : Slice n (r - 1),
          (fiberCount hr U F : ℝ) *
            ((N : ℝ) - (fiberCount hr U F : ℝ))) /
        ((Fintype.card (Slice n r) : ℝ) * ((r : ℝ) * (n - r : ℝ))) := by
          have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
          have h_card_ne : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
            have : 0 < Fintype.card (Slice n r) := by
              have hrn_le : r ≤ n := Nat.le_of_lt hrn
              rw [Fintype.card_finset_len]
              simp [Fintype.card_fin]
              exact Nat.choose_pos hrn_le
            norm_cast
            omega
          have h_r_ne : (r : ℝ) ≠ 0 := by norm_cast; omega
          have h_nr_ne : (n - r : ℝ) ≠ 0 := by
            have : n - r ≠ 0 := by omega
            have hr_le_n : r ≤ n := Nat.le_of_lt hrn
            have : (n : ℝ) - (r : ℝ) = ((n - r) : ℕ) := by
              rw [Nat.cast_sub hr_le_n]
            rw [this]
            norm_cast
          field_simp [h2_ne, h_card_ne, h_r_ne, h_nr_ne]
          rw [hEdge, Finset.mul_sum]
          simp only [Fintype.card_fin]
          congr 1 with F
          have hr_le : r ≤ n := Nat.le_of_lt hrn
          have hN_eq : (N : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
            simp only [hN, Nat.cast_add, Nat.cast_one, Nat.cast_sub hr_le]
          rw [hN_eq]; ring
    _ = (∑ F : Slice n (r - 1),
          (fiberCount hr U F : ℝ) *
            ((N : ℝ) - (fiberCount hr U F : ℝ))) /
        ((Fintype.card (Slice n (r - 1)) : ℝ) * ((N : ℝ) * ((N - 1) : ℝ))) := by
          rw [hCard]
    _ = (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        ((∑ F : Slice n (r - 1),
            (fiberCount hr U F : ℝ) *
              ((N : ℝ) - (fiberCount hr U F : ℝ))) /
          (Fintype.card (Slice n (r - 1)) : ℝ)) := by
          field_simp
    _ = (1 / ((N : ℝ) * ((N - 1) : ℝ))) *
        avg (fun F : Slice n (r - 1) =>
          let T := (fiberCount hr U F : ℝ)
          T * ((N : ℝ) - T)) := by
          rfl


end
end Slice
