import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.Compression
open Finset

/-!
# Block bump argument: coordinate bump

The averaging step of the block-bump argument: if the block average exceeds `μ + κμ²`, some
individual coordinate's conditional mean does too (`block_bump_implies_coordinate_bump`). The
file also rewrites `blockAvgConditional` via slice-intersection cardinalities. Part of the
block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/--
**From block bump to coordinate bump**.

If `m > 0` and the block average satisfies `blockAvgConditional(1_U, m) ≥ μ + κμ²`, then some
coordinate `i ∈ [0, m)` has `αᵢ ≥ μ + κμ²`: if every value were below the threshold, so would
be their average.
-/
theorem _root_.Slice.UniqueTester.block_bump_implies_coordinate_bump
    (U : Finset (Slice n r))
    (m : ℕ) (hm : m ≤ n) (hm_pos : 0 < m)
    (μ : ℝ) (κ : ℝ)
    (h_block_bump : blockAvgConditional (indicator U) m hm ≥ μ + κ * μ^2) :
    ∃ (i : Fin m),
      conditionalMean (indicator U) (Fin.castLE hm i) ≥ μ + κ * μ^2 := by
  by_contra h_contra
  push Not at h_contra
  unfold blockAvgConditional at h_block_bump
  unfold avg at h_block_bump
  -- if every term were below `μ + κμ²`, so would be their sum divided by `m`
  have h_sum : ∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i) < (Fintype.card (Fin m)) * (μ + κ * μ^2) := by
    have h_card : Fintype.card (Fin m) = m := Fintype.card_fin m
    rw [h_card]
    have h_each : ∀ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i) < μ + κ * μ^2 := h_contra
    have h_m_pos_real : (0 : ℝ) < ↑m := Nat.cast_pos.mpr hm_pos
    have : ∀ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i) ≤ μ + κ * μ^2 :=
      fun i => le_of_lt (h_each i)
    have h_sum_le : ∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i) ≤ (m : ℝ) * (μ + κ * μ^2) := by
      calc ∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)
          ≤ ∑ i : Fin m, (μ + κ * μ^2) := Finset.sum_le_sum fun i _ => this i
        _ = (m : ℝ) * (μ + κ * μ^2) := by
          have h_card_eq : (Fintype.card (Fin m) : ℝ) = ↑m := by norm_num [Fintype.card_fin]
          rw [← h_card_eq]
          simp [Finset.sum_const, Fintype.card_fin]
          ring
    have i₀ : Fin m := ⟨0, Nat.zero_lt_of_lt hm_pos⟩
    have h_strict : conditionalMean (indicator U) (Fin.castLE hm i₀) < μ + κ * μ^2 := h_each i₀
    -- strict inequality in every term makes the sum strict
    by_contra h_not_lt
    push Not at h_not_lt
    have h_eq : ∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i) = (m : ℝ) * (μ + κ * μ^2) := by
      linarith [h_sum_le]
    exfalso
    have : ∑ j : Fin m, conditionalMean (indicator U) (Fin.castLE hm j) < ∑ j : Fin m, (μ + κ * μ^2) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact le_of_lt (h_each j)
      · exact ⟨i₀, Finset.mem_univ i₀, h_strict⟩
    have h_const_sum : ∑ j : Fin m, (μ + κ * μ^2 : ℝ) = (m : ℝ) * (μ + κ * μ^2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      show ↑(Fintype.card (Fin m)) * (μ + κ * μ^2) = ↑m * (μ + κ * μ^2)
      simp only [Fintype.card_fin]
    rw [h_const_sum] at this
    linarith [h_eq, this]
  have h_card : Fintype.card (Fin m) = m := Fintype.card_fin m
  have h_m_pos : (0 : ℝ) < Fintype.card (Fin m) := by
    rw [h_card]; exact Nat.cast_pos.mpr hm_pos
  have h_avg : (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (Fintype.card (Fin m)) < μ + κ * μ^2 := by
    have : (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) < (Fintype.card (Fin m)) * (μ + κ * μ^2) := h_sum
    calc (∑ i : Fin m, conditionalMean (indicator U) (Fin.castLE hm i)) / (Fintype.card (Fin m))
        < ((Fintype.card (Fin m)) * (μ + κ * μ^2)) / (Fintype.card (Fin m)) := by
          exact div_lt_div_of_pos_right this h_m_pos
      _ = μ + κ * μ^2 := by field_simp
  linarith

end -- noncomputable section

/-- The block average of conditional means of `1_U` over `A_m = [0, m)`, for `0 < r < n`, as an
average over slices: `blockAvgConditional(1_U, m) = (n/r) · (1/m) · E_S[1_U(S) · |S ∩ A_m|]`. -/
lemma _root_.Slice.UniqueTester.blockAvgConditional_indicator_via_intersections
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (m : ℕ) (hm : m ≤ n) :
  let A_m := block n m hm
  blockAvgConditional (indicator U) m hm
  =
  ((n : ℝ) / (r : ℝ)) * (1 / (m : ℝ)) *
    avg (fun S : Slice n r =>
      (indicator U S) * ((S.1 ∩ A_m).card : ℝ)) := by
  classical
  intro A_m
  have : blockAvgConditional (indicator U) m hm
        = avg (fun i : Fin m =>
                  conditionalMean (indicator U)
                    (Fin.castLE hm i)) := rfl
  have havg :
    avg (fun i : Fin m =>
      conditionalMean (indicator U) (Fin.castLE hm i))
    =
    (∑ i : Fin m,
      conditionalMean (indicator U) (Fin.castLE hm i))
      / (m : ℝ) :=
    avg_fin_eq_sum_div
      (g := fun i : Fin m =>
        conditionalMean (indicator U) (Fin.castLE hm i))
  -- the block sum identity `sum_condMean_block_to_setsum`
  have hsum :
    (∑ i : Fin m,
      conditionalMean (indicator U) (Fin.castLE hm i))
    =
    (n : ℝ) / r *
      avg (fun S : Slice n r =>
        (indicator U S) * ((S.1 ∩ A_m).card : ℝ)) := by
    simpa [A_m] using
      sum_condMean_block_to_setsum
        (hr:=hr) (hrn:=hrn) (U:=U) (m:=m) (hm:=hm)
  calc
    blockAvgConditional (indicator U) m hm
        = avg (fun i : Fin m =>
                conditionalMean (indicator U) (Fin.castLE hm i)) := this
    _ = ((∑ i : Fin m,
            conditionalMean (indicator U) (Fin.castLE hm i))
          / (m : ℝ)) := havg
    _ = (((n : ℝ) / r) *
          avg (fun S : Slice n r =>
            (indicator U S) * ((S.1 ∩ A_m).card : ℝ)))
          / (m : ℝ) := by simpa [A_m] using congrArg (fun x => x / (m : ℝ)) hsum
    _ = ((n : ℝ) / r) *
          (avg (fun S : Slice n r =>
              (indicator U S) * ((S.1 ∩ A_m).card : ℝ)) / (m : ℝ)) := by
          ring_nf
    _ = ((n : ℝ) / r) *
          ((1 / (m : ℝ)) *
            avg (fun S : Slice n r =>
              (indicator U S) * ((S.1 ∩ A_m).card : ℝ))) := by
          simp [div_eq_mul_inv, mul_comm, mul_assoc]
    _ = ((n : ℝ) / r) * (1 / (m : ℝ)) *
          avg (fun S : Slice n r =>
            (indicator U S) * ((S.1 ∩ A_m).card : ℝ)) := by
          ring_nf


end
end Slice
