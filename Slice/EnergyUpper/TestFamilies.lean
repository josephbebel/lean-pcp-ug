import Slice.EnergyUpper.TT1Structure
open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-!
# The empty test family

Properties of the empty family, used as a test family to determine the off-diagonal polynomial
coefficients: it is left-compressed, and all its fiber thresholds, hence `sumT` and `sumT_sq`,
vanish.
-/

/-- The empty family is left-compressed. -/
lemma _root_.Slice.UniqueTester.empty_leftCompressed {n r : ℕ} [DecidableEq (Fin n)] :
    Slice.LeftCompressed (∅ : Finset (Slice n r)) := by
  intro i j hij S hS
  exact absurd hS (Finset.notMem_empty _)

/-- Every fiber threshold `fiberT hr U F` is zero when `U = ∅`. -/
lemma _root_.Slice.UniqueTester.all_fiberT_zero_when_empty
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (hU_empty : U = ∅) :
    ∀ F : Slice n (r - 1), fiberT hr U F = 0 := by
  intro F
  unfold fiberT fiberCount
  rw [hU_empty]
  have h_filter_empty : ((fiberChoices F).attach.filter fun x =>
      fiberMember (by omega : 0 < r) F x.1
        (by have : x.1 ∈ fiberChoices F := x.2
            exact (mem_fiberChoices (F:=F) (x:=x.1)).1 this)
        ∈ (∅ : Finset (Slice n r))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    exact Finset.notMem_empty _
  simp only [h_filter_empty, Finset.card_empty, Nat.cast_zero]

/-- The threshold sum `sumT` is zero for the empty family. -/
lemma _root_.Slice.UniqueTester.sumT_zero_when_empty
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (hU_empty : U = ∅) :
    sumT hr U = 0 := by
  unfold sumT
  apply Finset.sum_eq_zero
  intro F _
  exact all_fiberT_zero_when_empty hr U hU_empty F

/-- The squared threshold sum `sumT_sq` is zero for the empty family. -/
lemma _root_.Slice.UniqueTester.sumT_sq_zero_when_empty
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r) (U : Finset (Slice n r))
    (hU_empty : U = ∅) :
    sumT_sq hr U = 0 := by
  unfold sumT_sq fiberT
  apply Finset.sum_eq_zero
  intro F _
  have := all_fiberT_zero_when_empty hr U hU_empty F
  unfold fiberT at this
  rw [this]
  simp
end
end Slice
