import Slice.EnergyUpper.Kr2.Defs
import Slice.Fiber.ThresholdCharacterization

/-!
# Threshold predicates for fibers

The predicates `isInThreshold` (coordinate `i ∉ F` with `fiberRank F i < fiberCount F`),
`isInBothThresholds` for a pair of fibers, and `isValidKr2Triple` for the triples `(K, a, b)`
that parametrize the fiber pairs with overlap `r - 2`, with their decidability instances.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Coordinate `i` is *in threshold* for the fiber `F`: `i ∉ F` and
`fiberRank F i < fiberCount F`, i.e. `i` is among the first `T(F)` coordinates of the complement
of `F`.
-/
def _root_.Slice.UniqueTester.isInThreshold {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F : Slice n (r - 1)) (i : Fin n) : Prop :=
  i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F

/-- Decidability of the `isInThreshold` predicate. -/
instance _root_.Slice.UniqueTester.isInThreshold.decidable {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F : Slice n (r - 1)) (i : Fin n) : Decidable (isInThreshold hr_pos U F i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Unfolding equation: the conjunction `i ∉ F ∧ fiberRank F i < fiberCount F` is
`isInThreshold`. -/
theorem _root_.Slice.UniqueTester.isInThreshold_eq {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F : Slice n (r - 1)) (i : Fin n) :
    (i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F) =
    isInThreshold hr_pos U F i := rfl

/-- Coordinate `i` is in threshold for both fibers `F₁` and `F₂`; `innerCount F₁ F₂` counts
such coordinates.
-/
def _root_.Slice.UniqueTester.isInBothThresholds {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) (i : Fin n) : Prop :=
  isInThreshold hr_pos U F₁ i ∧ isInThreshold hr_pos U F₂ i

/-- Decidability of the `isInBothThresholds` predicate. -/
instance _root_.Slice.UniqueTester.isInBothThresholds.decidable {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) (i : Fin n) : Decidable (isInBothThresholds hr_pos U F₁ F₂ i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Unfolding equation: the expanded four-fold conjunction is `isInBothThresholds`. -/
theorem _root_.Slice.UniqueTester.isInBothThresholds_eq {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) (i : Fin n) :
    (i ∉ (F₁ : Finset _) ∧ fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
     i ∉ (F₂ : Finset _) ∧ fiberRank F₂ i < fiberCount hr_pos U F₂) =
    isInBothThresholds hr_pos U F₁ F₂ i := by
  simp only [isInBothThresholds, isInThreshold, and_assoc]

/-- A triple `(K, a, b)` parametrizing a fiber pair with overlap `r - 2`: `|K| = r - 2`, and
`a`, `b` are distinct elements not in `K`. The pair is `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}`.
-/
def _root_.Slice.UniqueTester.isValidKr2Triple {n r : ℕ} (K : Finset (Fin n)) (a b : Fin n) : Prop :=
  K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b

/-- Decidability of `isValidKr2Triple`. -/
instance _root_.Slice.UniqueTester.isValidKr2Triple.decidable {n r : ℕ} [DecidableEq (Fin n)]
    (K : Finset (Fin n)) (a b : Fin n) : Decidable (isValidKr2Triple (r := r) K a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end
end Slice
