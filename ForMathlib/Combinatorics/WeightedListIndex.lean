import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Sort

/-!
# Indexing lists with multiplicities

An index in the expanded list can be resolved by subtracting whole block lengths.
The lookup preserves the input order and skips elements of multiplicity zero.
-/

namespace ForMathlib

variable {α β : Type*}

/-- Look up an element by its index after repeating each entry by its multiplicity. -/
def weightedListGet? (weight : α → ℕ) : List α → ℕ → Option α
  | [], _ => none
  | a :: rest, i =>
    if i < weight a then some a else weightedListGet? weight rest (i - weight a)

theorem weightedListGet?_eq_getElem? (weight : α → ℕ) (l : List α) (i : ℕ) :
    weightedListGet? weight l i = (l.flatMap fun a => List.replicate (weight a) a)[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a rest ih =>
    simp only [weightedListGet?, List.flatMap_cons]
    by_cases hi : i < weight a
    · rw [ite_eq_left hi, List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    · rw [ite_eq_right hi, List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
      simpa only [List.length_replicate] using ih (i - weight a)

theorem weightedListGet?_map (f : α → β) (weight : β → ℕ) (l : List α) (i : ℕ) :
    weightedListGet? weight (l.map f) i =
      (weightedListGet? (fun a => weight (f a)) l i).map f := by
  induction l generalizing i with
  | nil => rfl
  | cons a rest ih =>
    by_cases hi : i < weight (f a)
    · simp [weightedListGet?, hi]
    · simpa [weightedListGet?, hi] using ih (i - weight (f a))

theorem length_flatMap_replicate (weight : α → ℕ) (l : List α) :
    (l.flatMap fun a => List.replicate (weight a) a).length = (l.map weight).sum := by
  simp [List.length_flatMap]

theorem weightedListGet?_eq_none_iff (weight : α → ℕ) (l : List α) (i : ℕ) :
    weightedListGet? weight l i = none ↔ (l.map weight).sum ≤ i := by
  rw [weightedListGet?_eq_getElem?, List.getElem?_eq_none_iff, length_flatMap_replicate]

/-- Each element occupies the interval of indices starting at its prefix weight. -/
theorem weightedListGet?_prefix (weight : α → ℕ) (before after : List α) (a : α)
    {i : ℕ} (hi : i < weight a) :
    weightedListGet? weight (before ++ a :: after) ((before.map weight).sum + i) = some a := by
  rw [weightedListGet?_eq_getElem?, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [length_flatMap_replicate]; omega),
    length_flatMap_replicate, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hi)]
  exact List.getElem?_replicate_of_lt hi

/-- Filtering after replication is equivalent to assigning zero weight to removed entries. -/
theorem flatMap_replicate_ite (test : α → Bool) (weight : α → ℕ) (l : List α) :
    (l.flatMap fun a => List.replicate (if test a then weight a else 0) a) =
      (l.flatMap fun a => List.replicate (weight a) a).filter test := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : test a <;> simp [ha, ih]

/-- Sorting a filtered finset retains the order of its entries in the full sorted list. -/
theorem sort_filter_eq_filter_sort [LinearOrder α] (s : Finset α)
    (test : α → Prop) [DecidablePred test] :
    (s.filter test).sort (· ≤ ·) = (s.sort (· ≤ ·)).filter fun a => decide (test a) := by
  let filtered := (s.sort (· ≤ ·)).filter fun a => decide (test a)
  have hset : filtered.toFinset = s.filter test := by
    ext a
    simp [filtered]
  rw [← hset]
  exact (List.toFinset_sort (· ≤ ·) ((Finset.sort_nodup _ _).filter _)).mpr
    ((Finset.pairwise_sort _ _).filter _)

/-- A fold step keeps a selected entry, or updates the residual index until it finds one. -/
def weightedIndexStep (weight : α → ℕ) (state : ℕ × Option α) (a : α) : ℕ × Option α :=
  if state.2.isSome then state
  else if state.1 < weight a then (state.1, some a) else (state.1 - weight a, none)

theorem foldl_weightedIndexStep_some (weight : α → ℕ) (l : List α) (i : ℕ) (a : α) :
    l.foldl (weightedIndexStep weight) (i, some a) = (i, some a) := by
  induction l with
  | nil => rfl
  | cons b rest ih => simpa [weightedIndexStep] using ih

theorem foldl_weightedIndexStep_result (weight : α → ℕ) (l : List α) (i : ℕ) :
    (l.foldl (weightedIndexStep weight) (i, none)).2 = weightedListGet? weight l i := by
  induction l generalizing i with
  | nil => rfl
  | cons a rest ih =>
    by_cases hi : i < weight a
    · simp [weightedListGet?, weightedIndexStep, hi, foldl_weightedIndexStep_some]
    · simpa [weightedListGet?, weightedIndexStep, hi] using ih (i - weight a)

end ForMathlib
