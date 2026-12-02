import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-! Read a bounded window of a list by its zero-based indices. -/

/-- If a window fits inside a list, defaulted indexing across the window
agrees with dropping the prefix and taking the window length. -/
theorem List.map_range_getD_eq_take_drop {α : Type*} (l : List α)
    (offset width : ℕ) (default : α) (h : offset + width ≤ l.length) :
    (List.range width).map (fun i => l.getD (offset + i) default) =
      (l.drop offset).take width := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i hi _
    have hwidth : i < width := by simpa using hi
    have hlt : offset + i < l.length := by omega
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hlt,
      List.getElem_take, List.getElem_drop]

/-- Consecutive windows of the same width concatenate to a prefix of the list. -/
theorem List.flatMap_range_take_drop_eq_take {α : Type*} (l : List α)
    (count width : ℕ) :
    (List.range count).flatMap (fun i => (l.drop (i * width)).take width) =
      l.take (count * width) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      (List.take_add (l := l) ..).symm
