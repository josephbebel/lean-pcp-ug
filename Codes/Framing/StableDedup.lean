import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.Dedup

/-!
# Deduplication that preserves last occurrences

Mathlib's `List.dedup` preserves the last occurrence of each entry.
Reversing before and after Frontier's first-occurrence eraser gives
the same list in polynomial time.
-/

namespace Codes

open Turing.MultiTapeTM

theorem eraseDupsBy_eq_snoc {α : Type*} [DecidableEq α] (words : List α) (word : α) :
    (words ++ [word]).eraseDupsBy (fun a b => decide (a = b)) =
      if word ∈ words then words.eraseDupsBy (fun a b => decide (a = b))
      else words.eraseDupsBy (fun a b => decide (a = b)) ++ [word] := by
  rw [List.eraseDupsBy_eq_foldl, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, ← List.eraseDupsBy_eq_foldl]
  have h : ((words.eraseDupsBy (fun a b => decide (a = b))).any
      (fun a => decide (word = a))) = true ↔ word ∈ words := by
    rw [List.any_eq_true]
    simp [List.mem_eraseDupsBy_eq]
  by_cases hw : word ∈ words
  · simp [h.mpr hw, hw]
  · have hfalse : ((words.eraseDupsBy (fun a b => decide (a = b))).any
        (fun a => decide (word = a))) = false := Bool.eq_false_iff.mpr (mt h.mp hw)
    simp [hfalse, hw]

theorem dedup_eq_reverse_eraseDupsBy {α : Type*} [DecidableEq α] (words : List α) :
    words.dedup = (words.reverse.eraseDupsBy (fun a b => decide (a = b))).reverse := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    rw [List.dedup_cons, List.reverse_cons, eraseDupsBy_eq_snoc]
    by_cases h : word ∈ words <;> simp [h, ih]

open ComputableInPolyTime in
/-- Stable last-occurrence deduplication of a computed Frontier-encoded list. -/
theorem computableInPolyTime_dedup {γ α : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {words : γ → List α}
    (hw : ComputableInPolyTime words encIn (encList enc)) :
    ComputableInPolyTime (fun x => (words x).dedup) encIn (encList enc) := by
  have hrev := (listReverse enc).comp hw
  have herase : ComputableInPolyTime
      (fun x => ((words x).reverse).eraseDupsBy fun a b => decide (a = b)) encIn (encList enc) :=
    eraseDupsByWithInput hrev (decide_eq' (fst _ _).snd' (snd _ _))
  convert (listReverse enc).comp herase using 1
  funext x
  exact dedup_eq_reverse_eraseDupsBy (words x)

end Codes
