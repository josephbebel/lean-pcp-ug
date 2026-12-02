import Mathlib.Data.List.TakeDrop

/-!
# Correctness of first-match scans

A scan that keeps the first hit and advances one candidate on each miss
agrees with `List.find?` on every scanned prefix. Its state after a
complete miss can represent exhaustion or the next counter value.
-/

namespace ForMathlib

/-- A scan of one more candidate keeps an earlier match, or tests the new candidate. -/
theorem find?_take_succ {α : Type*} (candidates : List α) (test : α → Bool)
    (i : ℕ) (hi : i < candidates.length) :
    (candidates.take (i + 1)).find? test =
      ((candidates.take i).find? test).orElse
        (fun _ => if test candidates[i] then some candidates[i] else none) := by
  rw [List.take_succ_eq_append_getElem hi, List.find?_append]
  simp

/-- All candidates in the scanned prefix fail if their indexed tests are false. -/
theorem find?_take_eq_none_of_getElem {α : Type*} (candidates : List α)
    (test : α → Bool) (i : ℕ)
    (hfail : ∀ j (hj : j < candidates.length), j < i → test candidates[j] = false) :
    (candidates.take i).find? test = none := by
  apply List.find?_eq_none.mpr
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hji : j < i := Nat.lt_of_lt_of_le hj (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hjc : j < candidates.length :=
    Nat.lt_of_lt_of_le hj (by rw [List.length_take]; exact Nat.min_le_right _ _)
  simp only [List.getElem_take, hfail j hjc hji, Bool.false_eq_true, not_false_eq_true]

/-- A first-match scan returns the retained state of the first matching candidate. If the
prefix contains no match, the state is the pending state at the next index. -/
theorem firstMatchScan_eq_find?_take {α σ : Type*}
    (candidates : List α) (test : α → Bool)
    (scan pending : ℕ → σ) (found : α → σ)
    (hinit : scan 0 = pending 0)
    (hkeep : ∀ i < candidates.length, ∀ a, scan i = found a → scan (i + 1) = found a)
    (hadvance : ∀ i (hi : i < candidates.length), scan i = pending i →
      scan (i + 1) = if test candidates[i] then found candidates[i] else pending (i + 1))
    (i : ℕ) (hi : i ≤ candidates.length) :
    scan i = ((candidates.take i).find? test).elim (pending i) found := by
  induction i with
  | zero => simpa using hinit
  | succ i ih =>
    have hi' : i < candidates.length := hi
    have hprev := ih (Nat.le_of_lt hi')
    rw [find?_take_succ candidates test i hi']
    cases hfind : (candidates.take i).find? test with
    | some a =>
      exact hkeep i hi' a (by simpa only [hfind, Option.elim_some] using hprev)
    | none =>
      have hstep := hadvance i hi' (by simpa only [hfind, Option.elim_none] using hprev)
      cases htest : test candidates[i] <;> simpa [htest] using hstep

end ForMathlib
