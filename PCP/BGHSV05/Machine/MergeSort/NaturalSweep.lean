import PCP.BGHSV05.Machine.MergeSort.Natural

/-!
# A left-to-right recursion for one natural merge pass

`PCP.BGHSV05.natPass` is defined right-to-left: `sortedRuns` recurses on the *head* of the list
through `consRun`, so its equations describe what happens when an element is pushed on the
front.  A Turing machine sweeping a tape works the other way — it discovers a run boundary the
moment it reads a descent, and emits the merge of two completed runs before it has seen the
rest of the input.

This file gives the left-to-right view, which is the form the induction over the machine's
sweep uses.

* `splitRun le a l` peels off the maximal non-decreasing run that starts at `a`, returning the
  rest of that run and the input that follows it.  This is exactly what a left-to-right scan
  computes: it stops at the first `b` with `¬ le a b`.
* `sortedRuns_cons_splitRun` says that peeling is `sortedRuns`.
* `natPass_cons_single` and `natPass_cons_pair` turn one pass into a two-runs-at-a-time
  recursion:

  ```
  natPass le (a :: l) = List.merge (a :: r₁) (b :: r₂) le ++ natPass le t₂
  ```

  where `a :: r₁` and `b :: r₂` are the next two runs and `t₂` is what follows them.  A machine
  loop whose invariant is "what has been emitted, followed by one pass of what remains, is one
  pass of the original" steps exactly along this recursion.
-/

namespace PCP.BGHSV05
section

variable {α : Type*}

/-! ### Peeling off one run, left to right -/

/-- `splitRun le a l` splits `l` at the first descent after `a`: the first component is the rest
of the maximal non-decreasing run that starts at `a`, and the second is what follows it. -/
def splitRun (le : α → α → Bool) (a : α) : List α → List α × List α
  | [] => ([], [])
  | b :: l => if le a b then (b :: (splitRun le b l).1, (splitRun le b l).2) else ([], b :: l)

@[simp] theorem splitRun_nil (le : α → α → Bool) (a : α) :
    splitRun le a ([] : List α) = ([], []) := rfl

theorem splitRun_cons (le : α → α → Bool) (a b : α) (l : List α) :
    splitRun le a (b :: l) =
      if le a b then (b :: (splitRun le b l).1, (splitRun le b l).2) else ([], b :: l) := rfl

@[simp] theorem splitRun_cons_of_le {le : α → α → Bool} {a b : α} (h : le a b = true)
    (l : List α) :
    splitRun le a (b :: l) = (b :: (splitRun le b l).1, (splitRun le b l).2) := by
  rw [splitRun_cons, ite_eq_left h]

@[simp] theorem splitRun_cons_of_not_le {le : α → α → Bool} {a b : α} (h : le a b = false)
    (l : List α) :
    splitRun le a (b :: l) = ([], b :: l) := by
  rw [splitRun_cons, ite_eq_right (by simp [h])]

/-- Peeling a run partitions the input. -/
theorem splitRun_append (le : α → α → Bool) (a : α) (l : List α) :
    (splitRun le a l).1 ++ (splitRun le a l).2 = l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      by_cases h : le a b
      · rw [splitRun_cons_of_le h]
        simpa using ih b
      · rw [splitRun_cons_of_not_le (by simpa using h)]
        simp

/-- The two parts of a peeled run have lengths summing to the input's. -/
theorem splitRun_length (le : α → α → Bool) (a : α) (l : List α) :
    (splitRun le a l).1.length + (splitRun le a l).2.length = l.length := by
  conv_rhs => rw [← splitRun_append le a l]
  simp

/-- What follows a peeled run is a strictly shorter suffix — the sweep's termination measure. -/
theorem splitRun_snd_length_lt (le : α → α → Bool) (a : α) (l : List α) :
    (splitRun le a l).2.length < l.length + 1 := by
  have := splitRun_length le a l
  omega

/-- **Peeling is `sortedRuns`.**  The greedy right-to-left decomposition and the left-to-right
scan produce the same runs. -/
theorem sortedRuns_cons_splitRun (le : α → α → Bool) (a : α) (l : List α) :
    sortedRuns le (a :: l) =
      (a :: (splitRun le a l).1) :: sortedRuns le (splitRun le a l).2 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      by_cases h : le a b
      · rw [splitRun_cons_of_le h, sortedRuns_cons, ih b, consRun_cons_cons, ite_eq_left h]
      · have h' : le a b = false := by simpa using h
        rw [splitRun_cons_of_not_le h', sortedRuns_cons]
        obtain ⟨r, rs, hr⟩ := sortedRuns_cons_shape le b l
        rw [hr, consRun_cons_cons, ite_eq_right (by simp [h'])]

/-! ### One pass, two runs at a time -/

@[simp] theorem natPass_nil (le : α → α → Bool) : natPass le ([] : List α) = [] := rfl

/-- **The last step of a sweep.**  When only one run remains it is emitted unchanged. -/
theorem natPass_cons_single (le : α → α → Bool) (a : α) (l : List α)
    (h : (splitRun le a l).2 = []) :
    natPass le (a :: l) = a :: (splitRun le a l).1 := by
  rw [natPass, sortedRuns_cons_splitRun, h, sortedRuns_nil, mergeRunsPass_singleton]
  simp

/-- **One step of a sweep.**  The next two runs are merged and emitted, and the pass continues
on what follows them. -/
theorem natPass_cons_pair (le : α → α → Bool) (a : α) (l : List α) (b : α) (l₂ : List α)
    (h : (splitRun le a l).2 = b :: l₂) :
    natPass le (a :: l) =
      List.merge (a :: (splitRun le a l).1) (b :: (splitRun le b l₂).1) le
        ++ natPass le (splitRun le b l₂).2 := by
  rw [natPass, sortedRuns_cons_splitRun, h, sortedRuns_cons_splitRun,
    mergeRunsPass_cons_cons, List.flatten_cons, natPass]

/-! ### The sweep's measure and accounting -/

/-- **The sweep's termination measure.**  After emitting the merge of two runs, strictly less
input remains. -/
theorem splitRun_pair_length_lt (le : α → α → Bool) (a : α) (l : List α) (b : α) (l₂ : List α)
    (h : (splitRun le a l).2 = b :: l₂) :
    (splitRun le b l₂).2.length < l.length := by
  have h1 := splitRun_length le a l
  have h2 := splitRun_length le b l₂
  rw [h] at h1
  simp only [List.length_cons] at h1
  omega

/-- Merging preserves the total length. -/
theorem length_merge (le : α → α → Bool) (r₁ r₂ : List α) :
    (List.merge r₁ r₂ le).length = r₁.length + r₂.length := by
  simp

/-- **The sweep's accounting.**  When a second run starting at `b` follows the first, the merge
of the two runs plus what follows them has length `l.length + 1`: every element of `a :: l` is
handled once, so the whole sweep is linear. -/
theorem natPass_cons_pair_length (le : α → α → Bool) (a : α) (l : List α) (b : α) (l₂ : List α)
    (h : (splitRun le a l).2 = b :: l₂) :
    (List.merge (a :: (splitRun le a l).1) (b :: (splitRun le b l₂).1) le).length
      + (splitRun le b l₂).2.length = l.length + 1 := by
  have h1 := splitRun_length le a l
  have h2 := splitRun_length le b l₂
  rw [h] at h1
  simp only [List.length_cons] at h1
  rw [length_merge]
  simp only [List.length_cons]
  omega

/-- The single-run case of the accounting: if the run starting at `a` exhausts `l`, it has
length `l.length + 1`. -/
theorem natPass_cons_single_length (le : α → α → Bool) (a : α) (l : List α)
    (h : (splitRun le a l).2 = []) :
    (a :: (splitRun le a l).1).length = l.length + 1 := by
  have h1 := splitRun_length le a l
  rw [h] at h1
  simp only [List.length_nil] at h1
  simp only [List.length_cons]
  omega

end
end PCP.BGHSV05
