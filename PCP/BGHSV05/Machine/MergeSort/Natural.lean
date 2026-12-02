import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log

/-!
# Natural (bottom-up) merge sort as an iterated self-map

This file develops the list-level combinatorics behind the tape merge sort of
`PCP.BGHSV05.Machine.MergeSort.Spec`.  One *natural merge pass*

* splits a list into its maximal non-decreasing runs (`sortedRuns`),
* merges adjacent runs pairwise (`mergeRunsPass`),
* and concatenates the result (`natPass`).

`natPass` is a **self-map** `List α → List α`: unlike a fixed-run-length
bottom-up merge sort it needs no auxiliary state such as a current run length.
Sorted lists are fixed points of it, and for a transitive total order the number of runs at
least halves at every pass.  Consequently `Nat.log 2 m + 1` passes suffice on a list
of `m` elements, which is the `O(log m)` pass count a tape merge sort needs.

This shape suits the machine construction: a machine can loop "apply one pass until nothing
changes" without maintaining a counter, and its running time is (number of passes) × (cost of
one linear pass).

## Main definitions

* `mergeRunsPass` — merge adjacent runs pairwise
* `sortedRuns` — greedy decomposition into maximal non-decreasing runs
* `descents` — number of positions where the list fails to be non-decreasing
* `runCount` — number of maximal runs
* `natPass` — one natural merge pass
* `natSort` — iterate `natPass` as many times as the list has elements

## Main results

* `natPass_perm` — one pass permutes the list
* `runCount_natPass_le` — the run count at least halves at each pass
* `pairwise_natPass_iterate` — `runCount l ≤ 2 ^ k` implies `natPass^[k] l` is sorted
* `pairwise_natSort`, `natSort_perm` — `natSort` is a correct sort
* `natPass_natSort` — `natSort le l` is a fixed point of `natPass le`
* `natPass_iterate_eq_natSort` — `Nat.log 2 l.length + 1` passes already suffice
-/

namespace PCP.BGHSV05
section

variable {α : Type*}

/-! ### Merging adjacent runs -/

/-- `mergeRunsPass le rs` merges the runs of `rs` in adjacent pairs, leaving a
final unpaired run untouched.  This is one level of a bottom-up merge sort. -/
def mergeRunsPass (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [r] => [r]
  | r₁ :: r₂ :: rs => List.merge r₁ r₂ le :: mergeRunsPass le rs

@[simp] theorem mergeRunsPass_nil (le : α → α → Bool) :
    mergeRunsPass le ([] : List (List α)) = [] := rfl

@[simp] theorem mergeRunsPass_singleton (le : α → α → Bool) (r : List α) :
    mergeRunsPass le [r] = [r] := rfl

@[simp] theorem mergeRunsPass_cons_cons (le : α → α → Bool) (r₁ r₂ : List α)
    (rs : List (List α)) :
    mergeRunsPass le (r₁ :: r₂ :: rs) =
      List.merge r₁ r₂ le :: mergeRunsPass le rs := rfl

/-- A merge pass halves the number of runs (rounding up). -/
theorem length_mergeRunsPass (le : α → α → Bool) (rs : List (List α)) :
    (mergeRunsPass le rs).length = (rs.length + 1) / 2 := by
  induction rs using mergeRunsPass.induct with
  | case1 => simp
  | case2 r => simp
  | case3 r₁ r₂ rs ih => simp only [mergeRunsPass_cons_cons, List.length_cons, ih]; omega

/-- A merge pass permutes the concatenation of the runs. -/
theorem mergeRunsPass_flatten_perm (le : α → α → Bool) (rs : List (List α)) :
    (mergeRunsPass le rs).flatten.Perm rs.flatten := by
  induction rs using mergeRunsPass.induct with
  | case1 => simp
  | case2 r => simp
  | case3 r₁ r₂ rs ih =>
    simp only [mergeRunsPass_cons_cons, List.flatten_cons]
    refine ((List.merge_perm_append le).append_right _).trans ?_
    rw [List.append_assoc]
    exact (ih.append_left r₂).append_left r₁

/-- Every run produced by a merge pass is sorted, provided the input runs were. -/
theorem pairwise_of_mem_mergeRunsPass {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (rs : List (List α)) :
    (∀ r ∈ rs, r.Pairwise (fun a b => le a b = true)) →
      ∀ r ∈ mergeRunsPass le rs, r.Pairwise (fun a b => le a b = true) := by
  induction rs using mergeRunsPass.induct with
  | case1 => simp
  | case2 r => intro h; simpa using h r (by simp)
  | case3 r₁ r₂ rs ih =>
    intro h r hr
    simp only [mergeRunsPass_cons_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact List.pairwise_merge htrans htotal _ _
        (h r₁ (by simp)) (h r₂ (by simp))
    · exact ih (fun s hs => h s (by simp [hs])) r hr

/-! ### Maximal non-decreasing runs -/

/-- `consRun le a rs` prepends `a` to a run decomposition: it extends the first
run when `a` does not start a descent, and otherwise opens a new run. -/
def consRun (le : α → α → Bool) (a : α) : List (List α) → List (List α)
  | [] => [[a]]
  | (b :: r) :: rs => if le a b then (a :: b :: r) :: rs else [a] :: (b :: r) :: rs
  | [] :: rs => [a] :: rs

@[simp] theorem consRun_nil (le : α → α → Bool) (a : α) :
    consRun le a ([] : List (List α)) = [[a]] := rfl

@[simp] theorem consRun_cons_cons (le : α → α → Bool) (a b : α) (r : List α)
    (rs : List (List α)) :
    consRun le a ((b :: r) :: rs) =
      if le a b then (a :: b :: r) :: rs else [a] :: (b :: r) :: rs := rfl

/-- `sortedRuns le l` splits `l` greedily into maximal non-decreasing runs. -/
def sortedRuns (le : α → α → Bool) : List α → List (List α)
  | [] => []
  | a :: l => consRun le a (sortedRuns le l)

@[simp] theorem sortedRuns_nil (le : α → α → Bool) :
    sortedRuns le ([] : List α) = [] := rfl

@[simp] theorem sortedRuns_cons (le : α → α → Bool) (a : α) (l : List α) :
    sortedRuns le (a :: l) = consRun le a (sortedRuns le l) := rfl

/-- Prepending an element prepends it to the concatenation of the runs. -/
theorem flatten_consRun (le : α → α → Bool) (a : α) (rs : List (List α)) :
    (consRun le a rs).flatten = a :: rs.flatten := by
  match rs with
  | [] => simp
  | (b :: r) :: rs => by_cases h : le a b <;> simp [h]
  | [] :: rs => simp [consRun]

/-- The runs of `l` concatenate back to `l`. -/
@[simp] theorem sortedRuns_flatten (le : α → α → Bool) (l : List α) :
    (sortedRuns le l).flatten = l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [sortedRuns_cons, flatten_consRun, ih]

/-- The first run of a non-empty list starts with the head of the list.  This is
the shape lemma that drives the inductions on `sortedRuns`. -/
theorem sortedRuns_cons_shape (le : α → α → Bool) (a : α) (l : List α) :
    ∃ r rs, sortedRuns le (a :: l) = (a :: r) :: rs := by
  match l with
  | [] => exact ⟨[], [], rfl⟩
  | b :: l =>
    obtain ⟨r, rs, hr⟩ := sortedRuns_cons_shape le b l
    by_cases hab : le a b
    · exact ⟨b :: r, rs, by rw [sortedRuns_cons, hr, consRun_cons_cons, ite_eq_left hab]⟩
    · exact ⟨[], (b :: r) :: rs, by
        rw [sortedRuns_cons, hr, consRun_cons_cons, ite_eq_right (by simpa using hab)]⟩

/-- Every maximal run is sorted. -/
theorem pairwise_of_mem_sortedRuns {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (l : List α) :
    ∀ r ∈ sortedRuns le l, r.Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [sortedRuns_cons]
    match hrs : sortedRuns le l with
    | [] => simp
    | [] :: rs =>
      intro r hr
      simp only [consRun, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact ih r (by rw [hrs]; simp [hr])
    | (b :: r₀) :: rs =>
      have hb : (b :: r₀).Pairwise (fun a b => le a b = true) :=
        ih _ (by rw [hrs]; simp)
      intro r hr
      by_cases hab : le a b
      · rw [consRun_cons_cons, ite_eq_left hab] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · refine List.pairwise_cons.mpr ⟨?_, hb⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hab
          · exact htrans a b x hab ((List.pairwise_cons.mp hb).1 x hx)
        · exact ih r (by rw [hrs]; simp [hr])
      · rw [consRun_cons_cons, ite_eq_right (by simpa using hab)] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simp
        · exact ih r (by rw [hrs]; exact hr)

/-! ### Descents -/

/-- `descents le l` counts the positions where `l` fails to be non-decreasing.
For a non-empty list it is exactly one less than the number of maximal runs. -/
def descents (le : α → α → Bool) : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if le a b then 0 else 1) + descents le (b :: l)

@[simp] theorem descents_nil (le : α → α → Bool) :
    descents le ([] : List α) = 0 := rfl

@[simp] theorem descents_singleton (le : α → α → Bool) (a : α) :
    descents le [a] = 0 := rfl

@[simp] theorem descents_cons_cons (le : α → α → Bool) (a b : α) (l : List α) :
    descents le (a :: b :: l) = (if le a b then 0 else 1) + descents le (b :: l) := rfl

/-- The number of runs of a non-empty list is one more than its descent count. -/
theorem length_sortedRuns_cons (le : α → α → Bool) (a : α) (l : List α) :
    (sortedRuns le (a :: l)).length = descents le (a :: l) + 1 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨r, rs, hr⟩ := sortedRuns_cons_shape le b l
    have hlen : rs.length + 1 = descents le (b :: l) + 1 := by
      have h := ih b
      rw [hr] at h
      simpa using h
    by_cases hab : le a b
    · rw [sortedRuns_cons, hr, consRun_cons_cons, ite_eq_left hab, descents_cons_cons,
        ite_eq_left hab]
      simpa using hlen
    · rw [sortedRuns_cons, hr, consRun_cons_cons, ite_eq_right (by simpa using hab),
        descents_cons_cons, ite_eq_right (by simpa using hab)]
      simp only [List.length_cons]
      omega

/-- Descents are subadditive up to one extra descent at the splice point. -/
theorem descents_append_le (le : α → α → Bool) (l₁ l₂ : List α) :
    descents le (l₁ ++ l₂) ≤ descents le l₁ + descents le l₂ + 1 := by
  induction l₁ using descents.induct with
  | case1 => simp
  | case2 a =>
    match l₂ with
    | [] => simp
    | c :: l₂ => simp only [List.singleton_append, descents_cons_cons,
        descents_singleton]; split <;> omega
  | case3 a b l ih =>
    have h1 : (a :: b :: l) ++ l₂ = a :: ((b :: l) ++ l₂) := rfl
    have h2 : (b :: l) ++ l₂ = b :: (l ++ l₂) := rfl
    rw [h1, h2, descents_cons_cons, descents_cons_cons]
    rw [h2] at ih
    omega

/-- A sorted list has no descents. -/
theorem descents_eq_zero_of_pairwise {le : α → α → Bool} (l : List α) :
    l.Pairwise (fun a b => le a b = true) → descents le l = 0 := by
  induction l using descents.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b l ih =>
    intro h
    have hab : le a b = true := (List.pairwise_cons.mp h).1 b (by simp)
    have hrest := ih (List.pairwise_cons.mp h).2
    simp [hab, hrest]

/-- A concatenation of `k` sorted blocks has at most `k - 1` descents. -/
theorem descents_flatten_le {le : α → α → Bool} (rs : List (List α)) :
    (∀ r ∈ rs, r.Pairwise (fun a b => le a b = true)) →
      descents le rs.flatten ≤ rs.length - 1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro h
    match hrs : rs with
    | [] => simpa using descents_eq_zero_of_pairwise r (h r (by simp))
    | s :: rs' =>
      subst hrs
      have hr : descents le r = 0 := descents_eq_zero_of_pairwise r (h r (by simp))
      have hrest : descents le (s :: rs').flatten ≤ (s :: rs').length - 1 :=
        ih (fun t ht => h t (by simp [ht]))
      have hsplit := descents_append_le le r (s :: rs').flatten
      simp only [List.flatten_cons, List.length_cons] at hsplit hrest ⊢
      omega

/-- A non-empty list has strictly fewer descents than elements. -/
theorem descents_lt_length {le : α → α → Bool} (l : List α) (h : l ≠ []) :
    descents le l < l.length := by
  induction l using descents.induct with
  | case1 => simp at h
  | case2 a => simp
  | case3 a b l ih =>
    have := ih (by simp)
    simp only [descents_cons_cons, List.length_cons] at *
    split <;> omega

/-! ### Run counts -/

/-- The number of maximal non-decreasing runs of `l`. -/
def runCount (le : α → α → Bool) (l : List α) : ℕ := (sortedRuns le l).length

@[simp] theorem runCount_nil (le : α → α → Bool) :
    runCount le ([] : List α) = 0 := rfl

/-- For a non-empty list, the run count is one more than the descent count. -/
theorem runCount_cons (le : α → α → Bool) (a : α) (l : List α) :
    runCount le (a :: l) = descents le (a :: l) + 1 :=
  length_sortedRuns_cons le a l

/-- The run count never exceeds the length. -/
theorem runCount_le_length (le : α → α → Bool) (l : List α) :
    runCount le l ≤ l.length := by
  match l with
  | [] => simp
  | a :: l =>
    rw [runCount_cons]
    have := descents_lt_length (le := le) (a :: l) (by simp)
    omega

/-- A list with at most one run is sorted. -/
theorem pairwise_of_runCount_le_one {le : α → α → Bool} {l : List α}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (h : runCount le l ≤ 1) :
    l.Pairwise (fun a b => le a b = true) := by
  match hrs : sortedRuns le l with
  | [] =>
    have hl : l = [] := by have := sortedRuns_flatten le l; rw [hrs] at this; simpa using this
    subst hl; simp
  | r :: rs =>
    have hrs0 : rs = [] := by
      have hlen : (sortedRuns le l).length ≤ 1 := h
      rw [hrs] at hlen
      simpa using hlen
    subst hrs0
    have hl : r = l := by
      have := sortedRuns_flatten le l; rw [hrs] at this; simpa using this
    exact hl ▸ pairwise_of_mem_sortedRuns htrans l r (by rw [hrs]; simp)

/-- A concatenation of `k` sorted blocks has at most `k` runs. -/
theorem runCount_flatten_le {le : α → α → Bool} (rs : List (List α))
    (h : ∀ r ∈ rs, r.Pairwise (fun a b => le a b = true)) :
    runCount le rs.flatten ≤ rs.length := by
  match hf : rs.flatten with
  | [] => simp
  | a :: t =>
    have hne : rs ≠ [] := by rintro rfl; simp at hf
    have hlen : 1 ≤ rs.length := by
      cases rs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hd : descents le rs.flatten ≤ rs.length - 1 := descents_flatten_le rs h
    rw [hf] at hd
    rw [runCount_cons]
    omega

/-! ### One natural merge pass -/

/-- One natural merge pass: split into maximal runs, merge adjacent pairs of
runs, and concatenate.  This is a self-map of `List α`; sorted lists are fixed points of it
(`natPass_eq_self_of_pairwise`). -/
def natPass (le : α → α → Bool) (l : List α) : List α :=
  (mergeRunsPass le (sortedRuns le l)).flatten

/-- One pass permutes the list. -/
theorem natPass_perm (le : α → α → Bool) (l : List α) : (natPass le l).Perm l := by
  have := mergeRunsPass_flatten_perm le (sortedRuns le l)
  rw [sortedRuns_flatten] at this
  exact this

/-- One pass preserves the length. -/
theorem natPass_length (le : α → α → Bool) (l : List α) :
    (natPass le l).length = l.length := (natPass_perm le l).length_eq

/-- Every block produced by one pass is sorted. -/
theorem pairwise_of_mem_mergeRunsPass_sortedRuns {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (l : List α) :
    ∀ r ∈ mergeRunsPass le (sortedRuns le l), r.Pairwise (fun a b => le a b = true) :=
  pairwise_of_mem_mergeRunsPass htrans htotal _ (pairwise_of_mem_sortedRuns htrans l)

/-- **The run count at least halves at every pass.**  For a transitive total `le`,
`runCount le (natPass le l) ≤ (runCount le l + 1) / 2`. -/
theorem runCount_natPass_le {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (l : List α) :
    runCount le (natPass le l) ≤ (runCount le l + 1) / 2 := by
  have hsorted := pairwise_of_mem_mergeRunsPass_sortedRuns htrans htotal l
  have h1 : runCount le (natPass le l) ≤ (mergeRunsPass le (sortedRuns le l)).length :=
    runCount_flatten_le _ hsorted
  rw [length_mergeRunsPass] at h1
  exact h1

/-- A sorted list is a fixed point of one pass. -/
theorem natPass_eq_self_of_pairwise {le : α → α → Bool} {l : List α}
    (h : l.Pairwise (fun a b => le a b = true)) : natPass le l = l := by
  match hrs : sortedRuns le l with
  | [] =>
    have hl : l = [] := by have := sortedRuns_flatten le l; rw [hrs] at this; simpa using this
    subst hl; simp [natPass]
  | r :: rs =>
    have hd : descents le l = 0 := descents_eq_zero_of_pairwise l h
    have hrc : runCount le l ≤ 1 := by
      match hl : l with
      | [] => simp
      | a :: t => rw [runCount_cons]; omega
    have hrs0 : rs = [] := by
      have hlen : (sortedRuns le l).length ≤ 1 := hrc
      rw [hrs] at hlen
      simpa using hlen
    subst hrs0
    have hl : r = l := by
      have := sortedRuns_flatten le l; rw [hrs] at this; simpa using this
    simp [natPass, hrs, hl]

/-- After `k` passes the run count has dropped to at most one, provided it
started at most `2 ^ k`; equivalently, `natPass^[k] l` is sorted. -/
theorem pairwise_natPass_iterate {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (k : ℕ) (l : List α)
    (h : runCount le l ≤ 2 ^ k) :
    ((natPass le)^[k] l).Pairwise (fun a b => le a b = true) := by
  induction k generalizing l with
  | zero => exact pairwise_of_runCount_le_one htrans (by simpa using h)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih (natPass le l) ?_
    have hhalf := runCount_natPass_le htrans htotal l
    have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-! ### The sorted result -/

/-- `natSort le l` iterates `natPass le` `l.length` times on `l`; for a transitive total `le`
this reaches the sorted fixed point (`pairwise_natSort`). -/
def natSort (le : α → α → Bool) (l : List α) : List α := (natPass le)^[l.length] l

/-- `natSort` produces a sorted list. -/
theorem pairwise_natSort {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (l : List α) :
    (natSort le l).Pairwise (fun a b => le a b = true) :=
  pairwise_natPass_iterate htrans htotal _ l
    (le_trans (runCount_le_length le l) (Nat.le_of_lt Nat.lt_two_pow_self))

/-- Iterating `natPass` permutes the list. -/
theorem natPass_iterate_perm (le : α → α → Bool) (k : ℕ) (l : List α) :
    ((natPass le)^[k] l).Perm l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih (natPass le l)).trans (natPass_perm le l)

/-- `natSort` permutes the list. -/
theorem natSort_perm (le : α → α → Bool) (l : List α) : (natSort le l).Perm l :=
  natPass_iterate_perm le _ l

/-- `natSort` preserves the length. -/
theorem natSort_length (le : α → α → Bool) (l : List α) :
    (natSort le l).length = l.length := (natSort_perm le l).length_eq

/-- Once the iteration is sorted it no longer changes. -/
theorem natPass_iterate_stable {le : α → α → Bool} {k : ℕ} {l : List α}
    (h : ((natPass le)^[k] l).Pairwise (fun a b => le a b = true)) (j : ℕ) :
    (natPass le)^[k + j] l = (natPass le)^[k] l := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : k + (j + 1) = (k + j) + 1 := by omega
    rw [this, Function.iterate_succ_apply', ih]
    exact natPass_eq_self_of_pairwise h

/-- Any two sorted iterates agree. -/
theorem natPass_iterate_eq_of_pairwise {le : α → α → Bool} {j k : ℕ} {l : List α}
    (hj : ((natPass le)^[j] l).Pairwise (fun a b => le a b = true))
    (hk : ((natPass le)^[k] l).Pairwise (fun a b => le a b = true)) :
    (natPass le)^[j] l = (natPass le)^[k] l := by
  rcases Nat.le_total j k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (natPass_iterate_stable hj d).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact natPass_iterate_stable hk d

/-- `natSort le l` is a fixed point of `natPass le`.  This is what lets a machine
terminate the loop by testing "the pass changed nothing". -/
theorem natPass_natSort {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) (l : List α) :
    natPass le (natSort le l) = natSort le l :=
  natPass_eq_self_of_pairwise (pairwise_natSort htrans htotal l)

/-- **`Nat.log 2 l.length + 1` passes already suffice.**  For a transitive total `le` and
`k ≥ Nat.log 2 l.length + 1`, `natPass^[k] l = natSort le l`.  This is the `O(log l)` pass
count behind the `O(l log² l)` time bound of the tape merge sort. -/
theorem natPass_iterate_eq_natSort {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true) {k : ℕ} (l : List α)
    (hk : Nat.log 2 l.length + 1 ≤ k) :
    (natPass le)^[k] l = natSort le l := by
  refine natPass_iterate_eq_of_pairwise ?_ (pairwise_natSort htrans htotal l)
  refine pairwise_natPass_iterate htrans htotal k l ?_
  have h1 : runCount le l ≤ l.length := runCount_le_length le l
  have h2 : l.length < 2 ^ (Nat.log 2 l.length + 1) :=
    Nat.lt_pow_succ_log_self (by omega) l.length
  have h3 : (2 : ℕ) ^ (Nat.log 2 l.length + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by omega) hk
  omega

end
end PCP.BGHSV05
