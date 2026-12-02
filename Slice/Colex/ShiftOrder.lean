import Slice.Colex.Basic

/-!
# Prefix counts and left shifts

The reachability order of left shifts is determined by all initial-segment
counts. This gives a membership criterion for left-compressed families. The
binary rank also gives an exact test for when a single shift crosses a colex
threshold.
-/

namespace Slice.Colex

open Finset
open scoped BigOperators

/-- If the target's prefix counts dominate the source's, the least source
element missing from the target can be shifted to a missing target element
while preserving all the prefix inequalities. -/
theorem exists_shift_toward_of_lowerCount_le {n r : ℕ} {S T : Slice n r}
    (h : ∀ t, lowerCount S t ≤ lowerCount T t) (hne : S ≠ T) :
    ∃ (i j : Fin n) (hij : i < j), j ∈ S.val ∧ j ∉ T.val ∧ i ∉ S.val ∧ i ∈ T.val ∧
      ∀ t, lowerCount (Slice.shift i j hij S) t ≤ lowerCount T t := by
  classical
  have hdiff : (S.val \ T.val).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (by rw [S.property, T.property])))
  let j := (S.val \ T.val).min' hdiff
  have hj : j ∈ S.val \ T.val := Finset.min'_mem _ _
  have hjS := (Finset.mem_sdiff.mp hj).1
  have hjT := (Finset.mem_sdiff.mp hj).2
  have hprefix : ∀ x ∈ S.val, x < j → x ∈ T.val := by
    intro x hx hxj
    by_contra hxT
    exact not_le_of_gt hxj (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩))
  have hnot : ¬ T.val.filter (· ≤ j) ⊆ S.val.filter (· ≤ j) := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (h j)
    have hmem : j ∈ S.val.filter (· ≤ j) := Finset.mem_filter.mpr ⟨hjS, le_rfl⟩
    rw [← heq] at hmem
    exact hjT (Finset.mem_filter.mp hmem).1
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hnot
  obtain ⟨hiT, hij⟩ := Finset.mem_filter.mp hi
  have hiS : i ∉ S.val := fun himem => hi' (Finset.mem_filter.mpr ⟨himem, hij⟩)
  have hij' : i < j := lt_of_le_of_ne hij (fun heq => hjT (heq ▸ hiT))
  refine ⟨i, j, hij', hjS, hjT, hiS, hiT, fun t => ?_⟩
  rw [lowerCount_shift_window hij' hjS hiS]
  by_cases hwindow : i ≤ t ∧ t < j
  · rw [ite_eq_left hwindow]
    have hsub : S.val.filter (· ≤ t) ⊆ T.val.filter (· ≤ t) := by
      intro x hx
      obtain ⟨hxS, hxt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hprefix x hxS (hxt.trans_lt hwindow.2), hxt⟩
    have hstrict : S.val.filter (· ≤ t) ⊂ T.val.filter (· ≤ t) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
      have hi_mem : i ∈ T.val.filter (· ≤ t) := Finset.mem_filter.mpr ⟨hiT, hwindow.1⟩
      rw [← heq] at hi_mem
      exact hiS (Finset.mem_filter.mp hi_mem).1
    exact Finset.card_lt_card hstrict
  · simpa only [ite_eq_right hwindow, Nat.add_zero] using h t

/-- A target can be reached by left shifts exactly when it has at least as
many elements in every initial segment as the source. -/
theorem reachableByShifts_iff_lowerCount_le {n r : ℕ} {S T : Slice n r} :
    ReachableByShifts S T ↔ ∀ t, lowerCount S t ≤ lowerCount T t := by
  refine ⟨fun h t => lowerCount_mono_of_reachable t h, ?_⟩
  induction S using (measure colexRank).wf.induction with
  | h S ih =>
    intro hprefix
    by_cases hST : S = T
    · subst T
      exact ReachableByShifts.refl S
    · obtain ⟨i, j, hij, hjS, _, hiS, _, hshift⟩ :=
        exists_shift_toward_of_lowerCount_le hprefix hST
      have hstep : ReachableByShifts S (Slice.shift i j hij S) :=
        ReachableByShifts.step hij hjS hiS (ReachableByShifts.refl S) rfl
      exact hstep.trans (ih _ (colexRank_lt_of_colexLT (shift_decreases_colex hij S hjS hiS))
        hshift)

/-- Left-compression is precisely closure under increasing every prefix count. -/
theorem leftCompressed_iff_lowerCount_closed {n r : ℕ} (U : Finset (Slice n r)) :
    LeftCompressed U ↔ ∀ ⦃S T⦄, S ∈ U → (∀ t, lowerCount S t ≤ lowerCount T t) → T ∈ U := by
  constructor
  · intro h S T hS hprefix
    exact leftCompressed_reachable_mem U (fun hij _ _ _ => h hij) hS
      (reachableByShifts_iff_lowerCount_le.mpr hprefix)
  · intro h i j hij S hS
    by_cases happ : j ∈ S.val ∧ i ∉ S.val
    · exact h hS (reachableByShifts_iff_lowerCount_le.mp
        (ReachableByShifts.step hij happ.1 happ.2 (ReachableByShifts.refl S) rfl))
    · simpa only [Slice.shift_of_not_applicable happ] using hS

/-- The change in binary colex rank under a single applicable shift. -/
theorem colexRank_shift_add_removed {n r : ℕ} {S : Slice n r} {i j : Fin n}
    (hij : i < j) (hj : j ∈ S.val) (hi : i ∉ S.val) :
    colexRank (Slice.shift i j hij S) + 2 ^ (j : ℕ) = colexRank S + 2 ^ (i : ℕ) := by
  have hi' : i ∉ S.val.erase j := fun hm => hi (Finset.mem_of_mem_erase hm)
  have he := (S.val).sum_erase_add (fun x => (2 : ℕ) ^ (x : ℕ)) hj
  unfold colexRank
  rw [Slice.shift_val_eq i j hij S ⟨hj, hi⟩, Finset.sum_insert hi']
  omega

/-- A shift crosses strictly below a colex threshold exactly when its rank
decrement exceeds the distance to the threshold. -/
theorem colexLT_shift_iff_rank {n r : ℕ} {S T : Slice n r} {i j : Fin n}
    (hij : i < j) (hj : j ∈ S.val) (hi : i ∉ S.val) :
    colexLT (Slice.shift i j hij S) T ↔
      colexRank S + 2 ^ (i : ℕ) < colexRank T + 2 ^ (j : ℕ) := by
  have hrank := colexRank_shift_add_removed hij hj hi
  constructor
  · intro h
    have hlt := colexRank_lt_of_colexLT h
    omega
  · intro h
    apply rank_lt_implies_colexLT
    omega

end Slice.Colex
