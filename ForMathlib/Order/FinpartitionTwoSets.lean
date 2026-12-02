import Mathlib.Order.Partition.Finpartition

/-!
# Two-set finpartitions

`Finpartition.twoParts` is the `Finpartition` of `s ∪ t` into two disjoint parts `s` and `t`,
with its parts computed when both are nonempty. It is used with `Finpartition.bind` in
`Gaussian.Perimeter.VectorMeasure.Variation` to refine partitions when computing the variation of
a vector measure.
-/

namespace ForMathlib

open scoped BigOperators

namespace Finpartition

open scoped Classical

variable {α : Type*}
variable {s t : Set α}

/-- The finpartition of `s ∪ t` into the two disjoint parts `s` and `t` (erasing `∅` if needed). -/
def twoParts (s t : Set α) (hst : Disjoint s t) [DecidableEq (Set α)] : Finpartition (s ∪ t) :=
  Finpartition.ofErase (a := s ∪ t) ({s, t} : Finset (Set α))
    (by
      -- In `Set α` (a distributive lattice with bottom), sup-independence is pairwise disjointness.
      -- Pairwise disjointness of `{s,t}` follows from `hst`.
      classical
      have hpair : (({s, t} : Finset (Set α)) : Set (Set α)).PairwiseDisjoint id := by
        intro a ha b hb hab
        have haF : a ∈ ({s, t} : Finset (Set α)) := by simpa using ha
        have hbF : b ∈ ({s, t} : Finset (Set α)) := by simpa using hb
        rcases Finset.mem_insert.1 haF with rfl | ha'
        · rcases Finset.mem_insert.1 hbF with rfl | hb'
          · exact (hab rfl).elim
          · have : b = t := by simpa using (Finset.mem_singleton.1 hb')
            subst this
            simpa [Function.onFun] using hst
        · rcases Finset.mem_insert.1 hbF with rfl | hb'
          · have : a = t := by simpa using (Finset.mem_singleton.1 ha')
            subst this
            simpa [Function.onFun, disjoint_comm] using hst
          · exfalso
            -- `a` and `b` must both be `t`.
            have ha'' : a = t := by simpa using (Finset.mem_singleton.1 ha')
            have hb'' : b = t := by simpa using (Finset.mem_singleton.1 hb')
            exact hab (ha'' ▸ hb'' ▸ rfl)
      exact (hpair.supIndep : ({s, t} : Finset (Set α)).SupIndep id))
    (by
      classical
      -- `sup {s,t} id = s ∪ t`
      simp [Finset.sup_insert, Finset.sup_singleton, Set.sup_eq_union])

@[simp] lemma twoParts_parts_of_ne_empty (hst : Disjoint s t) [DecidableEq (Set α)]
    (hs : s ≠ ∅) (ht : t ≠ ∅) :
    (twoParts (s := s) (t := t) hst).parts = ({s, t} : Finset (Set α)) := by
  classical
  -- `ofErase` erases `⊥ = ∅`, but neither `s` nor `t` is `∅`, so nothing changes.
  have hbot : (⊥ : Set α) ∉ ({s, t} : Finset (Set α)) := by
    intro hmem
    rcases Finset.mem_insert.1 hmem with h | h
    · exact hs (by simpa [Set.bot_eq_empty] using h.symm)
    · have : (⊥ : Set α) = t := by simpa using (Finset.mem_singleton.1 h)
      exact ht (by simpa [Set.bot_eq_empty] using this.symm)
  unfold twoParts
  -- `Finpartition.ofErase` sets `parts := parts.erase ⊥`.
  change ({s, t} : Finset (Set α)).erase (⊥ : Set α) = ({s, t} : Finset (Set α))
  exact Finset.erase_eq_self.2 hbot

lemma mem_twoParts_parts_iff (hst : Disjoint s t) [DecidableEq (Set α)]
    (hs : s ≠ ∅) (ht : t ≠ ∅) {u : Set α} :
    u ∈ (twoParts (s := s) (t := t) hst).parts ↔ u = s ∨ u = t := by
  classical
  simp [twoParts_parts_of_ne_empty (s := s) (t := t) (hst := hst) hs ht, Finset.mem_insert,
    Finset.mem_singleton]

end Finpartition

end ForMathlib
