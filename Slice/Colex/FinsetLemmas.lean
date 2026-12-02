import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sups
import Mathlib.Tactic
import Slice.Basic
import Slice.Colex.Basic

/-!
# Finset identities for the colex order

Auxiliary lemmas about `Finset` operations used by the colex and compression arguments on
the Johnson slice, including:
- set difference characterizations (`sdiff_eq_empty_iff_subset`, `erase_sdiff`);
- cardinality partition identities;
- partitions of the colex rank `colexRank S = ∑ x ∈ S, 2^x` of a slice;
- the bound `2^m ≤ ∑ x ∈ S, 2^x` for `m ∈ S`.
-/

open scoped BigOperators
open Finset

namespace Slice
open scoped BigOperators

/-- **Subset characterization via empty set difference.**

`S \ T = ∅` iff `S ⊆ T`. -/
@[simp] lemma sdiff_eq_empty_iff_subset {α} [DecidableEq α]
  (S T : Finset α) : S \ T = ∅ ↔ S ⊆ T := by
  classical
  constructor
  · intro h x hx
    have : x ∉ S \ T := by simp [h]
    by_contra hxT
    exact this (mem_sdiff.mpr ⟨hx, hxT⟩)
  · intro h
    ext x; constructor
    · intro hx
      have hx1 := (mem_sdiff.mp hx).1
      have hx2 := (mem_sdiff.mp hx).2
      exact absurd (h hx1) hx2
    · intro hx
      exact absurd hx (notMem_empty x)

/-- **Erase-sdiff commutativity.** Erasing and set-differencing commute. -/
lemma erase_sdiff {α} [DecidableEq α] (A B : Finset α) (x : α) :
  erase (A \ B) x = (A.erase x) \ B := by
  classical
  ext y; by_cases hy : y = x <;> by_cases hyB : y ∈ B <;>
    simp [Finset.mem_sdiff, Finset.mem_erase, hy, hyB]

/-- **Insert-sdiff absorption.** If `i ∈ T`, then inserting `i` doesn't change `X \ T`. -/
lemma sdiff_insert_of_mem {α} [DecidableEq α] {T X : Finset α} {i : α}
  (hi : i ∈ T) : (insert i X) \ T = X \ T := by
  classical
  ext x
  by_cases hx : x = i
  · subst hx; simp [Finset.mem_sdiff, hi]
  · simp [Finset.mem_sdiff, Finset.mem_insert, hx]

/-- **Maximum element characterization.**

If `m ∈ s` and every element of `s` is at most `m`, then `max' s = m`. -/
lemma max'_eq_of_maximum {α} [DecidableEq α] [LinearOrder α]
  {s : Finset α} (hne : s.Nonempty) {m : α}
  (hm : m ∈ s) (hmax : ∀ x ∈ s, x ≤ m) :
  s.max' hne = m := by
  apply le_antisymm
  · exact hmax _ (s.max'_mem hne)
  · exact s.le_max' m hm

/-- **Cardinality partition by intersection and difference.**

`|A| = |A ∩ B| + |A \ B|` (partition A by membership in B). -/
lemma card_eq_card_inter_add_card_sdiff_left {α} [DecidableEq α]
  (A B : Finset α) :
  A.card = (A ∩ B).card + (A \ B).card := by
  classical
  have hdisj : Disjoint (A ∩ B) (A \ B) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x; constructor
    · intro hx; rcases mem_union.mp hx with h | h
      · exact (mem_inter.mp h).1
      · exact (mem_sdiff.mp h).1
    · intro hx; by_cases hxB : x ∈ B
      · exact mem_union.mpr <| Or.inl (mem_inter.mpr ⟨hx, hxB⟩)
      · exact mem_union.mpr <| Or.inr (mem_sdiff.mpr ⟨hx, hxB⟩)
  simp

/-- **Symmetric cardinality partition.** `|B| = |A ∩ B| + |B \ A|`. -/
lemma card_eq_card_inter_add_card_sdiff_right {α} [DecidableEq α]
  (A B : Finset α) :
  B.card = (A ∩ B).card + (B \ A).card := by
  simpa [inter_comm, sdiff_eq_right] using
    card_eq_card_inter_add_card_sdiff_left B A

/-- **Colex rank partition.**

The colex rank of `S` decomposes into contributions from `S \ T` and `S ∩ T`. -/
lemma colexRank_partition_left {n r : ℕ} (S T : Slice n r) :
  colexRank S =
    ∑ x ∈ (S.val \ T.val), (2 : ℕ) ^ (x : ℕ) +
    ∑ x ∈ (S.val ∩ T.val), (2 : ℕ) ^ (x : ℕ) := by
  classical
  unfold colexRank
  have hdisj : Disjoint (S.val \ T.val) (S.val ∩ T.val) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').2
  have hunion : (S.val \ T.val) ∪ (S.val ∩ T.val) = S.val := by
    ext x; constructor
    · intro hx; rcases mem_union.mp hx with h | h
      · exact (mem_sdiff.mp h).1
      · exact (mem_inter.mp h).1
    · intro hx; by_cases hxT : x ∈ T.val
      · exact mem_union.mpr <| Or.inr (mem_inter.mpr ⟨hx, hxT⟩)
      · exact mem_union.mpr <| Or.inl (mem_sdiff.mpr ⟨hx, hxT⟩)
  rw [← sum_union hdisj, hunion]

/-- **Symmetric colex rank partition.** Decomposes rank of `B` via intersection with `A`. -/
lemma colexRank_partition_right {n r : ℕ} (A B : Slice n r) :
  colexRank B =
    ∑ x ∈ (B.val \ A.val), (2 : ℕ) ^ (x : ℕ) +
    ∑ x ∈ (A.val ∩ B.val), (2 : ℕ) ^ (x : ℕ) := by
  classical
  simpa [inter_comm] using colexRank_partition_left (S := B) (T := A)

/-- **Singleton power bound.** If `m ∈ S`, then `2^m ≤ ∑ x ∈ S, 2^x`. -/
lemma pow_two_singleton_le_sum {n : ℕ} {S : Finset (Fin n)} {m : Fin n} :
  m ∈ S → (2 : ℕ) ^ (m : ℕ) ≤ ∑ x ∈ S, (2 : ℕ) ^ (x : ℕ) := by
  classical
  intro hm
  have : ({m} : Finset (Fin n)) ⊆ S := singleton_subset_iff.mpr hm
  have : ∑ x ∈ {m}, (2 : ℕ) ^ (x : ℕ) ≤ ∑ x ∈ S, (2 : ℕ) ^ (x : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg this
    intro _ _ _
    exact Nat.zero_le _
  simpa using this

end Slice
