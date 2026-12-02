import Mathlib.Topology.MetricSpace.Thickening

/-!
# Disjoint thickenings for finitely many compact sets

Finitely many pairwise-disjoint compact sets, each inside a prescribed open set, admit a common
`δ > 0` whose `δ`-thickenings are pairwise disjoint and still inside the open sets. This is used
to build disjoint-support bump functions.
-/

namespace ForMathlib

open Set _root_.Metric

namespace Metric

variable {ι α : Type*} [PseudoMetricSpace α] [T2Space α]

/-- Finitely many pairwise disjoint compact sets `K i`, with open sets `V i ⊇ K i`, have a common
`δ > 0` such that `thickening δ (K i) ⊆ V i` and the thickenings are pairwise disjoint. The
`δ` is the minimum over `i` of a radius keeping `K i` inside `V i` and one separating `K i` from
the union of the other sets. -/
theorem exists_thickening_pairwiseDisjoint_subset_of_isCompact
    {t : Finset ι} (K V : ι → Set α)
    (hKc : ∀ i ∈ t, IsCompact (K i))
    (hVopen : ∀ i ∈ t, IsOpen (V i))
    (hKV : ∀ i ∈ t, K i ⊆ V i)
    (hdisj : (t : Set ι).Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i ∈ t, Metric.thickening δ (K i) ⊆ V i) ∧
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j))) := by
  classical
  by_cases ht : t = ∅
  · subst ht
    refine ⟨1, by simp, ?_, ?_⟩
    · intro i hi; simp at hi
    · simp only [Finset.coe_empty, pairwise_empty]
  have hKclosed : ∀ i ∈ t, IsClosed (K i) := fun i hi => (hKc i hi).isClosed
  let otherUnion : ι → Set α := fun i => ⋃ j ∈ t.erase i, K j
  have hOtherClosed : ∀ i ∈ t, IsClosed (otherUnion i) := by
    intro i hi
    refine isClosed_biUnion_finset (s := t.erase i) (f := K) ?_
    intro j hj
    have hjt : j ∈ t := (Finset.mem_erase.1 hj).2
    exact hKclosed j hjt
  have hDisjoint_other : ∀ i ∈ t, Disjoint (K i) (otherUnion i) := by
    intro i hi
    refine disjoint_left.2 ?_
    intro x hxKi hxU
    rcases mem_iUnion₂.1 hxU with ⟨j, hj, hxKj⟩
    have hjt : j ∈ t := (Finset.mem_erase.1 hj).2
    have hij : i ≠ j := by
      have : j ≠ i := (Finset.mem_erase.1 hj).1
      exact Ne.symm this
    exact (disjoint_left.1 (hdisj hi hjt hij) hxKi hxKj)
  choose δIn hδIn_pos hδIn_sub using fun i hi =>
    (hKc i hi).exists_thickening_subset_open (t := V i) (hVopen i hi) (hKV i hi)
  choose δSep hδSep_pos hδSep_disj using fun i hi =>
    (hDisjoint_other i hi).exists_thickenings (hs := hKc i hi) (ht := hOtherClosed i hi)
  -- total function to feed `Finset.inf'`
  let δi : ι → ℝ := fun i =>
    if hi : i ∈ t then min (δIn i hi) (δSep i hi) else 1
  have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.2 ht
  let δ0 : ℝ := t.inf' htne δi
  have hδ0_eq (i : ι) (hi : i ∈ t) : δ0 = t.inf' ⟨i, hi⟩ δi := by
    -- `Finset.Nonempty` is a proposition, so the witness is proof-irrelevant.
    classical
    have : (htne : t.Nonempty) = ⟨i, hi⟩ := Subsingleton.elim _ _
    simp only [δ0]
  have hδ0pos : 0 < δ0 := by
    rcases Finset.exists_mem_eq_inf' (s := t) (H := htne) (f := δi) with ⟨i, hi, hEq⟩
    have hpos : 0 < δi i := by
      have : 0 < min (δIn i hi) (δSep i hi) := lt_min (hδIn_pos i hi) (hδSep_pos i hi)
      simpa [δi, hi] using this
    simpa [δ0, hEq] using hpos
  refine ⟨δ0, hδ0pos, ?_, ?_⟩
  · intro i hi
    have hle : δ0 ≤ δIn i hi := by
      have : t.inf' ⟨i, hi⟩ δi ≤ δi i := Finset.inf'_le (s := t) (f := δi) hi
      have h0 : δ0 ≤ δi i := by
        simpa [hδ0_eq i hi] using this
      have hit : i ∈ t := by simpa using hi
      have hδi : δi i = min (δIn i hit) (δSep i hit) := by simp [δi, hit]
      have : δi i ≤ δIn i hi := by
        -- rewrite `δi i` and use `min_le_left`
        simp only [hδi, inf_le_left]
      exact le_trans h0 this
    exact (Metric.thickening_mono hle (K i)).trans (hδIn_sub i hi)
  · intro i hi j hj hij
    have hleSep : δ0 ≤ δSep i hi := by
      have : t.inf' ⟨i, hi⟩ δi ≤ δi i := Finset.inf'_le (s := t) (f := δi) hi
      have h0 : δ0 ≤ δi i := by
        simpa [hδ0_eq i hi] using this
      have : δi i ≤ δSep i hi := by
        have hit : i ∈ t := by simpa using hi
        have hδi : δi i = min (δIn i hit) (δSep i hit) := by simp [δi, hit]
        simp only [hδi, inf_le_right]
      exact le_trans h0 this
    have hKj_sub : K j ⊆ otherUnion i := by
      intro x hx
      refine mem_iUnion₂.2 ⟨j, ?_, hx⟩
      exact Finset.mem_erase.2 ⟨hij.symm, hj⟩
    have hsub :
        Metric.thickening δ0 (K j) ⊆ Metric.thickening (δSep i hi) (otherUnion i) := by
      intro x hx
      have hx' : x ∈ Metric.thickening δ0 (otherUnion i) :=
        (Metric.thickening_subset_of_subset (δ := δ0) hKj_sub) hx
      exact (Metric.thickening_mono hleSep (otherUnion i)) hx'
    -- enlarge the left thickening as well (since `δ0 ≤ δSep i hi`)
    have hleft : Metric.thickening δ0 (K i) ⊆ Metric.thickening (δSep i hi) (K i) :=
      Metric.thickening_mono hleSep (K i)
    exact (hδSep_disj i hi).mono hleft hsub

/-- Finitely many pairwise disjoint compact sets have a common `δ > 0` for which their open
`δ`-thickenings are pairwise disjoint. -/
theorem exists_thickening_pairwiseDisjoint_of_isCompact
    {t : Finset ι} (K : ι → Set α)
    (hKc : ∀ i ∈ t, IsCompact (K i))
    (hdisj : (t : Set ι).Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ δ : ℝ, 0 < δ ∧
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j))) := by
  let V : ι → Set α := fun _ => (Set.univ : Set α)
  have hVopen : ∀ i ∈ t, IsOpen (V i) := by intro i hi; simp [V]
  have hKV : ∀ i ∈ t, K i ⊆ V i := by intro i hi; simp [V]
  rcases exists_thickening_pairwiseDisjoint_subset_of_isCompact (t := t) (K := K) (V := V)
      hKc hVopen hKV hdisj with ⟨δ, hδpos, -, hpair⟩
  exact ⟨δ, hδpos, hpair⟩

end Metric

end ForMathlib
