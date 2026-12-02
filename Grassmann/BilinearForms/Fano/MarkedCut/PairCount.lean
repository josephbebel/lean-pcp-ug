import Grassmann.BilinearForms.Fano.MarkedCut.RowMarkNeighbors

/-!
# Counting row-marked pairs of Fano planes

For a finite family of plane normals, directed row-marked pairs are counted fiberwise.  Each first
endpoint has at most two marked neighbors.  If every ordered distinct pair is covered in one
direction, comparison with the off-diagonal cardinality shows that the family has at most five
elements.  Applied to column-side planes (outside `fanoOffsetTypePlanes`), a family of six
pairwise non-`FanoColumnConnected` planes is therefore impossible.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- Directed pairs in `s` whose second endpoint is blocked by the row mark of
the first endpoint. -/
def fanoDirectedRowMarkedPairs {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3)) :
    Finset (NonzeroVector 3 × NonzeroVector 3) :=
  s.biUnion (fun n ↦
    (s ∩ fanoRowMarkedNeighbors localCross n).image (fun m ↦ (n, m)))

/-- Membership in the directed-pair set has the expected two endpoint and
row-mark conditions. -/
theorem mem_fanoDirectedRowMarkedPairs_iff
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3)) (n m : NonzeroVector 3) :
    (n, m) ∈ fanoDirectedRowMarkedPairs localCross s ↔
      n ∈ s ∧ m ∈ s ∧ m ∈ fanoRowMarkedNeighbors localCross n := by
  constructor
  · intro hnm
    rcases Finset.mem_biUnion.mp hnm with ⟨n', hn', hpair⟩
    rcases Finset.mem_image.mp hpair with ⟨m', hm', hp⟩
    have hfirst : n' = n := congrArg Prod.fst hp
    have hsecond : m' = m := congrArg Prod.snd hp
    subst n'
    subst m'
    exact ⟨hn', Finset.mem_inter.mp hm'⟩
  · rintro ⟨hn, hm, hmarked⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨n, hn, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨m, Finset.mem_inter.mpr ⟨hm, hmarked⟩, rfl⟩

/-- The total number of directed row-marked pairs in a family is at most
twice the size of the family. -/
theorem card_fanoDirectedRowMarkedPairs_le_two_mul
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3)) :
    (fanoDirectedRowMarkedPairs localCross s).card ≤ 2 * s.card := by
  unfold fanoDirectedRowMarkedPairs
  calc
    (s.biUnion (fun n ↦
        (s ∩ fanoRowMarkedNeighbors localCross n).image
          (fun m ↦ (n, m)))).card ≤
        ∑ n ∈ s, ((s ∩ fanoRowMarkedNeighbors localCross n).image
          (fun m ↦ (n, m))).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ s, 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have himage :
          ((s ∩ fanoRowMarkedNeighbors localCross n).image
            (fun m ↦ (n, m))).card ≤
            (s ∩ fanoRowMarkedNeighbors localCross n).card :=
        Finset.card_image_le
      have hinter : (s ∩ fanoRowMarkedNeighbors localCross n).card ≤
          (fanoRowMarkedNeighbors localCross n).card :=
        Finset.card_le_card Finset.inter_subset_right
      exact le_trans himage
        (le_trans hinter (card_fanoRowMarkedNeighbors_le_two localCross n))
    _ = 2 * s.card := by
      simp [mul_comm]

/-- Any finite family in which every distinct pair is covered by one
endpoint's row mark has at most five members. -/
theorem card_le_five_of_pairwise_rowMarkedNeighbor_cover
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
      m ∈ fanoRowMarkedNeighbors localCross n ∨
        n ∈ fanoRowMarkedNeighbors localCross m) :
    s.card ≤ 5 := by
  let directed := fanoDirectedRowMarkedPairs localCross s
  let swap : NonzeroVector 3 × NonzeroVector 3 →
      NonzeroVector 3 × NonzeroVector 3 := fun nm ↦ (nm.2, nm.1)
  have hsubset : s.offDiag ⊆ directed ∪ directed.image swap := by
    intro nm hnm
    have hdata := Finset.mem_offDiag.mp hnm
    rcases hcover nm.1 hdata.1 nm.2 hdata.2.1 hdata.2.2 with
      hforward | hbackward
    · apply Finset.mem_union_left
      exact (mem_fanoDirectedRowMarkedPairs_iff
        localCross s nm.1 nm.2).mpr ⟨hdata.1, hdata.2.1, hforward⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(nm.2, nm.1), ?_, rfl⟩
      exact (mem_fanoDirectedRowMarkedPairs_iff
        localCross s nm.2 nm.1).mpr ⟨hdata.2.1, hdata.1, hbackward⟩
  have hdirected : directed.card ≤ 2 * s.card :=
    card_fanoDirectedRowMarkedPairs_le_two_mul localCross s
  have hpairs : s.offDiag.card ≤ 4 * s.card := by
    calc
      s.offDiag.card ≤ (directed ∪ directed.image swap).card :=
        Finset.card_le_card hsubset
      _ ≤ directed.card + (directed.image swap).card :=
        Finset.card_union_le directed (directed.image swap)
      _ ≤ directed.card + directed.card := by
        exact Nat.add_le_add_left Finset.card_image_le directed.card
      _ ≤ 4 * s.card := by omega
  rw [Finset.offDiag_card] at hpairs
  have hseven : s.card ≤ 7 := by
    calc
      s.card ≤ Fintype.card (NonzeroVector 3) := Finset.card_le_univ s
      _ = 7 := card_nonzeroVector_three
  by_contra hsix
  have hsix : 6 ≤ s.card := by omega
  have hcases : s.card = 6 ∨ s.card = 7 := by omega
  rcases hcases with hcard | hcard
  · rw [hcard] at hpairs
    norm_num at hpairs
  · rw [hcard] at hpairs
    norm_num at hpairs

/-- A pairwise disconnected family of planes on the column side contains at
most five plane normals. -/
theorem card_le_five_of_pairwise_not_FanoColumnConnected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ n ∈ s, n ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
      ¬FanoColumnConnected localCross n m) :
    s.card ≤ 5 := by
  apply card_le_five_of_pairwise_rowMarkedNeighbor_cover localCross s
  intro n hn m hm hnm
  exact rowMarkedNeighbor_cover_of_not_FanoColumnConnected
    localCross n m hnm (houtside n hn) (houtside m hm)
      (hdisconnected n hn m hm hnm)

end Cross

end
end Grassmann.BilinearForms
