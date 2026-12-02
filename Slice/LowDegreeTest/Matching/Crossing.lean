import Slice.LowDegreeTest.Matching.Adjacency

/-!
# The crossing of two adjacent matchings

Two adjacent matchings differ in two edges `{a, b}`, `{c, d}` of the first, replaced by
`{a, c}`, `{b, d}` in the second. `MatchingCrossing` records this configuration, and
`matchingAdjacent_crossing` shows that every pair of adjacent matchings has one.
-/

namespace Slice.LowDegreeTest

/-- A crossing of two matchings: the changed edges `edge₁ = {a, b}` and `edge₂ = {c, d}` of `M₁`
and the changed edges `cross₁ = {a, c}` and `cross₂ = {b, d}` of `M₂`, where `a, b, c, d` are
`firstVertex`, …, `fourthVertex`. -/
structure MatchingCrossing {n : ℕ} (M₁ M₂ : PerfectMatching n) where
  edge₁ : Finset (Fin (2 * n))
  edge₂ : Finset (Fin (2 * n))
  edge₁_changed : edge₁ ∈ matchingChangedEdges M₁ M₂
  edge₂_changed : edge₂ ∈ matchingChangedEdges M₁ M₂
  edge_ne : edge₁ ≠ edge₂
  cross₁ : Finset (Fin (2 * n))
  cross₂ : Finset (Fin (2 * n))
  cross₁_changed : cross₁ ∈ matchingChangedEdges M₂ M₁
  cross₂_changed : cross₂ ∈ matchingChangedEdges M₂ M₁
  cross_ne : cross₁ ≠ cross₂
  firstVertex : Fin (2 * n)
  secondVertex : Fin (2 * n)
  thirdVertex : Fin (2 * n)
  fourthVertex : Fin (2 * n)
  edge₁_eq : edge₁ = {firstVertex, secondVertex}
  edge₂_eq : edge₂ = {thirdVertex, fourthVertex}
  cross₁_eq : cross₁ = {firstVertex, thirdVertex}
  cross₂_eq : cross₂ = {secondVertex, fourthVertex}

/-- Every pair of adjacent perfect matchings has a crossing. -/
theorem matchingAdjacent_crossing {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    Nonempty (MatchingCrossing M₁ M₂) := by
  classical
  rcases Finset.card_eq_two.mp (matchingChangedEdges_card_of_adjacent h) with
    ⟨e₁, e₂, he, hE⟩
  rcases Finset.card_eq_two.mp (h.2) with ⟨f₁, f₂, hf, hF⟩
  have he₁ : e₁ ∈ matchingChangedEdges M₁ M₂ := by
    rw [hE]
    simp
  have he₂ : e₂ ∈ matchingChangedEdges M₁ M₂ := by
    rw [hE]
    simp
  have hf₁ : f₁ ∈ matchingChangedEdges M₂ M₁ := by
    change f₁ ∈ matchingEdges M₂ \ matchingEdges M₁
    rw [hF]
    simp
  have hf₂ : f₂ ∈ matchingChangedEdges M₂ M₁ := by
    change f₂ ∈ matchingEdges M₂ \ matchingEdges M₁
    rw [hF]
    simp
  have he₁M₁ : e₁ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he₁)).1
  have he₂M₁ : e₂ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he₂)).1
  have hf₁M₂ : f₁ ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf₁)).1
  have hf₂M₂ : f₂ ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf₂)).1
  have ha_nonempty := matchingChangedEdge_intersection_nonempty h he₁ hf₁
  have hb_nonempty := matchingChangedEdge_intersection_nonempty h he₁ hf₂
  have hc_nonempty := matchingChangedEdge_intersection_nonempty h he₂ hf₁
  have hd_nonempty := matchingChangedEdge_intersection_nonempty h he₂ hf₂
  let a := Classical.choose ha_nonempty
  let b := Classical.choose hb_nonempty
  let c := Classical.choose hc_nonempty
  let d := Classical.choose hd_nonempty
  have ha : a ∈ e₁ ∩ f₁ := Classical.choose_spec ha_nonempty
  have hb : b ∈ e₁ ∩ f₂ := Classical.choose_spec hb_nonempty
  have hc : c ∈ e₂ ∩ f₁ := Classical.choose_spec hc_nonempty
  have hd : d ∈ e₂ ∩ f₂ := Classical.choose_spec hd_nonempty
  have hdisj₁ : Disjoint e₁ e₂ :=
    matchingEdges_disjoint_of_ne M₁ he₁M₁ he₂M₁ he
  have hdisj₂ : Disjoint f₁ f₂ :=
    matchingEdges_disjoint_of_ne M₂ hf₁M₂ hf₂M₂ hf
  have hab : b ≠ a := by
    intro hba
    exact (Finset.disjoint_left.mp hdisj₂) (Finset.mem_inter.mp ha).2
      (by simpa [hba] using (Finset.mem_inter.mp hb).2)
  have hcd : d ≠ c := by
    intro hdc
    exact (Finset.disjoint_left.mp hdisj₂) (Finset.mem_inter.mp hc).2
      (by simpa [hdc] using (Finset.mem_inter.mp hd).2)
  have hac : c ≠ a := by
    intro hca
    exact (Finset.disjoint_left.mp hdisj₁) (Finset.mem_inter.mp ha).1
      (by simpa [hca] using (Finset.mem_inter.mp hc).1)
  have hbd : d ≠ b := by
    intro hdb
    exact (Finset.disjoint_left.mp hdisj₁) (Finset.mem_inter.mp hb).1
      (by simpa [hdb] using (Finset.mem_inter.mp hd).1)
  have hcard_e₁ := matchingEdge_card_of_mem_matchingEdges M₁ he₁M₁
  have hcard_e₂ := matchingEdge_card_of_mem_matchingEdges M₁ he₂M₁
  have hcard_f₁ := matchingEdge_card_of_mem_matchingEdges M₂ hf₁M₂
  have hcard_f₂ := matchingEdge_card_of_mem_matchingEdges M₂ hf₂M₂
  have he₁_eq : e₁ = {a, b} :=
    finset_eq_pair_of_card_eq_two hcard_e₁ (Finset.mem_inter.mp ha).1
      (Finset.mem_inter.mp hb).1 hab
  have he₂_eq : e₂ = {c, d} :=
    finset_eq_pair_of_card_eq_two hcard_e₂ (Finset.mem_inter.mp hc).1
      (Finset.mem_inter.mp hd).1 hcd
  have hf₁_eq : f₁ = {a, c} :=
    finset_eq_pair_of_card_eq_two hcard_f₁ (Finset.mem_inter.mp ha).2
      (Finset.mem_inter.mp hc).2 hac
  have hf₂_eq : f₂ = {b, d} :=
    finset_eq_pair_of_card_eq_two hcard_f₂ (Finset.mem_inter.mp hb).2
      (Finset.mem_inter.mp hd).2 hbd
  exact ⟨{
    edge₁ := e₁
    edge₂ := e₂
    edge₁_changed := he₁
    edge₂_changed := he₂
    edge_ne := he
    cross₁ := f₁
    cross₂ := f₂
    cross₁_changed := hf₁
    cross₂_changed := hf₂
    cross_ne := hf
    firstVertex := a
    secondVertex := b
    thirdVertex := c
    fourthVertex := d
    edge₁_eq := he₁_eq
    edge₂_eq := he₂_eq
    cross₁_eq := hf₁_eq
    cross₂_eq := hf₂_eq
  }⟩

end Slice.LowDegreeTest
