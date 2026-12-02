import Slice.LowDegreeTest.Matching.Switch

/-!
# Edge sets and adjacency of perfect matchings

The edge set of a perfect matching as two-element finsets, and adjacency of matchings: two
perfect matchings are adjacent when each has exactly two edges that the other lacks
(`matchingAdjacent`).
-/

namespace Slice.LowDegreeTest

/-- The `k`-th edge `{M.left k, M.right k}` of the perfect matching `M`. -/
noncomputable def matchingEdge {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    Finset (Fin (2 * n)) :=
  {M.left k, M.right k}

/-- The edge set of the perfect matching `M`, as a set of two-element subsets of `Fin (2 * n)`. -/
noncomputable def matchingEdges {n : ℕ} (M : PerfectMatching n) :
    Finset (Finset (Fin (2 * n))) :=
  Finset.univ.image (matchingEdge M)

lemma matchingEdge_injective {n : ℕ} (M : PerfectMatching n) :
    Function.Injective (matchingEdge M) := by
  intro k l hkl
  have hmem : M.left k ∈ matchingEdge M l := by
    rw [← hkl]
    simp [matchingEdge]
  have hcases : M.left k = M.left l ∨ M.left k = M.right l := by
    simpa [matchingEdge] using hmem
  rcases hcases with hcases | hcases
  · have hs : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl l :=
      M.vertices_injective hcases
    simpa using hs
  · have hs : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inr l :=
      M.vertices_injective hcases
    cases hs

lemma matchingEdges_card {n : ℕ} (M : PerfectMatching n) :
    (matchingEdges M).card = n := by
  rw [matchingEdges, Finset.card_image_of_injective _ (matchingEdge_injective M)]
  simp

/-- Two perfect matchings are adjacent when each has exactly two edges not in the other, i.e. one
is obtained from the other by re-pairing the four endpoints of two of its edges. -/
def matchingAdjacent {n : ℕ} (M₁ M₂ : PerfectMatching n) : Prop :=
  (matchingEdges M₁ \ matchingEdges M₂).card = 2 ∧
    (matchingEdges M₂ \ matchingEdges M₁).card = 2

lemma finset_eq_pair_of_card_eq_two {α : Type*} [DecidableEq α]
    {s : Finset α} {a b : α} (hs : s.card = 2)
    (ha : a ∈ s) (hb : b ∈ s) (hba : b ≠ a) : s = {a, b} := by
  rcases Finset.card_eq_two.mp hs with ⟨x, y, hxy, hset⟩
  have ha' : a = x ∨ a = y := by
    rw [hset] at ha
    simpa [eq_comm] using ha
  have hb' : b = x ∨ b = y := by
    rw [hset] at hb
    simpa [eq_comm] using hb
  rcases ha' with rfl | rfl
  · rcases hb' with rfl | rfl
    · exact False.elim (hba rfl)
    · simp [hset]
  · rcases hb' with rfl | rfl
    · simp [hset, Finset.pair_comm]
    · exact False.elim (hba rfl)

lemma exists_other_mem_of_card_eq_two {α : Type*} [DecidableEq α]
    {s : Finset α} (hs : s.card = 2) {a : α} (ha : a ∈ s) :
    ∃ b, b ∈ s ∧ b ≠ a := by
  rcases Finset.card_eq_two.mp hs with ⟨x, y, hxy, hset⟩
  rw [hset] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, by rw [hset]; simp, Ne.symm hxy⟩
  · exact ⟨x, by rw [hset]; simp, hxy⟩

/-- The edges of `M₁` that are not edges of `M₂`. -/
noncomputable def matchingChangedEdges {n : ℕ}
    (M₁ M₂ : PerfectMatching n) : Finset (Finset (Fin (2 * n))) :=
  matchingEdges M₁ \ matchingEdges M₂

/-- The vertices covered by the edges of `M₁` that are not edges of `M₂`. -/
noncomputable def matchingChangedVertices {n : ℕ}
    (M₁ M₂ : PerfectMatching n) : Finset (Fin (2 * n)) :=
  (matchingChangedEdges M₁ M₂).biUnion id

lemma matchingEdge_card {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    (matchingEdge M k).card = 2 := by
  simp [matchingEdge, ne_of_lt (M.left_lt_right k)]

lemma matchingEdge_disjoint_of_ne {n : ℕ} (M : PerfectMatching n)
    {k l : Fin n} (hkl : k ≠ l) :
    Disjoint (matchingEdge M k) (matchingEdge M l) := by
  rw [Finset.disjoint_left]
  intro v hvk hvl
  have hvk' : v = M.left k ∨ v = M.right k := by
    simpa [matchingEdge] using hvk
  have hvl' : v = M.left l ∨ v = M.right l := by
    simpa [matchingEdge] using hvl
  rcases hvk' with rfl | rfl <;> rcases hvl' with h | h
  · have hs : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl l :=
      M.vertices_injective h
    exact hkl (by simpa using hs)
  · have hs : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inr l :=
      M.vertices_injective h
    cases hs
  · have hs : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inl l :=
      M.vertices_injective h
    cases hs
  · have hs : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inr l :=
      M.vertices_injective h
    exact hkl (by simpa using hs)

lemma matchingEdge_card_of_mem_matchingEdges {n : ℕ} (M : PerfectMatching n)
    {e : Finset (Fin (2 * n))} (he : e ∈ matchingEdges M) : e.card = 2 := by
  have he' : ∃ k, matchingEdge M k = e := by
    simpa [matchingEdges] using he
  rcases he' with ⟨k, rfl⟩
  exact matchingEdge_card M k

lemma matchingEdges_disjoint_of_ne {n : ℕ} (M : PerfectMatching n)
    {e₁ e₂ : Finset (Fin (2 * n))}
    (he₁ : e₁ ∈ matchingEdges M) (he₂ : e₂ ∈ matchingEdges M)
    (hne : e₁ ≠ e₂) : Disjoint e₁ e₂ := by
  have he₁' : ∃ k, matchingEdge M k = e₁ := by
    simpa [matchingEdges] using he₁
  have he₂' : ∃ l, matchingEdge M l = e₂ := by
    simpa [matchingEdges] using he₂
  rcases he₁' with ⟨k, hk⟩
  rcases he₂' with ⟨l, hl⟩
  rw [← hk, ← hl]
  apply matchingEdge_disjoint_of_ne M
  intro hkl
  exact hne ((hk.symm.trans (congrArg (matchingEdge M) hkl)).trans hl)

lemma matchingChangedEdges_card_of_adjacent {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    (matchingChangedEdges M₁ M₂).card = 2 := by
  exact h.1

/-- Two adjacent matchings differ on exactly four vertices. -/
lemma matchingChangedVertices_card_of_adjacent {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    (matchingChangedVertices M₁ M₂).card = 4 := by
  classical
  rcases Finset.card_eq_two.mp (matchingChangedEdges_card_of_adjacent h) with
    ⟨e₁, e₂, he, hE⟩
  have he₁changed : e₁ ∈ matchingChangedEdges M₁ M₂ := by
    rw [hE]
    simp
  have he₂changed : e₂ ∈ matchingChangedEdges M₁ M₂ := by
    rw [hE]
    simp
  have he₁' : e₁ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he₁changed)).1
  have he₂' : e₂ ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he₂changed)).1
  have hcard₁ := matchingEdge_card_of_mem_matchingEdges M₁ he₁'
  have hcard₂ := matchingEdge_card_of_mem_matchingEdges M₁ he₂'
  have hdisj : Disjoint e₁ e₂ := matchingEdges_disjoint_of_ne M₁ he₁' he₂' he
  rw [show matchingChangedVertices M₁ M₂ =
      ({e₁, e₂} : Finset (Finset (Fin (2 * n)))).biUnion id by
    simp [matchingChangedVertices, hE]]
  rw [show ({e₁, e₂} : Finset (Finset (Fin (2 * n)))).biUnion id = e₁ ∪ e₂ by simp]
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]

lemma matchingEdges_exists_unique_vertex {n : ℕ} (M : PerfectMatching n)
    (v : Fin (2 * n)) :
    ∃! e, e ∈ matchingEdges M ∧ v ∈ e := by
  obtain ⟨a, ha⟩ := M.vertices_surjective v
  rcases a with a | a
  · let e₀ := matchingEdge M a
    have he₀ : e₀ ∈ matchingEdges M := by
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hv₀ : v ∈ e₀ := by
      have hv : M.left a = v := ha
      simpa [e₀, matchingEdge] using
        (Or.inl hv.symm : v = M.left a ∨ v = M.right a)
    refine ⟨e₀, ⟨he₀, hv₀⟩, ?_⟩
    intro e he
    by_contra hne
    exact (Finset.disjoint_left.mp
      (matchingEdges_disjoint_of_ne M he.1 he₀ hne)) he.2 hv₀
  · let e₀ := matchingEdge M a
    have he₀ : e₀ ∈ matchingEdges M := by
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hv₀ : v ∈ e₀ := by
      have hv : M.right a = v := ha
      simpa [e₀, matchingEdge] using
        (Or.inr hv.symm : v = M.left a ∨ v = M.right a)
    refine ⟨e₀, ⟨he₀, hv₀⟩, ?_⟩
    intro e he
    by_contra hne
    exact (Finset.disjoint_left.mp
      (matchingEdges_disjoint_of_ne M he.1 he₀ hne)) he.2 hv₀

lemma matchingEdges_eq_of_mem_of_common_vertex {n : ℕ} (M : PerfectMatching n)
    {e₁ e₂ : Finset (Fin (2 * n))} {v : Fin (2 * n)}
    (he₁ : e₁ ∈ matchingEdges M) (he₂ : e₂ ∈ matchingEdges M)
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact (Finset.disjoint_left.mp
    (matchingEdges_disjoint_of_ne M he₁ he₂ hne)) hv₁ hv₂

/-- For adjacent matchings, the changed vertices are the same from either side. -/
lemma matchingChangedVertices_eq_of_adjacent {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂) :
    matchingChangedVertices M₁ M₂ = matchingChangedVertices M₂ M₁ := by
  classical
  have hforward : ∀ {M₁ M₂ : PerfectMatching n}, matchingAdjacent M₁ M₂ →
      matchingChangedVertices M₁ M₂ ⊆ matchingChangedVertices M₂ M₁ := by
    intro M₁ M₂ h v hv
    change v ∈ (matchingChangedEdges M₁ M₂).biUnion id at hv
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hev⟩
    have he₁ : e ∈ matchingEdges M₁ :=
      (Finset.mem_sdiff.mp he).1
    have he₂ : e ∉ matchingEdges M₂ :=
      (Finset.mem_sdiff.mp he).2
    obtain ⟨e', he', heunique⟩ := matchingEdges_exists_unique_vertex M₂ v
    have he'not : e' ∉ matchingEdges M₁ := by
      intro he'₁
      have heeq : e = e' :=
        matchingEdges_eq_of_mem_of_common_vertex M₁ he₁ he'₁ hev he'.2
      exact he₂ (heeq ▸ he'.1)
    change v ∈ (matchingChangedEdges M₂ M₁).biUnion id
    apply Finset.mem_biUnion.mpr
    refine ⟨e', ?_, he'.2⟩
    change e' ∈ matchingEdges M₂ \ matchingEdges M₁
    exact Finset.mem_sdiff.mpr ⟨he'.1, he'not⟩
  apply Finset.Subset.antisymm
  · exact hforward h
  · exact hforward ⟨h.2, h.1⟩

lemma matchingChangedEdge_intersection_nonempty {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂)
    {e f : Finset (Fin (2 * n))}
    (he : e ∈ matchingChangedEdges M₁ M₂)
    (hf : f ∈ matchingChangedEdges M₂ M₁) :
    (e ∩ f).Nonempty := by
  classical
  obtain ⟨e', he', he'ne⟩ :=
    exists_other_mem_of_card_eq_two (matchingChangedEdges_card_of_adjacent h) he
  have heM₁ : e ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he)).1
  have he'M₁ : e' ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he')).1
  have hfM₂ : f ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf)).1
  have hfnotM₁ : f ∉ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf)).2
  by_contra hne
  have hdisj : Disjoint e f := by
    rw [Finset.disjoint_left]
    intro v hve hvf
    exact hne ⟨v, Finset.mem_inter.mpr ⟨hve, hvf⟩⟩
  have hsub : f ⊆ e' := by
    intro v hvf
    have hv₂ : v ∈ matchingChangedVertices M₂ M₁ := by
      change v ∈ (matchingChangedEdges M₂ M₁).biUnion id
      exact Finset.mem_biUnion.mpr ⟨f, hf, hvf⟩
    have hv₁ : v ∈ matchingChangedVertices M₁ M₂ := by
      rw [matchingChangedVertices_eq_of_adjacent h]
      exact hv₂
    change v ∈ (matchingChangedEdges M₁ M₂).biUnion id at hv₁
    rcases Finset.mem_biUnion.mp hv₁ with ⟨g, hg, hvg⟩
    have hge : g ≠ e := by
      intro hge
      exact hne ⟨v, Finset.mem_inter.mpr ⟨hge ▸ hvg, hvf⟩⟩
    have hpair : matchingChangedEdges M₁ M₂ = {e, e'} :=
      finset_eq_pair_of_card_eq_two
        (matchingChangedEdges_card_of_adjacent h) he he' he'ne
    have hgm : g = e ∨ g = e' := by
      rw [hpair] at hg
      simpa [eq_comm] using hg
    rcases hgm with rfl | rfl
    · exact False.elim (hge rfl)
    · exact hvg
  have hfeq : f = e' := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [matchingEdge_card_of_mem_matchingEdges M₂ hfM₂,
      matchingEdge_card_of_mem_matchingEdges M₁ he'M₁]
  exact hfnotM₁ (by simpa [hfeq] using he'M₁)

/-- For adjacent matchings `M₁, M₂`, a changed edge of `M₁` and a changed edge of `M₂` share
exactly one vertex. -/
lemma matchingChangedEdge_intersection_card_eq_one {n : ℕ}
    {M₁ M₂ : PerfectMatching n} (h : matchingAdjacent M₁ M₂)
    {e f : Finset (Fin (2 * n))}
    (he : e ∈ matchingChangedEdges M₁ M₂)
    (hf : f ∈ matchingChangedEdges M₂ M₁) :
    (e ∩ f).card = 1 := by
  classical
  have hnonempty := matchingChangedEdge_intersection_nonempty h he hf
  have hpos : 0 < (e ∩ f).card := Finset.card_pos.mpr hnonempty
  have heM₁ : e ∈ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using he)).1
  have hfnotM₁ : f ∉ matchingEdges M₁ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf)).2
  have hfM₂ : f ∈ matchingEdges M₂ :=
    (Finset.mem_sdiff.mp (by simpa [matchingChangedEdges] using hf)).1
  have hcarde := matchingEdge_card_of_mem_matchingEdges M₁ heM₁
  have hcardf := matchingEdge_card_of_mem_matchingEdges M₂ hfM₂
  have hle : (e ∩ f).card ≤ 2 := by
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hcarde
  have hnot_two : (e ∩ f).card ≠ 2 := by
    intro htwo
    have heq : e ∩ f = e := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      simp [htwo, hcarde]
    have hef : e ⊆ f := by
      intro v hv
      have hv' : v ∈ e ∩ f := by simpa [heq] using hv
      exact (Finset.mem_inter.mp hv').2
    have hfeq : e = f := by
      apply Finset.eq_of_subset_of_card_le hef
      simp [hcardf, hcarde]
    exact hfnotM₁ (by simpa [hfeq] using heM₁)
  omega

end Slice.LowDegreeTest
