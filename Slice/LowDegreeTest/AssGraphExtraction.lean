import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Matching-or-star extraction for the grid low-degree test

The finite graph dichotomy used in Lemma 16 of Amireddy, Srinivasan and Sudan [ASS23] (low-degree
testing over grids): a large set of edges contains either a large matching or a large star.
Edges are represented by their two-element vertex finsets, so the argument forgets the
orientation of a restriction choice; `ass_exists_matching_or_star_of_directed` handles directed
edges, and `ass_exists_indexed_matching_or_star_of_directed` enumerates the endpoints of the
matching or star.
-/

namespace Slice.LowDegreeTest

noncomputable section

/-- A set of two-element edges is a matching when distinct edges are disjoint. -/
def assEdgeMatching {V : Type*} [DecidableEq V]
    (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

instance assEdgeMatching_decidable {V : Type*} [DecidableEq V]
    (M : Finset (Finset V)) : Decidable (assEdgeMatching M) := by
  unfold assEdgeMatching
  infer_instance

/-- The matchings contained in the edge set `E`. -/
def assMatchingCandidates {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  E.powerset.filter assEdgeMatching

lemma exists_assMaximumMatching
    {V : Type*} [DecidableEq V] (E : Finset (Finset V)) :
    ∃ M : Finset (Finset V),
      M ⊆ E ∧ assEdgeMatching M ∧
        ∀ A : Finset (Finset V),
          A ⊆ E → assEdgeMatching A → A.card ≤ M.card := by
  classical
  let candidates := assMatchingCandidates E
  have hempty : (∅ : Finset (Finset V)) ∈ candidates := by
    simp [candidates, assMatchingCandidates, assEdgeMatching]
  let cards := candidates.image Finset.card
  have hcards : cards.Nonempty := by
    exact ⟨0, Finset.mem_image.mpr ⟨∅, hempty, rfl⟩⟩
  let maximumCard := cards.max' hcards
  have hmaximumCard : maximumCard ∈ cards := by
    exact Finset.max'_mem cards hcards
  rcases Finset.mem_image.mp hmaximumCard with
    ⟨M, hMcandidate, hMcard⟩
  have hMdata : M ⊆ E ∧ assEdgeMatching M := by
    simpa [candidates, assMatchingCandidates] using hMcandidate
  refine ⟨M, hMdata.1, hMdata.2, ?_⟩
  intro A hAE hAmatching
  have hAcandidate : A ∈ candidates := by
    simp [candidates, assMatchingCandidates, hAE, hAmatching]
  have hAcard : A.card ∈ cards :=
    Finset.mem_image.mpr ⟨A, hAcandidate, rfl⟩
  calc
    A.card ≤ maximumCard := Finset.le_max' cards A.card hAcard
    _ = M.card := hMcard.symm

lemma assMaximumMatching_edge_intersects
    {V : Type*} [DecidableEq V]
    (E M : Finset (Finset V))
    (hEdge : ∀ e ∈ E, e.card = 2)
    (hME : M ⊆ E) (hMmatching : assEdgeMatching M)
    (hmaximum : ∀ A : Finset (Finset V),
      A ⊆ E → assEdgeMatching A → A.card ≤ M.card)
    {e : Finset V} (heE : e ∈ E) :
    ∃ f ∈ M, ¬Disjoint e f := by
  classical
  by_contra hintersects
  push Not at hintersects
  have heNonempty : e ≠ ∅ := by
    intro he
    have hcard := hEdge e heE
    simp [he] at hcard
  have heM : e ∉ M := by
    intro heM
    have hself := hintersects e heM
    exact heNonempty ((Finset.disjoint_self_iff_empty e).mp hself)
  have hinsertSubset : insert e M ⊆ E := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfM
    · exact heE
    · exact hME hfM
  have hinsertMatching : assEdgeMatching (insert e M) := by
    intro f hf g hg hfg
    rcases Finset.mem_insert.mp hf with rfl | hfM
    · rcases Finset.mem_insert.mp hg with rfl | hgM
      · exact (hfg rfl).elim
      · exact hintersects g hgM
    · rcases Finset.mem_insert.mp hg with rfl | hgM
      · exact (hintersects f hfM).symm
      · exact hMmatching f hfM g hgM hfg
  have hcard := hmaximum (insert e M) hinsertSubset hinsertMatching
  rw [Finset.card_insert_of_notMem heM] at hcard
  omega

/-- The vertices covered by the edges of `M`. -/
def assMatchingVertices {V : Type*} [DecidableEq V]
    (M : Finset (Finset V)) : Finset V :=
  M.biUnion id

/-- The edges of `E` incident to the vertex `v`. -/
def assIncidentEdges {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  E.filter (fun e => v ∈ e)

lemma assMatchingVertices_card_le
    {V : Type*} [DecidableEq V]
    (M : Finset (Finset V))
    (hEdge : ∀ e ∈ M, e.card = 2) :
    (assMatchingVertices M).card ≤ 2 * M.card := by
  classical
  calc
    (assMatchingVertices M).card ≤ ∑ e ∈ M, e.card := by
      exact Finset.card_biUnion_le
    _ = ∑ _e ∈ M, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact hEdge e he
    _ = 2 * M.card := by simp [Nat.mul_comm]

lemma assMaximumMatching_edge_cover
    {V : Type*} [DecidableEq V]
    (E M : Finset (Finset V))
    (hEdge : ∀ e ∈ E, e.card = 2)
    (hME : M ⊆ E) (hMmatching : assEdgeMatching M)
    (hmaximum : ∀ A : Finset (Finset V),
      A ⊆ E → assEdgeMatching A → A.card ≤ M.card) :
    E ⊆ (assMatchingVertices M).biUnion (assIncidentEdges E) := by
  classical
  intro e heE
  obtain ⟨f, hfM, hef⟩ := assMaximumMatching_edge_intersects
    E M hEdge hME hMmatching hmaximum heE
  obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hef
  apply Finset.mem_biUnion.mpr
  refine ⟨v, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨f, hfM, hvf⟩
  · exact Finset.mem_filter.mpr ⟨heE, hve⟩

lemma assEdge_card_le_of_maximumMatching
    {V : Type*} [DecidableEq V]
    (E M : Finset (Finset V)) (L : ℕ)
    (hEdge : ∀ e ∈ E, e.card = 2)
    (hME : M ⊆ E) (hMmatching : assEdgeMatching M)
    (hmaximum : ∀ A : Finset (Finset V),
      A ⊆ E → assEdgeMatching A → A.card ≤ M.card)
    (hstar : ∀ v, (assIncidentEdges E v).card < L) :
    E.card ≤ 2 * M.card * (L - 1) := by
  classical
  have hcover := assMaximumMatching_edge_cover
    E M hEdge hME hMmatching hmaximum
  have hvertexCard : (assMatchingVertices M).card ≤ 2 * M.card := by
    apply assMatchingVertices_card_le
    intro e heM
    exact hEdge e (hME heM)
  have hincident : ∀ v ∈ assMatchingVertices M,
      (assIncidentEdges E v).card ≤ L - 1 := by
    intro v _hv
    have := hstar v
    omega
  calc
    E.card ≤ ((assMatchingVertices M).biUnion
        (assIncidentEdges E)).card := Finset.card_le_card hcover
    _ ≤ (assMatchingVertices M).card * (L - 1) :=
      Finset.card_biUnion_le_card_mul
        (assMatchingVertices M) (assIncidentEdges E) (L - 1) hincident
    _ ≤ (2 * M.card) * (L - 1) := by
      exact Nat.mul_le_mul_right (L - 1) hvertexCard
    _ = 2 * M.card * (L - 1) := rfl

/-- Quantitative graph dichotomy used in ASS Lemma 16.  More than
`2(L-1)^2` two-element edges contain either a matching of at least `L` edges
or at least `L` distinct edges incident to one vertex. -/
theorem ass_exists_matching_or_star
    {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (L : ℕ)
    (hEdge : ∀ e ∈ E, e.card = 2)
    (hlarge : 2 * (L - 1) * (L - 1) < E.card) :
    (∃ M : Finset (Finset V),
      M ⊆ E ∧ assEdgeMatching M ∧ L ≤ M.card) ∨
      ∃ v : V, L ≤ (assIncidentEdges E v).card := by
  classical
  obtain ⟨M, hME, hMmatching, hmaximum⟩ :=
    exists_assMaximumMatching E
  by_cases hMcard : L ≤ M.card
  · exact Or.inl ⟨M, hME, hMmatching, hMcard⟩
  · right
    by_contra hstar
    push Not at hstar
    have hcard := assEdge_card_le_of_maximumMatching
      E M L hEdge hME hMmatching hmaximum hstar
    have hMsmall : M.card ≤ L - 1 := by omega
    have hbound : 2 * M.card * (L - 1) ≤ 2 * (L - 1) * (L - 1) := by
      exact Nat.mul_le_mul_right (L - 1)
        (Nat.mul_le_mul_left 2 hMsmall)
    omega

/-- The undirected edge `{u, v}` underlying a directed edge `(u, v)`. -/
def assUndirectedEdge {V : Type*} [DecidableEq V]
    (e : V × V) : Finset V :=
  {e.1, e.2}

/-- The undirected edges underlying a set of directed edges. -/
def assUndirectedEdges {V : Type*} [DecidableEq V]
    (D : Finset (V × V)) : Finset (Finset V) :=
  D.image assUndirectedEdge

lemma assUndirectedEdge_card
    {V : Type*} [DecidableEq V] (e : V × V) (he : e.1 ≠ e.2) :
    (assUndirectedEdge e).card = 2 := by
  simp [assUndirectedEdge, he]

lemma assUndirectedEdges_edge_card
    {V : Type*} [DecidableEq V] (D : Finset (V × V))
    (hloop : ∀ e ∈ D, e.1 ≠ e.2)
    {s : Finset V} (hs : s ∈ assUndirectedEdges D) :
    s.card = 2 := by
  rcases Finset.mem_image.mp hs with ⟨e, heD, rfl⟩
  exact assUndirectedEdge_card e (hloop e heD)

lemma assDirectedEdgeFiber_card_le_four
    {V : Type*} [DecidableEq V] (D : Finset (V × V))
    (hloop : ∀ e ∈ D, e.1 ≠ e.2)
    {s : Finset V} (hs : s ∈ assUndirectedEdges D) :
    (D.filter (fun e => assUndirectedEdge e = s)).card ≤ 4 := by
  classical
  have hsCard : s.card = 2 :=
    assUndirectedEdges_edge_card D hloop hs
  have hsub : D.filter (fun e => assUndirectedEdge e = s) ⊆ s ×ˢ s := by
    intro e he
    have hes : assUndirectedEdge e = s := (Finset.mem_filter.mp he).2
    apply Finset.mem_product.mpr
    constructor
    · rw [← hes]
      simp [assUndirectedEdge]
    · rw [← hes]
      simp [assUndirectedEdge]
  calc
    (D.filter (fun e => assUndirectedEdge e = s)).card ≤ (s ×ˢ s).card :=
      Finset.card_le_card hsub
    _ = s.card * s.card := Finset.card_product s s
    _ = 4 := by rw [hsCard]

lemma assDirectedEdges_card_le_four_mul_undirected
    {V : Type*} [DecidableEq V] (D : Finset (V × V))
    (hloop : ∀ e ∈ D, e.1 ≠ e.2) :
    D.card ≤ 4 * (assUndirectedEdges D).card := by
  classical
  apply Finset.card_le_mul_card_image D 4
  intro s hs
  exact assDirectedEdgeFiber_card_le_four D hloop hs

/-- Directed form of the ASS graph dichotomy.  The factor eight is the
orientation-fiber bound four times the undirected endpoint-cover bound two. -/
theorem ass_exists_matching_or_star_of_directed
    {V : Type*} [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ)
    (hloop : ∀ e ∈ D, e.1 ≠ e.2)
    (hlarge : 8 * (L - 1) * (L - 1) < D.card) :
    (∃ M : Finset (Finset V),
      M ⊆ assUndirectedEdges D ∧ assEdgeMatching M ∧ L ≤ M.card) ∨
      ∃ v : V, L ≤ (assIncidentEdges (assUndirectedEdges D) v).card := by
  have hdirected := assDirectedEdges_card_le_four_mul_undirected D hloop
  have hundirectedLarge :
      2 * (L - 1) * (L - 1) < (assUndirectedEdges D).card := by
    by_contra h
    have hsmall : (assUndirectedEdges D).card ≤
        2 * (L - 1) * (L - 1) := by omega
    have hscaled : 4 * (assUndirectedEdges D).card ≤
        4 * (2 * (L - 1) * (L - 1)) := Nat.mul_le_mul_left 4 hsmall
    have hreassoc : 4 * (2 * (L - 1) * (L - 1)) =
        8 * (L - 1) * (L - 1) := by ring
    have hcontradiction : D.card ≤ 8 * (L - 1) * (L - 1) :=
      hdirected.trans (hscaled.trans_eq hreassoc)
    exact (Nat.not_lt_of_ge hcontradiction) hlarge
  exact ass_exists_matching_or_star
    (assUndirectedEdges D) L
    (fun s hs => assUndirectedEdges_edge_card D hloop hs)
    hundirectedLarge

/-- A chosen first endpoint of a two-element finset. -/
noncomputable def assEdgeFirst
    {V : Type*} [DecidableEq V] (e : Finset V) (he : e.card = 2) : V :=
  Classical.choose (Finset.card_eq_two.mp he)

/-- The other endpoint of a two-element finset, paired with `assEdgeFirst`. -/
noncomputable def assEdgeSecond
    {V : Type*} [DecidableEq V] (e : Finset V) (he : e.card = 2) : V :=
  Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp he))

lemma assEdgeEndpoints_spec
    {V : Type*} [DecidableEq V] (e : Finset V) (he : e.card = 2) :
    assEdgeFirst e he ≠ assEdgeSecond e he ∧
      e = {assEdgeFirst e he, assEdgeSecond e he} := by
  exact Classical.choose_spec
    (Classical.choose_spec (Finset.card_eq_two.mp he))

lemma assEdgeMatching_select_exact
    {V : Type*} [DecidableEq V]
    (E M : Finset (Finset V)) (L : ℕ)
    (hME : M ⊆ E) (hMmatching : assEdgeMatching M)
    (hMcard : L ≤ M.card)
    (hEdge : ∀ e ∈ E, e.card = 2) :
    ∃ a b : Fin L → V,
      (∀ i, a i ≠ b i) ∧
      (∀ i, ({a i, b i} : Finset V) ∈ E) ∧
      ∀ i j, i ≠ j →
        Disjoint ({a i, b i} : Finset V) ({a j, b j}) := by
  classical
  obtain ⟨M₀, hM₀M, hM₀card⟩ := Finset.exists_subset_card_eq hMcard
  let edgeEquiv : Fin L ≃ {e // e ∈ M₀} :=
    (Finset.equivFinOfCardEq hM₀card).symm
  let edge : Fin L → Finset V := fun i => (edgeEquiv i).1
  have hedgeM₀ : ∀ i, edge i ∈ M₀ := by
    intro i
    exact (edgeEquiv i).2
  have hedgeE : ∀ i, edge i ∈ E := by
    intro i
    exact hME (hM₀M (hedgeM₀ i))
  have hedgeCard : ∀ i, (edge i).card = 2 := by
    intro i
    exact hEdge (edge i) (hedgeE i)
  let a : Fin L → V := fun i => assEdgeFirst (edge i) (hedgeCard i)
  let b : Fin L → V := fun i => assEdgeSecond (edge i) (hedgeCard i)
  have hedgeSpec : ∀ i,
      a i ≠ b i ∧ edge i = ({a i, b i} : Finset V) := by
    intro i
    exact assEdgeEndpoints_spec (edge i) (hedgeCard i)
  refine ⟨a, b, fun i => (hedgeSpec i).1, ?_, ?_⟩
  · intro i
    rw [← (hedgeSpec i).2]
    exact hedgeE i
  · intro i j hij
    rw [← (hedgeSpec i).2, ← (hedgeSpec j).2]
    apply hMmatching
    · exact hM₀M (hedgeM₀ i)
    · exact hM₀M (hedgeM₀ j)
    · intro hedge
      apply hij
      apply edgeEquiv.injective
      apply Subtype.ext
      exact hedge

lemma assEdge_exists_other
    {V : Type*} [DecidableEq V] (e : Finset V)
    (he : e.card = 2) {center : V} (hcenter : center ∈ e) :
    ∃ leaf : V, leaf ≠ center ∧ e = {center, leaf} := by
  rcases Finset.card_eq_two.mp he with ⟨x, y, hxy, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcenter
  rcases hcenter with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · refine ⟨x, hxy, ?_⟩
    ext z
    simp [or_comm]

lemma assEdgeStar_select_exact
    {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (center : V) (L : ℕ)
    (hstar : L ≤ (assIncidentEdges E center).card)
    (hEdge : ∀ e ∈ E, e.card = 2) :
    ∃ leaves : Finset V,
      center ∉ leaves ∧ leaves.card = L ∧
        ∀ leaf ∈ leaves, ({center, leaf} : Finset V) ∈ E := by
  classical
  obtain ⟨S, hSincident, hScard⟩ :=
    Finset.exists_subset_card_eq hstar
  let edgeEquiv : Fin L ≃ {e // e ∈ S} :=
    (Finset.equivFinOfCardEq hScard).symm
  let edge : Fin L → Finset V := fun i => (edgeEquiv i).1
  have hedgeS : ∀ i, edge i ∈ S := by
    intro i
    exact (edgeEquiv i).2
  have hedgeIncident : ∀ i, edge i ∈ assIncidentEdges E center := by
    intro i
    exact hSincident (hedgeS i)
  have hedgeE : ∀ i, edge i ∈ E := by
    intro i
    exact (Finset.mem_filter.mp (hedgeIncident i)).1
  have hcenterEdge : ∀ i, center ∈ edge i := by
    intro i
    exact (Finset.mem_filter.mp (hedgeIncident i)).2
  have hedgeCard : ∀ i, (edge i).card = 2 := by
    intro i
    exact hEdge (edge i) (hedgeE i)
  have hleafData : ∀ i, ∃ leaf : V,
      leaf ≠ center ∧ edge i = {center, leaf} := by
    intro i
    exact assEdge_exists_other (edge i) (hedgeCard i) (hcenterEdge i)
  let leaf : Fin L → V := fun i => Classical.choose (hleafData i)
  have hleafSpec : ∀ i,
      leaf i ≠ center ∧ edge i = ({center, leaf i} : Finset V) := by
    intro i
    exact Classical.choose_spec (hleafData i)
  have hleafInjective : Function.Injective leaf := by
    intro i j hij
    apply edgeEquiv.injective
    apply Subtype.ext
    change edge i = edge j
    rw [(hleafSpec i).2, (hleafSpec j).2, hij]
  let leaves : Finset V := Finset.univ.image leaf
  have hleavesCard : leaves.card = L := by
    rw [show leaves = Finset.univ.image leaf by rfl]
    rw [Finset.card_image_of_injective _ hleafInjective]
    simp
  have hcenterLeaves : center ∉ leaves := by
    intro hcenter
    rcases Finset.mem_image.mp hcenter with ⟨i, _hi, hleaf⟩
    exact (hleafSpec i).1 hleaf
  refine ⟨leaves, hcenterLeaves, hleavesCard, ?_⟩
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, _hi, rfl⟩
  rw [← (hleafSpec i).2]
  exact hedgeE i

/-- Directed matching-or-star dichotomy with enumerated endpoints: more than `8(L-1)^2` loopless
directed edges yield either `L` pairwise disjoint edges `{a i, b i}` or a center with `L`
distinct leaves, all edges of the underlying undirected graph. This is the form used by the
gluing step of the grid low-degree test. -/
theorem ass_exists_indexed_matching_or_star_of_directed
    {V : Type*} [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ)
    (hloop : ∀ e ∈ D, e.1 ≠ e.2)
    (hlarge : 8 * (L - 1) * (L - 1) < D.card) :
    (∃ a b : Fin L → V,
      (∀ i, a i ≠ b i) ∧
      (∀ i, ({a i, b i} : Finset V) ∈ assUndirectedEdges D) ∧
      ∀ i j, i ≠ j →
        Disjoint ({a i, b i} : Finset V) ({a j, b j})) ∨
      ∃ center : V, ∃ leaves : Finset V,
        center ∉ leaves ∧ leaves.card = L ∧
          ∀ leaf ∈ leaves,
            ({center, leaf} : Finset V) ∈ assUndirectedEdges D := by
  rcases ass_exists_matching_or_star_of_directed D L hloop hlarge with
    hmatching | hstar
  · left
    rcases hmatching with ⟨M, hME, hMmatching, hMcard⟩
    exact assEdgeMatching_select_exact
      (assUndirectedEdges D) M L hME hMmatching hMcard
      (fun e he => assUndirectedEdges_edge_card D hloop he)
  · right
    rcases hstar with ⟨center, hcenter⟩
    obtain ⟨leaves, hcenterLeaves, hleavesCard, hleaves⟩ :=
      assEdgeStar_select_exact (assUndirectedEdges D) center L hcenter
        (fun e he => assUndirectedEdges_edge_card D hloop he)
    exact ⟨center, leaves, hcenterLeaves, hleavesCard, hleaves⟩

end

end Slice.LowDegreeTest
