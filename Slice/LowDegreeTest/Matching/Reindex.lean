import Slice.LowDegreeTest.Matching.Chain
import Slice.LowDegreeTest.Matching.CompletionTransport

/-!
# Relabelling the edges of a perfect matching

`matchingReindex M τ` lists the same edges as `M` in the order given by `τ`; it has the same
edge set and the same completions after the corresponding relabelling of the cube.
`matchingEdgeReindex` recovers the relabelling from two matchings with equal edge sets.
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- The perfect matching whose `k`-th edge is the `τ k`-th edge of `M`. -/
noncomputable def matchingReindex {n : ℕ} (M : PerfectMatching n)
    (τ : Fin n ≃ Fin n) : PerfectMatching n :=
  { left := fun k => M.left (τ k)
    right := fun k => M.right (τ k)
    left_lt_right := fun k => M.left_lt_right (τ k)
    vertices_injective := by
      intro a b hab
      apply (Equiv.sumCongr τ τ).injective
      apply M.vertices_injective
      cases a <;> cases b <;> simpa using hab
    vertices_surjective := by
      intro v
      obtain ⟨a, ha⟩ := M.vertices_surjective v
      rcases a with a | a
      · refine ⟨Sum.inl (τ.symm a), ?_⟩
        simpa using ha
      · refine ⟨Sum.inr (τ.symm a), ?_⟩
        simpa using ha }

lemma matchingReindex_edge {n : ℕ} (M : PerfectMatching n)
    (τ : Fin n ≃ Fin n) (k : Fin n) :
    matchingEdge (matchingReindex M τ) k = matchingEdge M (τ k) := by
  rfl

lemma matchingReindex_edges {n : ℕ} (M : PerfectMatching n)
    (τ : Fin n ≃ Fin n) :
    matchingEdges (matchingReindex M τ) = matchingEdges M := by
  classical
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨k, hk⟩ := matchingEdge_exists_of_mem_matchingEdges
      (matchingReindex M τ) he
    apply Finset.mem_image.mpr
    refine ⟨τ k, Finset.mem_univ _, ?_⟩
    simpa [matchingReindex_edge] using hk
  · intro e he
    obtain ⟨k, hk⟩ := matchingEdge_exists_of_mem_matchingEdges M he
    apply Finset.mem_image.mpr
    refine ⟨τ.symm k, Finset.mem_univ _, ?_⟩
    rw [matchingReindex_edge, Equiv.apply_symm_apply]
    exact hk

lemma matchingEdge_mem_of_edges_eq {n : ℕ} {M N : PerfectMatching n}
    (hEdges : matchingEdges M = matchingEdges N) (k : Fin n) :
    matchingEdge M k ∈ matchingEdges N := by
  rw [← hEdges]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- For two matchings with the same edge set, the index in `N` of the `k`-th edge of `M`. -/
noncomputable def matchingEdgeReindexFn {n : ℕ}
    (M N : PerfectMatching n)
    (hEdges : matchingEdges M = matchingEdges N) (k : Fin n) : Fin n :=
  matchingEdgeIndex N (matchingEdge M k)
    (matchingEdge_mem_of_edges_eq hEdges k)

/-- For two matchings with the same edge set, the permutation of edge indices sending the
position of an edge in `M` to its position in `N` (`matchingEdgeReindex_spec`). -/
noncomputable def matchingEdgeReindex {n : ℕ}
    (M N : PerfectMatching n)
    (hEdges : matchingEdges M = matchingEdges N) : Fin n ≃ Fin n :=
  Equiv.ofBijective (matchingEdgeReindexFn M N hEdges)
    (by
      constructor
      · intro k l hkl
        apply matchingEdge_injective M
        calc
          matchingEdge M k = matchingEdge N (matchingEdgeReindexFn M N hEdges k) := by
            symm
            exact matchingEdgeIndex_spec N (matchingEdge M k)
              (matchingEdge_mem_of_edges_eq hEdges k)
          _ = matchingEdge N (matchingEdgeReindexFn M N hEdges l) :=
            congrArg (matchingEdge N) hkl
          _ = matchingEdge M l :=
            matchingEdgeIndex_spec N (matchingEdge M l)
              (matchingEdge_mem_of_edges_eq hEdges l)
      · intro k
        have hkM : matchingEdge N k ∈ matchingEdges M := by
          rw [hEdges]
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        obtain ⟨j, hj⟩ := matchingEdge_exists_of_mem_matchingEdges M hkM
        refine ⟨j, ?_⟩
        apply matchingEdge_injective N
        calc
          matchingEdge N (matchingEdgeReindexFn M N hEdges j) = matchingEdge M j :=
            matchingEdgeIndex_spec N (matchingEdge M j)
              (matchingEdge_mem_of_edges_eq hEdges j)
          _ = matchingEdge N k := hj
      )

lemma matchingEdgeReindex_apply {n : ℕ}
    (M N : PerfectMatching n)
    (hEdges : matchingEdges M = matchingEdges N) (k : Fin n) :
    matchingEdgeReindex M N hEdges k = matchingEdgeReindexFn M N hEdges k := by
  rfl

lemma matchingEdgeReindex_spec {n : ℕ}
    (M N : PerfectMatching n)
    (hEdges : matchingEdges M = matchingEdges N) (k : Fin n) :
    matchingEdge N (matchingEdgeReindex M N hEdges k) = matchingEdge M k := by
  rw [matchingEdgeReindex_apply]
  exact
    matchingEdgeIndex_spec N (matchingEdge M k)
      (matchingEdge_mem_of_edges_eq hEdges k)

/-- The cube point `b ∘ τ`, which relabels coordinates by `τ`. -/
def matchingReindexCube {n : ℕ} (τ : Fin n ≃ Fin n)
    (b : BooleanCube n) : BooleanCube n :=
  fun k => b (τ k)

lemma matchingReindex_selectedVertex {n : ℕ} (M : PerfectMatching n)
    (τ : Fin n ≃ Fin n) (b : BooleanCube n) (k : Fin n) :
    matchingSelectedVertex (matchingReindex M τ)
        (matchingReindexCube τ b) k =
      matchingSelectedVertex M b (τ k) := by
  by_cases hb : b (τ k) = true
  · simp [matchingSelectedVertex, matchingReindexCube, matchingReindex, hb]
  · have hb' : b (τ k) = false := Bool.eq_false_of_ne_true hb
    simp [matchingSelectedVertex, matchingReindexCube, matchingReindex, hb']

lemma matchingReindex_completion {n : ℕ} (M : PerfectMatching n)
    (τ : Fin n ≃ Fin n) (b : BooleanCube n) :
    matchingCompletion (matchingReindex M τ) (matchingReindexCube τ b) =
      matchingCompletion M b := by
  apply Subtype.ext
  apply Finset.ext
  intro v
  constructor
  · intro hv
    have hv' : v ∈ Finset.univ.image
        (matchingSelectedVertex (matchingReindex M τ)
          (matchingReindexCube τ b)) := by
      simpa [matchingCompletion] using hv
    rcases Finset.mem_image.mp hv' with ⟨k, -, hk⟩
    apply Finset.mem_image.mpr
    refine ⟨τ k, Finset.mem_univ _, ?_⟩
    rw [← matchingReindex_selectedVertex]
    exact hk
  · intro hv
    have hv' : v ∈ Finset.univ.image (matchingSelectedVertex M b) := by
      simpa [matchingCompletion] using hv
    rcases Finset.mem_image.mp hv' with ⟨k, -, hk⟩
    apply Finset.mem_image.mpr
    refine ⟨τ.symm k, Finset.mem_univ _, ?_⟩
    rw [matchingReindex_selectedVertex, Equiv.apply_symm_apply]
    exact hk

/-- Two perfect matchings with the same edge set differ only by an ordering of the edges:
`M` is `N` reindexed by `matchingEdgeReindex M N hEdges`. -/
lemma matchingReindex_eq_of_edges_eq {n : ℕ}
    {M N : PerfectMatching n}
    (hEdges : matchingEdges M = matchingEdges N) :
    matchingReindex N (matchingEdgeReindex M N hEdges) = M := by
  have hleft : (matchingReindex N (matchingEdgeReindex M N hEdges)).left = M.left := by
    funext k
    have hendpoints := matching_left_right_eq_of_matchingEdge_eq
      (matchingEdgeReindex_spec M N hEdges k)
    simpa [matchingReindex] using hendpoints.1
  have hright : (matchingReindex N (matchingEdgeReindex M N hEdges)).right = M.right := by
    funext k
    have hendpoints := matching_left_right_eq_of_matchingEdge_eq
      (matchingEdgeReindex_spec M N hEdges k)
    simpa [matchingReindex] using hendpoints.2
  cases M with
  | mk Mleft Mright Mlt Minj Msurj =>
    cases N with
    | mk Nleft Nright Nlt Ninj Nsurj =>
      simp_all [matchingReindex]

end Slice.LowDegreeTest
