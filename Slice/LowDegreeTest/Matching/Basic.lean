import Slice.LowDegreeTest.Basic

/-!
# Perfect matchings and matching completions

A perfect matching of `Fin (2 * n)` is given by its `n` edges `left k < right k`
(`PerfectMatching`). A Boolean point `b ∈ {0,1}^n` selects one endpoint of each edge, and
the selected vertices form the matching completion `matchingCompletion M b`, a point of the
balanced slice `Slice (2 * n) n`. Restricting a function on the slice along these completions
gives a function on the cube (`matchingRestriction`); this is the embedding of the cube into
the slice used by the TR26-152 tester.
-/

namespace Slice.LowDegreeTest



/-- A perfect matching of `Fin (2 * n)`, given by its `n` edges `{left k, right k}` with
`left k < right k`; together the endpoints enumerate every vertex exactly once. -/
structure PerfectMatching (n : ℕ) where
  left : Fin n → Fin (2 * n)
  right : Fin n → Fin (2 * n)
  left_lt_right : ∀ k, left k < right k
  vertices_injective : Function.Injective (Sum.elim left right)
  vertices_surjective : Function.Surjective (Sum.elim left right)

/-- The bijection `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `inl k` to `M.left k` and `inr k` to
`M.right k`. -/
noncomputable def matchingVertexEquiv {n : ℕ} (M : PerfectMatching n) :
    (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  Equiv.ofBijective (Sum.elim M.left M.right)
    ⟨M.vertices_injective, M.vertices_surjective⟩

@[simp] lemma matchingVertexEquiv_apply_left {n : ℕ} (M : PerfectMatching n)
    (k : Fin n) : matchingVertexEquiv M (Sum.inl k) = M.left k := by
  change (Sum.elim M.left M.right) (Sum.inl k) = M.left k
  rfl

@[simp] lemma matchingVertexEquiv_apply_right {n : ℕ} (M : PerfectMatching n)
    (k : Fin n) : matchingVertexEquiv M (Sum.inr k) = M.right k := by
  change (Sum.elim M.left M.right) (Sum.inr k) = M.right k
  rfl

lemma matchingVertexEquiv_symm_left {n : ℕ} (M : PerfectMatching n)
    (k : Fin n) : (matchingVertexEquiv M).symm (M.left k) = Sum.inl k := by
  rw [← matchingVertexEquiv_apply_left M k]
  exact (matchingVertexEquiv M).symm_apply_apply _

lemma matchingVertexEquiv_symm_right {n : ℕ} (M : PerfectMatching n)
    (k : Fin n) : (matchingVertexEquiv M).symm (M.right k) = Sum.inr k := by
  rw [← matchingVertexEquiv_apply_right M k]
  exact (matchingVertexEquiv M).symm_apply_apply _

/-- The index of the edge of `M` containing the vertex `v`. -/
noncomputable def matchingPairIndex {n : ℕ} (M : PerfectMatching n) (v : Fin (2 * n)) : Fin n :=
  match (matchingVertexEquiv M).symm v with
  | Sum.inl k => k
  | Sum.inr k => k

/-- Whether `v` is the right (larger) endpoint of its edge in `M`. -/
noncomputable def matchingVertexIsRight {n : ℕ} (M : PerfectMatching n) (v : Fin (2 * n)) : Bool :=
  match (matchingVertexEquiv M).symm v with
  | Sum.inl _ => false
  | Sum.inr _ => true

@[simp] lemma matchingPairIndex_left {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    matchingPairIndex M (M.left k) = k := by
  simp [matchingPairIndex, matchingVertexEquiv_symm_left]

@[simp] lemma matchingPairIndex_right {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    matchingPairIndex M (M.right k) = k := by
  simp [matchingPairIndex, matchingVertexEquiv_symm_right]

@[simp] lemma matchingVertexIsRight_left {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    matchingVertexIsRight M (M.left k) = false := by
  simp [matchingVertexIsRight, matchingVertexEquiv_symm_left]

@[simp] lemma matchingVertexIsRight_right {n : ℕ} (M : PerfectMatching n) (k : Fin n) :
    matchingVertexIsRight M (M.right k) = true := by
  simp [matchingVertexIsRight, matchingVertexEquiv_symm_right]

/-- The endpoint of the `k`-th edge selected by `b`: the left endpoint if `b k = true`, the right
one otherwise. -/
def matchingSelectedVertex {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) : Fin (2 * n) :=
  if b k = true then M.left k else M.right k

lemma matchingSelectedVertex_injective {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) :
    Function.Injective (matchingSelectedVertex M b) := by
  intro k l hkl
  by_cases hk : b k = true
  · by_cases hl : b l = true
    · have hsum : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl l := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hk, hl] using hkl
      cases hsum
      rfl
    · have hsum : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inr l := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hk, hl] using hkl
      cases hsum
  · by_cases hl : b l = true
    · have hsum : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inl l := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hk, hl] using hkl
      cases hsum
    · have hsum : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inr l := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hk, hl] using hkl
      cases hsum
      rfl

/-- The matching completion of `b ∈ {0,1}^n`: the set of endpoints selected by `b`, one from each
edge of `M`, as a point of the balanced slice `Slice (2 * n) n`. -/
def matchingCompletion {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) : Slice (2 * n) n :=
  ⟨Finset.univ.image (matchingSelectedVertex M b), by
    rw [Finset.card_image_of_injective _ (matchingSelectedVertex_injective M b)]
    simp⟩

@[simp] lemma matchingSelectedVertex_mem_matchingCompletion {n : ℕ}
    (M : PerfectMatching n) (b : BooleanCube n) (k : Fin n) :
    matchingSelectedVertex M b k ∈ (matchingCompletion M b).1 := by
  simp [matchingCompletion]

lemma matchingCompletion_mem_left_iff {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    M.left k ∈ (matchingCompletion M b).1 ↔ b k = true := by
  constructor
  · intro h
    have himage : M.left k ∈
        Finset.univ.image (matchingSelectedVertex M b) := by
      simpa [matchingCompletion] using h
    rcases Finset.mem_image.mp himage with ⟨l, -, heq⟩
    by_cases hl : b l = true
    · have hsum : (Sum.inl l : Fin n ⊕ Fin n) = Sum.inl k := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hl] using heq
      cases hsum
      exact hl
    · have hsum : (Sum.inr l : Fin n ⊕ Fin n) = Sum.inl k := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hl] using heq
      cases hsum
  · intro hb
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_univ _, ?_⟩
    simp [matchingSelectedVertex, hb]

lemma matchingCompletion_mem_right_iff {n : ℕ} (M : PerfectMatching n)
    (b : BooleanCube n) (k : Fin n) :
    M.right k ∈ (matchingCompletion M b).1 ↔ b k = false := by
  constructor
  · intro h
    have himage : M.right k ∈
        Finset.univ.image (matchingSelectedVertex M b) := by
      simpa [matchingCompletion] using h
    rcases Finset.mem_image.mp himage with ⟨l, -, heq⟩
    by_cases hl : b l = true
    · have hsum : (Sum.inl l : Fin n ⊕ Fin n) = Sum.inr k := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hl] using heq
      cases hsum
    · have hsum : (Sum.inr l : Fin n ⊕ Fin n) = Sum.inr k := by
        apply M.vertices_injective
        simpa [matchingSelectedVertex, hl] using heq
      cases hsum
      exact Bool.eq_false_of_ne_true hl
  · intro hb
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_univ _, ?_⟩
    simp [matchingSelectedVertex, hb]

/-- The restriction of a (family of) slice functions to the cube along `M`:
`b ↦ f a (matchingCompletion M b)`. -/
def matchingRestriction {A G : Type*} {n : ℕ}
    (M : PerfectMatching n) (f : A → Slice (2 * n) n → G) :
    A → BooleanCube n → G :=
  fun a b => f a (matchingCompletion M b)

end Slice.LowDegreeTest
