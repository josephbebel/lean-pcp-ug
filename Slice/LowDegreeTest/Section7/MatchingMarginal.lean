import Slice.LowDegreeTest.Section7.RestrictionReindex
import Slice.LowDegreeTest.Matching.PermutationCount
import Slice.LowDegreeTest.Matching.Swap
import Slice.LowDegreeTest.Matching.TransportCube
import Probability.Average.Fubini

/-!
# TR26-152 Section 7: the uniform next-edge marginal

Section 7 of TR26-152 (Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing
Over Boolean Slices*) reveals an indexed uniform perfect matching one edge at a time. This file
proves the exact sampling laws behind that step.

## Main results

* `section7FirstEdge_eventProb_eq`: the first indexed edge of a uniform `PerfectMatching n` is
  uniform among unordered vertex pairs.
* `section7FirstEdgeFiberResidualEquiv`, `section7FirstEdgeFiber_residual_eventProb_eq`:
  conditioned on its first edge, the rest of a uniform matching is a uniform perfect matching
  of the relabelled residual vertex set.
* `section7SequentialMatchingDistance`: revealing one edge and relabelling the residual slice
  preserves the normalized distance to degree-`d` matching polynomials.
* `section7MatchingDistance_eventProb_decompose`: the resulting one-edge decomposition of the
  law of the matching restriction distance, used to chain equations (20) and (21).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The first indexed edge of a complete matching, as an unordered pair (the representation
used in equation (20)). -/
def section7FirstEdge {n : ℕ} (hn : 1 ≤ n) (M : PerfectMatching n) :
    Section7EdgeSample n :=
  ⟨⟨M.right ⟨0, hn⟩, M.left ⟨0, hn⟩⟩,
    Equiv.Perm.mem_finPairsLT.mpr (M.left_lt_right ⟨0, hn⟩)⟩

/-- The endpoint finset of a Section 7 edge sample. -/
def section7EdgeVertices {n : ℕ} (e : Section7EdgeSample n) :
    Finset (Fin (2 * n)) :=
  {e.1.2, e.1.1}

lemma section7EdgeVertices_card {n : ℕ} (e : Section7EdgeSample n) :
    (section7EdgeVertices e).card = 2 := by
  simp [section7EdgeVertices, ne_of_lt (section7EdgeSample_order e)]

lemma section7EdgeVertices_injective {n : ℕ} :
    Function.Injective (section7EdgeVertices (n := n)) := by
  intro e f hef
  have hset :
      ({e.1.2, e.1.1} : Set (Fin (2 * n))) = {f.1.2, f.1.1} := by
    simpa [section7EdgeVertices] using
      congrArg (fun s : Finset (Fin (2 * n)) => (s : Set (Fin (2 * n)))) hef
  rcases Set.pair_eq_pair_iff.mp hset with h | h
  · apply Subtype.ext
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · have he := section7EdgeSample_order e
    have hf := section7EdgeSample_order f
    rw [h.1, h.2] at he
    exact (lt_asymm he hf).elim

lemma section7EdgeVertices_firstEdge {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) :
    section7EdgeVertices (section7FirstEdge hn M) =
      matchingEdge M ⟨0, hn⟩ := by
  simp [section7EdgeVertices, section7FirstEdge, matchingEdge]

/-- A vertex permutation carrying the endpoint set of one sampled edge onto that of another,
obtained from the nonempty fiber `finsetPermImageFiber` without choosing endpoint orientations. -/
noncomputable def section7EdgeTransportPerm {n : ℕ}
    (e f : Section7EdgeSample n) : Equiv.Perm (Fin (2 * n)) := by
  let U := section7EdgeVertices e
  let V := section7EdgeVertices f
  have hcard : U.card = V.card := by
    rw [section7EdgeVertices_card, section7EdgeVertices_card]
  have hpos : 0 < Fintype.card (finsetPermImageFiber U V) := by
    rw [finsetPermImageFiber_card U V hcard]
    positivity
  exact (Fintype.card_pos_iff.mp hpos).some.1

lemma section7EdgeTransportPerm_image {n : ℕ}
    (e f : Section7EdgeSample n) :
    (section7EdgeVertices e).image (section7EdgeTransportPerm e f) =
      section7EdgeVertices f := by
  let U := section7EdgeVertices e
  let V := section7EdgeVertices f
  have hcard : U.card = V.card := by
    rw [section7EdgeVertices_card, section7EdgeVertices_card]
  have hpos : 0 < Fintype.card (finsetPermImageFiber U V) := by
    rw [finsetPermImageFiber_card U V hcard]
    positivity
  exact (Fintype.card_pos_iff.mp hpos).some.2

lemma section7EdgeTransportPerm_symm_image {n : ℕ}
    (e f : Section7EdgeSample n) :
    (section7EdgeVertices f).image (section7EdgeTransportPerm e f).symm =
      section7EdgeVertices e := by
  rw [← section7EdgeTransportPerm_image e f, Finset.image_image]
  simp [Function.comp_def]

lemma section7FirstEdge_matchingTransport_of_image {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) (e f : Section7EdgeSample n)
    (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : (section7EdgeVertices e).image σ = section7EdgeVertices f)
    (hM : section7FirstEdge hn M = e) :
    section7FirstEdge hn (matchingTransport M σ) = f := by
  apply section7EdgeVertices_injective
  calc
    section7EdgeVertices
        (section7FirstEdge hn (matchingTransport M σ)) =
        matchingEdge (matchingTransport M σ)
          ⟨0, hn⟩ :=
      section7EdgeVertices_firstEdge hn _
    _ = {σ (M.left ⟨0, hn⟩), σ (M.right ⟨0, hn⟩)} :=
      matchingEdge_matchingTransport M σ ⟨0, hn⟩
    _ = (matchingEdge M ⟨0, hn⟩).image σ := by
      simp [matchingEdge]
    _ = (section7EdgeVertices (section7FirstEdge hn M)).image σ := by
      rw [section7EdgeVertices_firstEdge]
    _ = (section7EdgeVertices e).image σ := by
      rw [hM]
    _ = section7EdgeVertices f := hσ

/-- Complete matchings whose first indexed edge is `e`. All later indexed
edges remain part of this fiber. -/
def section7FirstEdgeFiber {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) :=
  {M : PerfectMatching n // section7FirstEdge hn M = e}

noncomputable instance section7FirstEdgeFiber_fintype {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) : Fintype (section7FirstEdgeFiber hn e) := by
  unfold section7FirstEdgeFiber
  infer_instance

/-- Vertex transport gives an exact equivalence between any two complete
first-edge fibers. -/
noncomputable def section7FirstEdgeFiberEquiv {n : ℕ} (hn : 1 ≤ n)
    (e f : Section7EdgeSample n) :
    section7FirstEdgeFiber hn e ≃ section7FirstEdgeFiber hn f where
  toFun M :=
    ⟨matchingTransport M.1 (section7EdgeTransportPerm e f),
      section7FirstEdge_matchingTransport_of_image hn M.1 e f
        (section7EdgeTransportPerm e f)
        (section7EdgeTransportPerm_image e f) M.2⟩
  invFun M :=
    ⟨matchingTransport M.1 (section7EdgeTransportPerm e f).symm,
      section7FirstEdge_matchingTransport_of_image hn M.1 f e
        (section7EdgeTransportPerm e f).symm
        (section7EdgeTransportPerm_symm_image e f) M.2⟩
  left_inv M := by
    apply Subtype.ext
    exact matchingTransport_involutive M.1 (section7EdgeTransportPerm e f)
  right_inv M := by
    apply Subtype.ext
    exact matchingTransport_involutive M.1 (section7EdgeTransportPerm e f).symm

/-- Every possible first edge has the same number of complete matching
extensions. This is the finite counting statement behind the paper's uniform
next-edge law. -/
theorem section7FirstEdgeFiber_card_eq {n : ℕ} (hn : 1 ≤ n)
    (e f : Section7EdgeSample n) :
    Fintype.card (section7FirstEdgeFiber hn e) =
      Fintype.card (section7FirstEdgeFiber hn f) :=
  Fintype.card_congr (section7FirstEdgeFiberEquiv hn e f)

/-- The first indexed edge of a uniform complete matching is exactly uniform
among the unordered residual-coordinate edges sampled in equation (20). -/
theorem section7FirstEdge_eventProb_eq {n : ℕ} (hn : 1 ≤ n)
    (E : Section7EdgeSample n → Prop) :
    Probability.eventProb (fun M : PerfectMatching n => E (section7FirstEdge hn M)) =
      Probability.eventProb E := by
  classical
  let map := section7FirstEdge hn
  let M₀ : PerfectMatching n := (perfectMatching_nonempty n).some
  let e₀ : Section7EdgeSample n := map M₀
  let N := Fintype.card (section7FirstEdgeFiber hn e₀)
  have hN : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨M₀, rfl⟩⟩
  have hreg : ∀ e : Section7EdgeSample n,
      Fintype.card {M : PerfectMatching n // map M = e} = N := by
    intro e
    change Fintype.card (section7FirstEdgeFiber hn e) =
      Fintype.card (section7FirstEdgeFiber hn e₀)
    exact section7FirstEdgeFiber_card_eq hn e e₀
  have hdecomp := Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    map (fun M : PerfectMatching n => if E (map M) then (1 : ℝ) else 0)
      hN hreg
  change Probability.avg (fun M : PerfectMatching n =>
      if E (map M) then (1 : ℝ) else 0) =
    Probability.avg (fun e : Section7EdgeSample n => if E e then (1 : ℝ) else 0)
  rw [hdecomp]
  apply congrArg Probability.avg
  funext e
  have hecard : 0 < Fintype.card {M : PerfectMatching n // map M = e} := by
    rw [hreg e]
    exact hN
  let : Nonempty {M : PerfectMatching n // map M = e} :=
    Fintype.card_pos_iff.mp hecard
  calc
    Probability.avg (fun M : {M : PerfectMatching n // map M = e} =>
        if E (map M.1) then (1 : ℝ) else 0) =
        Probability.avg (fun _M : {M : PerfectMatching n // map M = e} =>
          if E e then (1 : ℝ) else 0) := by
      apply congrArg Probability.avg
      funext M
      rw [M.2]
    _ = (if E e then (1 : ℝ) else 0) := Probability.avg_const _

/-! ## The residual matching after fixing the first edge -/

/-- Nonzero pair indices of an `n`-edge matching are canonically the
`n - 1` tail indices. -/
def section7TailIndexEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin (n - 1) ≃ {k : Fin n // k.val ≠ 0} where
  toFun k := ⟨⟨k.val + 1, by
    have hnsub := Nat.sub_add_cancel hn
    omega⟩, Nat.succ_ne_zero k.val⟩
  invFun k := ⟨k.1.val - 1, by omega⟩
  left_inv k := by
    apply Fin.ext
    simp
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.2)]

@[simp] lemma section7TailIndexEquiv_apply_val {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n - 1)) :
    ((section7TailIndexEquiv hn k).1 : ℕ) = k.val + 1 :=
  rfl

lemma section7TailIndexEquiv_apply_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n - 1)) :
    (section7TailIndexEquiv hn k).1 ≠ ⟨0, hn⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma section7FirstEdge_left_eq {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) (e : Section7EdgeSample n)
    (hM : section7FirstEdge hn M = e) :
    M.left ⟨0, hn⟩ = e.1.2 := by
  have h := congrArg (fun q : Section7EdgeSample n => (q.1.2 : Fin (2 * n))) hM
  simpa [section7FirstEdge] using h

lemma section7FirstEdge_right_eq {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) (e : Section7EdgeSample n)
    (hM : section7FirstEdge hn M = e) :
    M.right ⟨0, hn⟩ = e.1.1 := by
  have h := congrArg (fun q : Section7EdgeSample n => q.1.1) hM
  simpa [section7FirstEdge] using h

lemma section7TailLeft_mem_edgeCarrier {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) (e : Section7EdgeSample n)
    (hM : section7FirstEdge hn M = e) (k : Fin (n - 1)) :
    M.left (section7TailIndexEquiv hn k).1 ∈
      edgeCarrier (2 * n) e.1.2 e.1.1 := by
  have hk0 := section7TailIndexEquiv_apply_ne_zero hn k
  have hleft := section7FirstEdge_left_eq hn M e hM
  have hright := section7FirstEdge_right_eq hn M e hM
  simp only [edgeCarrier, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h
    have hvertices :
        M.left (section7TailIndexEquiv hn k).1 = M.right ⟨0, hn⟩ :=
      h.trans hright.symm
    have hsum :
        (Sum.inl (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
          Sum.inr ⟨0, hn⟩ := by
      apply M.vertices_injective
      exact hvertices
    cases hsum
  · intro h
    have hvertices :
        M.left (section7TailIndexEquiv hn k).1 = M.left ⟨0, hn⟩ :=
      h.trans hleft.symm
    have hsum :
        (Sum.inl (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
          Sum.inl ⟨0, hn⟩ := by
      apply M.vertices_injective
      exact hvertices
    exact hk0 (Sum.inl.inj hsum)

lemma section7TailRight_mem_edgeCarrier {n : ℕ} (hn : 1 ≤ n)
    (M : PerfectMatching n) (e : Section7EdgeSample n)
    (hM : section7FirstEdge hn M = e) (k : Fin (n - 1)) :
    M.right (section7TailIndexEquiv hn k).1 ∈
      edgeCarrier (2 * n) e.1.2 e.1.1 := by
  have hk0 := section7TailIndexEquiv_apply_ne_zero hn k
  have hleft := section7FirstEdge_left_eq hn M e hM
  have hright := section7FirstEdge_right_eq hn M e hM
  simp only [edgeCarrier, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h
    have hvertices :
        M.right (section7TailIndexEquiv hn k).1 = M.right ⟨0, hn⟩ :=
      h.trans hright.symm
    have hsum :
        (Sum.inr (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
          Sum.inr ⟨0, hn⟩ := by
      apply M.vertices_injective
      exact hvertices
    exact hk0 (Sum.inr.inj hsum)
  · intro h
    have hvertices :
        M.right (section7TailIndexEquiv hn k).1 = M.left ⟨0, hn⟩ :=
      h.trans hleft.symm
    have hsum :
        (Sum.inr (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
          Sum.inl ⟨0, hn⟩ := by
      apply M.vertices_injective
      exact hvertices
    cases hsum

/-- The unsorted residual endpoint map. It keeps the original left/right side
until the final matching constructor normalizes each residual edge. -/
def section7ResidualRawVertex {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e) :
    (Fin (n - 1) ⊕ Fin (n - 1)) → Fin (2 * (n - 1))
  | Sum.inl k =>
      section7EdgeResidualEquiv e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))
        ⟨M.1.left (section7TailIndexEquiv hn k).1,
          section7TailLeft_mem_edgeCarrier hn M.1 e M.2 k⟩
  | Sum.inr k =>
      section7EdgeResidualEquiv e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))
        ⟨M.1.right (section7TailIndexEquiv hn k).1,
          section7TailRight_mem_edgeCarrier hn M.1 e M.2 k⟩

lemma section7ResidualRawVertex_injective {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e) :
    Function.Injective (section7ResidualRawVertex hn e M) := by
  intro u v huv
  let r := section7EdgeResidualEquiv e.1.2 e.1.1
    (ne_of_lt (section7EdgeSample_order e))
  cases u with
  | inl k =>
      cases v with
      | inl l =>
          have hsub :
              (⟨M.1.left (section7TailIndexEquiv hn k).1,
                  section7TailLeft_mem_edgeCarrier hn M.1 e M.2 k⟩ :
                ↥(edgeCarrier (2 * n) e.1.2 e.1.1)) =
              ⟨M.1.left (section7TailIndexEquiv hn l).1,
                section7TailLeft_mem_edgeCarrier hn M.1 e M.2 l⟩ := by
            apply r.injective
            exact huv
          have hvertices := congrArg Subtype.val hsub
          have hsum :
              (Sum.inl (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
                Sum.inl (section7TailIndexEquiv hn l).1 := by
            apply M.1.vertices_injective
            exact hvertices
          have htail : section7TailIndexEquiv hn k =
              section7TailIndexEquiv hn l := by
            apply Subtype.ext
            exact Sum.inl.inj hsum
          exact congrArg Sum.inl ((section7TailIndexEquiv hn).injective htail)
      | inr l =>
          have hsub :
              (⟨M.1.left (section7TailIndexEquiv hn k).1,
                  section7TailLeft_mem_edgeCarrier hn M.1 e M.2 k⟩ :
                ↥(edgeCarrier (2 * n) e.1.2 e.1.1)) =
              ⟨M.1.right (section7TailIndexEquiv hn l).1,
                section7TailRight_mem_edgeCarrier hn M.1 e M.2 l⟩ := by
            apply r.injective
            exact huv
          have hvertices := congrArg Subtype.val hsub
          have hsum :
              (Sum.inl (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
                Sum.inr (section7TailIndexEquiv hn l).1 := by
            apply M.1.vertices_injective
            exact hvertices
          cases hsum
  | inr k =>
      cases v with
      | inl l =>
          have hsub :
              (⟨M.1.right (section7TailIndexEquiv hn k).1,
                  section7TailRight_mem_edgeCarrier hn M.1 e M.2 k⟩ :
                ↥(edgeCarrier (2 * n) e.1.2 e.1.1)) =
              ⟨M.1.left (section7TailIndexEquiv hn l).1,
                section7TailLeft_mem_edgeCarrier hn M.1 e M.2 l⟩ := by
            apply r.injective
            exact huv
          have hvertices := congrArg Subtype.val hsub
          have hsum :
              (Sum.inr (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
                Sum.inl (section7TailIndexEquiv hn l).1 := by
            apply M.1.vertices_injective
            exact hvertices
          cases hsum
      | inr l =>
          have hsub :
              (⟨M.1.right (section7TailIndexEquiv hn k).1,
                  section7TailRight_mem_edgeCarrier hn M.1 e M.2 k⟩ :
                ↥(edgeCarrier (2 * n) e.1.2 e.1.1)) =
              ⟨M.1.right (section7TailIndexEquiv hn l).1,
                section7TailRight_mem_edgeCarrier hn M.1 e M.2 l⟩ := by
            apply r.injective
            exact huv
          have hvertices := congrArg Subtype.val hsub
          have hsum :
              (Sum.inr (section7TailIndexEquiv hn k).1 : Fin n ⊕ Fin n) =
                Sum.inr (section7TailIndexEquiv hn l).1 := by
            apply M.1.vertices_injective
            exact hvertices
          have htail : section7TailIndexEquiv hn k =
              section7TailIndexEquiv hn l := by
            apply Subtype.ext
            exact Sum.inr.inj hsum
          exact congrArg Sum.inr ((section7TailIndexEquiv hn).injective htail)

/-- The residual endpoints form a bijection because the injective raw map has
the same finite cardinality on source and target. -/
noncomputable def section7ResidualVertexEquiv {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e) :
    (Fin (n - 1) ⊕ Fin (n - 1)) ≃ Fin (2 * (n - 1)) := by
  let baseEquiv : (Fin (n - 1) ⊕ Fin (n - 1)) ≃ Fin (2 * (n - 1)) :=
    finSumFinEquiv.trans
      (Fin.castOrderIso (by omega : (n - 1) + (n - 1) = 2 * (n - 1))).toEquiv
  exact Equiv.ofBijective (section7ResidualRawVertex hn e M)
    ⟨section7ResidualRawVertex_injective hn e M,
      Function.Injective.surjective_of_finite baseEquiv
        (section7ResidualRawVertex_injective hn e M)⟩

/-- Normalize an endpoint bijection into the ordered-endpoint `PerfectMatching`
representation. This is `matchingTransport` of an arbitrary base matching by the unique vertex
relabeling induced by `V`. -/
noncomputable def perfectMatchingOfVertexEquiv {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) : PerfectMatching m :=
  let B : PerfectMatching m := (perfectMatching_nonempty m).some
  let σ : Equiv.Perm (Fin (2 * m)) := (matchingVertexEquiv B).symm.trans V
  matchingTransport B σ

lemma matchingEdge_perfectMatchingOfVertexEquiv {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (k : Fin m) :
    matchingEdge (perfectMatchingOfVertexEquiv V) k =
      {V (Sum.inl k), V (Sum.inr k)} := by
  unfold perfectMatchingOfVertexEquiv
  dsimp only
  rw [matchingEdge_matchingTransport]
  simp only [Equiv.trans_apply]
  rw [matchingVertexEquiv_symm_left, matchingVertexEquiv_symm_right]

lemma perfectMatchingOfVertexEquiv_left {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (k : Fin m) :
    (perfectMatchingOfVertexEquiv V).left k =
      min (V (Sum.inl k)) (V (Sum.inr k)) := by
  unfold perfectMatchingOfVertexEquiv
  dsimp only
  simp [matchingTransport, Equiv.trans_apply,
    matchingVertexEquiv_symm_left, matchingVertexEquiv_symm_right]

lemma perfectMatchingOfVertexEquiv_right {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (k : Fin m) :
    (perfectMatchingOfVertexEquiv V).right k =
      max (V (Sum.inl k)) (V (Sum.inr k)) := by
  unfold perfectMatchingOfVertexEquiv
  dsimp only
  simp [matchingTransport, Equiv.trans_apply,
    matchingVertexEquiv_symm_left, matchingVertexEquiv_symm_right]

/-- Transport source-side pair choices through the endpoint normalization
used by `perfectMatchingOfVertexEquiv`. -/
noncomputable def perfectMatchingOfVertexEquivCube {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (b : BooleanCube m) :
    BooleanCube m :=
  let B : PerfectMatching m := (perfectMatching_nonempty m).some
  let sigma : Equiv.Perm (Fin (2 * m)) :=
    (matchingVertexEquiv B).symm.trans V
  matchingTransportCube B sigma b

lemma matchingSelectedVertex_perfectMatchingOfVertexEquivCube {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (b : BooleanCube m)
    (k : Fin m) :
    matchingSelectedVertex (perfectMatchingOfVertexEquiv V)
        (perfectMatchingOfVertexEquivCube V b) k =
      if b k = true then V (Sum.inl k) else V (Sum.inr k) := by
  unfold perfectMatchingOfVertexEquiv perfectMatchingOfVertexEquivCube
  dsimp only
  rw [matchingTransport_selectedVertex]
  simp only [Equiv.trans_apply]
  by_cases hb : b k = true
  · simp [matchingSelectedVertex, hb, matchingVertexEquiv_symm_left]
  · simp [matchingSelectedVertex, hb, matchingVertexEquiv_symm_right]

/-- Whether endpoint-order normalization reverses the source orientation of a
pair. -/
def perfectMatchingOfVertexEquivFlip {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (k : Fin m) : Bool :=
  decide (V (Sum.inr k) < V (Sum.inl k))

lemma perfectMatchingOfVertexEquivCube_apply {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) (b : BooleanCube m)
    (k : Fin m) :
    perfectMatchingOfVertexEquivCube V b k =
      if perfectMatchingOfVertexEquivFlip V k = true then !(b k) else b k := by
  apply matchingSelectedVertex_bit_eq_of_eq
    (perfectMatchingOfVertexEquiv V)
    (perfectMatchingOfVertexEquivCube V b)
    (fun k => if perfectMatchingOfVertexEquivFlip V k = true then
      !(b k) else b k) k
  rw [matchingSelectedVertex_perfectMatchingOfVertexEquivCube]
  by_cases hb : b k = true
  · by_cases hle : V (Sum.inl k) ≤ V (Sum.inr k)
    · simp [matchingSelectedVertex, hb, hle, not_lt.mpr hle,
        perfectMatchingOfVertexEquivFlip,
        perfectMatchingOfVertexEquiv_left]
    · have hlt : V (Sum.inr k) < V (Sum.inl k) := lt_of_not_ge hle
      have hge : V (Sum.inr k) ≤ V (Sum.inl k) := le_of_lt hlt
      simp [matchingSelectedVertex, hb, hlt, hge,
        perfectMatchingOfVertexEquivFlip,
        perfectMatchingOfVertexEquiv_right]
  · have hb0 : b k = false := Bool.eq_false_of_ne_true hb
    by_cases hle : V (Sum.inl k) ≤ V (Sum.inr k)
    · simp [matchingSelectedVertex, hb, hle, not_lt.mpr hle,
        perfectMatchingOfVertexEquivFlip,
        perfectMatchingOfVertexEquiv_right]
    · have hlt : V (Sum.inr k) < V (Sum.inl k) := lt_of_not_ge hle
      have hge : V (Sum.inr k) ≤ V (Sum.inl k) := le_of_lt hlt
      simp [matchingSelectedVertex, hb, hlt, hge,
        perfectMatchingOfVertexEquivFlip,
        perfectMatchingOfVertexEquiv_left]

/-- Endpoint-order normalization acts on the pair-choice cube by independent
coordinate complements, hence is itself an involutive equivalence. -/
noncomputable def perfectMatchingOfVertexEquivCubeEquiv {m : ℕ}
    (V : (Fin m ⊕ Fin m) ≃ Fin (2 * m)) :
    BooleanCube m ≃ BooleanCube m where
  toFun := perfectMatchingOfVertexEquivCube V
  invFun := perfectMatchingOfVertexEquivCube V
  left_inv b := by
    funext k
    rw [perfectMatchingOfVertexEquivCube_apply,
      perfectMatchingOfVertexEquivCube_apply]
    cases hflip : perfectMatchingOfVertexEquivFlip V k <;> simp
  right_inv b := by
    funext k
    rw [perfectMatchingOfVertexEquivCube_apply,
      perfectMatchingOfVertexEquivCube_apply]
    cases hflip : perfectMatchingOfVertexEquivFlip V k <;> simp

/-- Apply the one-coordinate affine complement substitution over a
finite list of distinct Boolean variables. -/
noncomputable def section7ComplementListPolynomial
    {kappa G : Type*} [AddCommGroup G] [DecidableEq kappa]
    (L : List kappa) (p : GroupPolynomial kappa G) :
    GroupPolynomial kappa G :=
  match L with
  | [] => p
  | i :: tail =>
      section7ComplementListPolynomial tail
        (affineCoordinateComplementPolynomial i p)

/-- Complement exactly the coordinates named by a finite list.  Naming this
coordinate map keeps the polynomial evaluator on the same decidable-equality
instance as its caller. -/
def section7ComplementListCoordinate
    {X kappa : Type*} [DecidableEq kappa]
    (coordinate : X → kappa → Bool) (L : List kappa) : X → kappa → Bool :=
  fun x k => if k ∈ L then !(coordinate x k) else coordinate x k

lemma section7ComplementListPolynomial_degree
    {kappa G : Type*} [AddCommGroup G] [DecidableEq kappa]
    (L : List kappa) (p : GroupPolynomial kappa G) (d : ℕ)
    (hp : p.HasDegreeAtMost d) :
    (section7ComplementListPolynomial L p).HasDegreeAtMost d := by
  induction L generalizing p with
  | nil => exact hp
  | cons i tail ih =>
      exact ih (affineCoordinateComplementPolynomial i p)
        (hasDegreeAtMost_affineCoordinateComplementPolynomial i p d hp)

lemma section7ComplementListPolynomial_eval
    {X kappa G : Type*} [AddCommGroup G] [DecidableEq kappa]
    (coordinate : X → kappa → Bool) (L : List kappa) (hL : L.Nodup)
    (p : GroupPolynomial kappa G) (x : X) :
    GroupPolynomial.eval (section7ComplementListPolynomial L p)
        coordinate x =
      GroupPolynomial.eval p (section7ComplementListCoordinate coordinate L) x := by
  induction L generalizing p with
  | nil =>
      simp only [section7ComplementListPolynomial]
      apply eval_groupPolynomial_congr
      intro k
      simp [section7ComplementListCoordinate]
  | cons i tail ih =>
      have hi : i ∉ tail := (List.nodup_cons.mp hL).1
      have htail : tail.Nodup := (List.nodup_cons.mp hL).2
      rw [show section7ComplementListPolynomial (i :: tail) p =
          section7ComplementListPolynomial tail
            (affineCoordinateComplementPolynomial i p) by rfl]
      rw [ih htail]
      rw [eval_affineCoordinateComplementPolynomial]
      apply congrArg (fun q => GroupPolynomial.eval p q x)
      funext y k
      by_cases hki : k = i
      · subst k
        simp [section7ComplementListCoordinate,
          affineCoordinateComplement, hi]
      · simp [section7ComplementListCoordinate,
          affineCoordinateComplement, hki]

/-- Delete the fixed first edge and relabel every residual endpoint. -/
noncomputable def section7ResidualMatching {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e) :
    PerfectMatching (n - 1) :=
  perfectMatchingOfVertexEquiv (section7ResidualVertexEquiv hn e M)

lemma section7ResidualMatching_edge {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e)
    (k : Fin (n - 1)) :
    matchingEdge (section7ResidualMatching hn e M) k =
      {(section7EdgeResidualEquiv e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)))
          ⟨M.1.left (section7TailIndexEquiv hn k).1,
            section7TailLeft_mem_edgeCarrier hn M.1 e M.2 k⟩,
        (section7EdgeResidualEquiv e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)))
          ⟨M.1.right (section7TailIndexEquiv hn k).1,
            section7TailRight_mem_edgeCarrier hn M.1 e M.2 k⟩} := by
  rw [section7ResidualMatching, matchingEdge_perfectMatchingOfVertexEquiv]
  rfl

/-- Split a pair index into the distinguished first index and a tail index. -/
def section7IndexSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    Fin n ≃ Unit ⊕ Fin (n - 1) where
  toFun k := if hk : k.val = 0 then Sum.inl ()
    else Sum.inr ((section7TailIndexEquiv hn).symm ⟨k, hk⟩)
  invFun s := match s with
    | Sum.inl _ => ⟨0, hn⟩
    | Sum.inr k => (section7TailIndexEquiv hn k).1
  left_inv k := by
    by_cases hk : k.val = 0
    · simp only [hk, dite_true]
      apply Fin.ext
      exact hk.symm
    · simp only [hk, dite_false]
      exact congrArg Subtype.val
        ((section7TailIndexEquiv hn).apply_symm_apply ⟨k, hk⟩)
  right_inv s := by
    cases s with
    | inl u =>
        cases u
        simp
    | inr k =>
        simp

@[simp] lemma section7IndexSplitEquiv_zero {n : ℕ} (hn : 1 ≤ n) :
    section7IndexSplitEquiv hn ⟨0, hn⟩ = Sum.inl () := by
  simp [section7IndexSplitEquiv]

@[simp] lemma section7IndexSplitEquiv_tail {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n - 1)) :
    section7IndexSplitEquiv hn (section7TailIndexEquiv hn k).1 =
      Sum.inr k := by
  rw [show section7IndexSplitEquiv hn (section7TailIndexEquiv hn k).1 =
      Sum.inr ((section7TailIndexEquiv hn).symm
        (section7TailIndexEquiv hn k)) by
    simp [section7IndexSplitEquiv]]
  simp

@[simp] lemma section7IndexSplitEquiv_symm_inl {n : ℕ} (hn : 1 ≤ n) :
    (section7IndexSplitEquiv hn).symm (Sum.inl ()) = ⟨0, hn⟩ := by
  apply (section7IndexSplitEquiv hn).injective
  simp

@[simp] lemma section7IndexSplitEquiv_symm_inr {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n - 1)) :
    (section7IndexSplitEquiv hn).symm (Sum.inr k) =
      (section7TailIndexEquiv hn k).1 := by
  apply (section7IndexSplitEquiv hn).injective
  simp

/-- Source-side pair choices before endpoint-order normalization: the first
pair uses the revealed bit and every tail pair uses the residual cube. -/
def section7SourceMatchingCube {n : ℕ} (hn : 1 ≤ n)
    (bit : Bool) (c : BooleanCube (n - 1)) : BooleanCube n :=
  fun i => match section7IndexSplitEquiv hn i with
    | Sum.inl _ => bit
    | Sum.inr k => c k

@[simp] lemma section7SourceMatchingCube_zero {n : ℕ} (hn : 1 ≤ n)
    (bit : Bool) (c : BooleanCube (n - 1)) :
    section7SourceMatchingCube hn bit c ⟨0, hn⟩ = bit := by
  simp [section7SourceMatchingCube]

@[simp] lemma section7SourceMatchingCube_tail {n : ℕ} (hn : 1 ≤ n)
    (bit : Bool) (c : BooleanCube (n - 1)) (k : Fin (n - 1)) :
    section7SourceMatchingCube hn bit c
        (section7TailIndexEquiv hn k).1 = c k := by
  simp [section7SourceMatchingCube]

/-- Splitting the first matching bit from all tail bits is an exact cube
equivalence. -/
def section7SourceMatchingCubeEquiv {n : ℕ} (hn : 1 ≤ n) :
    Bool × BooleanCube (n - 1) ≃ BooleanCube n where
  toFun q := section7SourceMatchingCube hn q.1 q.2
  invFun b := (b ⟨0, hn⟩, fun k => b (section7TailIndexEquiv hn k).1)
  left_inv q := by
    rcases q with ⟨bit, c⟩
    apply Prod.ext
    · simp
    · funext k
      simp
  right_inv b := by
    funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst i
      simp
    · let k : Fin (n - 1) :=
        (section7TailIndexEquiv hn).symm ⟨i, hi⟩
      have hik : (section7TailIndexEquiv hn k).1 = i := by
        exact congrArg Subtype.val
          ((section7TailIndexEquiv hn).apply_symm_apply ⟨i, hi⟩)
      rw [← hik]
      simp

/-- The canonical equivalence between `Fin 1` and `Unit`. -/
def section7FinOneEquivUnit : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by omega⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

/-- The variable-level reindex corresponding to moving the revealed bit from
the enlarged old cube into the first coordinate of the full matching cube. -/
def section7SequentialMatchingVariableEquiv {n₁ n : ℕ} (hn : 1 ≤ n) :
    MatchingVariable (n₁ + 1) (n - 1) ≃ MatchingVariable n₁ n :=
  (Equiv.sumCongr
      (finSumFinEquiv (m := n₁) (n := 1)).symm
      (Equiv.refl (Fin (n - 1)))).trans
    ((Equiv.sumAssoc (Fin n₁) (Fin 1) (Fin (n - 1))).trans
      (Equiv.sumCongr (Equiv.refl (Fin n₁))
        ((Equiv.sumCongr section7FinOneEquivUnit
          (Equiv.refl (Fin (n - 1)))).trans
            (section7IndexSplitEquiv hn).symm)))

@[simp] lemma section7SequentialMatchingVariableEquiv_old
    {n₁ n : ℕ} (hn : 1 ≤ n) (i : Fin n₁) :
    section7SequentialMatchingVariableEquiv hn
        (Sum.inl (finSumFinEquiv (Sum.inl i))) =
      (Sum.inl i : MatchingVariable n₁ n) := by
  simp [section7SequentialMatchingVariableEquiv, Equiv.trans_apply]

@[simp] lemma section7SequentialMatchingVariableEquiv_bit
    {n₁ n : ℕ} (hn : 1 ≤ n) :
    section7SequentialMatchingVariableEquiv (n₁ := n₁) hn
        (Sum.inl (finSumFinEquiv
          (Sum.inr (⟨0, by omega⟩ : Fin 1)))) =
      (Sum.inr (⟨0, hn⟩ : Fin n) : MatchingVariable n₁ n) := by
  simp [section7SequentialMatchingVariableEquiv, section7FinOneEquivUnit,
    Equiv.trans_apply]

@[simp] lemma section7SequentialMatchingVariableEquiv_tail
    {n₁ n : ℕ} (hn : 1 ≤ n) (k : Fin (n - 1)) :
    section7SequentialMatchingVariableEquiv (n₁ := n₁) hn (Sum.inr k) =
      (Sum.inr (section7TailIndexEquiv hn k).1 :
        MatchingVariable n₁ n) := by
  simp [section7SequentialMatchingVariableEquiv, section7FinOneEquivUnit,
    Equiv.trans_apply]

/-- Reassociate the two left/right index copies so that both first indices
come before both residual index copies. -/
def section7PairIndexSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Fin n ⊕ Fin n) ≃
      ((Unit ⊕ Unit) ⊕ (Fin (n - 1) ⊕ Fin (n - 1))) :=
  (Equiv.sumCongr (section7IndexSplitEquiv hn)
      (section7IndexSplitEquiv hn)).trans
    (Equiv.sumSumSumComm Unit (Fin (n - 1)) Unit (Fin (n - 1)))

lemma section7_edgeCarrier_eq_edgeVertices_compl {n : ℕ}
    (e : Section7EdgeSample n) :
    edgeCarrier (2 * n) e.1.2 e.1.1 = (section7EdgeVertices e)ᶜ := by
  ext v
  simp [edgeCarrier, section7EdgeVertices, and_comm]

/-- The residual carrier used by edge restriction is the complement of the
fixed edge's endpoint finset. -/
def section7EdgeCarrierComplementEquiv {n : ℕ} (e : Section7EdgeSample n) :
    ↥(edgeCarrier (2 * n) e.1.2 e.1.1) ≃
      ↥((section7EdgeVertices e)ᶜ) where
  toFun v := ⟨v.1, by
    rw [← section7_edgeCarrier_eq_edgeVertices_compl e]
    exact v.2⟩
  invFun v := ⟨v.1, by
    rw [section7_edgeCarrier_eq_edgeVertices_compl e]
    exact v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two distinguished side labels enumerate the fixed endpoints in the
same orientation as the sampled edge: left is the smaller endpoint and right
is the larger endpoint. -/
noncomputable def section7EdgeUnitEquiv {n : ℕ} (e : Section7EdgeSample n) :
    (Unit ⊕ Unit) ≃ ↥(section7EdgeVertices e) where
  toFun
    | Sum.inl _ => ⟨e.1.2, by simp [section7EdgeVertices]⟩
    | Sum.inr _ => ⟨e.1.1, by simp [section7EdgeVertices]⟩
  invFun v := if v.1 = e.1.2 then Sum.inl () else Sum.inr ()
  left_inv s := by
    cases s with
    | inl u =>
        cases u
        simp
    | inr u =>
        cases u
        simp [ne_of_gt (section7EdgeSample_order e)]
  right_inv v := by
    apply Subtype.ext
    by_cases hv : v.1 = e.1.2
    · simp [hv]
    · have hv' : v.1 = e.1.1 := by
        have hmem := v.2
        simp [section7EdgeVertices, hv] at hmem
        exact hmem
      simp [hv', ne_of_gt (section7EdgeSample_order e)]

@[simp] lemma section7EdgeUnitEquiv_inl {n : ℕ} (e : Section7EdgeSample n) :
    section7EdgeUnitEquiv e (Sum.inl ()) =
      ⟨e.1.2, by simp [section7EdgeVertices]⟩ :=
  rfl

@[simp] lemma section7EdgeUnitEquiv_inr {n : ℕ} (e : Section7EdgeSample n) :
    section7EdgeUnitEquiv e (Sum.inr ()) =
      ⟨e.1.1, by simp [section7EdgeVertices]⟩ :=
  rfl

lemma section7EdgeUnitEquiv_pair {n : ℕ} (e : Section7EdgeSample n) :
    ({(section7EdgeUnitEquiv e (Sum.inl ())).1,
        (section7EdgeUnitEquiv e (Sum.inr ())).1} :
      Finset (Fin (2 * n))) = section7EdgeVertices e := by
  ext v
  constructor
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact (section7EdgeUnitEquiv e (Sum.inl ())).2
    · rw [hv]
      exact (section7EdgeUnitEquiv e (Sum.inr ())).2
  · intro hv
    let w : ↥(section7EdgeVertices e) := ⟨v, hv⟩
    obtain ⟨u, hu⟩ := (section7EdgeUnitEquiv e).surjective w
    cases u with
    | inl u =>
        cases u
        apply Finset.mem_insert.mpr
        left
        exact (congrArg Subtype.val hu).symm
    | inr u =>
        cases u
        apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        exact (congrArg Subtype.val hu).symm

/-- Insert a residual matching's endpoint bijection behind the two fixed first
edge endpoints. -/
noncomputable def section7ExtendedVertexEquiv {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  (section7PairIndexSplitEquiv hn).trans
    ((Equiv.sumCongr (section7EdgeUnitEquiv e)
      ((matchingVertexEquiv R).trans
        ((section7EdgeResidualEquiv e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))).symm.trans
            (section7EdgeCarrierComplementEquiv e)))).trans
      (finsetComplementSumEquiv (section7EdgeVertices e)))

@[simp] lemma section7ExtendedVertexEquiv_firstLeft {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7ExtendedVertexEquiv hn e R (Sum.inl ⟨0, hn⟩) =
      (section7EdgeUnitEquiv e (Sum.inl ())).1 := by
  simp [section7ExtendedVertexEquiv, section7PairIndexSplitEquiv,
    Equiv.trans_apply, finsetComplementSumEquiv]
  rfl

@[simp] lemma section7ExtendedVertexEquiv_firstRight {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7ExtendedVertexEquiv hn e R (Sum.inr ⟨0, hn⟩) =
      (section7EdgeUnitEquiv e (Sum.inr ())).1 := by
  simp [section7ExtendedVertexEquiv, section7PairIndexSplitEquiv,
    Equiv.trans_apply, finsetComplementSumEquiv]
  rfl

@[simp] lemma section7ExtendedVertexEquiv_tailLeft {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (k : Fin (n - 1)) :
    section7ExtendedVertexEquiv hn e R
        (Sum.inl (section7TailIndexEquiv hn k).1) =
      ((section7EdgeResidualEquiv e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))).symm (R.left k)).1 := by
  simp [section7ExtendedVertexEquiv, section7PairIndexSplitEquiv,
    Equiv.trans_apply, finsetComplementSumEquiv,
    section7EdgeCarrierComplementEquiv]
  rfl

@[simp] lemma section7ExtendedVertexEquiv_tailRight {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (k : Fin (n - 1)) :
    section7ExtendedVertexEquiv hn e R
        (Sum.inr (section7TailIndexEquiv hn k).1) =
      ((section7EdgeResidualEquiv e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))).symm (R.right k)).1 := by
  simp [section7ExtendedVertexEquiv, section7PairIndexSplitEquiv,
    Equiv.trans_apply, finsetComplementSumEquiv,
    section7EdgeCarrierComplementEquiv]
  rfl

/-- Reinsert the fixed first edge in front of a residual matching. -/
noncomputable def section7ExtendMatching {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    PerfectMatching n :=
  perfectMatchingOfVertexEquiv (section7ExtendedVertexEquiv hn e R)

/-- The full matching cube obtained from a revealed first-edge bit and a
residual matching cube, including every orientation flip introduced when the
endpoint bijection is normalized into `PerfectMatching`. -/
noncomputable def section7ExtendMatchingCube {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) : BooleanCube n :=
  perfectMatchingOfVertexEquivCube (section7ExtendedVertexEquiv hn e R)
    (section7SourceMatchingCube hn bit c)

/-- The revealed bit and residual matching cube reindex bijectively onto the
full matching cube. -/
noncomputable def section7ExtendMatchingCubeEquiv {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    Bool × BooleanCube (n - 1) ≃ BooleanCube n :=
  (section7SourceMatchingCubeEquiv hn).trans
    (perfectMatchingOfVertexEquivCubeEquiv
      (section7ExtendedVertexEquiv hn e R))

@[simp] lemma section7ExtendMatchingCubeEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) :
    section7ExtendMatchingCubeEquiv hn e R (bit, c) =
      section7ExtendMatchingCube hn e R bit c :=
  rfl

/-- The complete affine point reindex between the once-restricted residual
matching domain and the corresponding full matching-restriction domain. -/
noncomputable def section7SequentialMatchingPointEquiv
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    (BooleanCube (n₁ + 1) × BooleanCube (n - 1)) ≃
      (BooleanCube n₁ × BooleanCube n) :=
  (Equiv.prodCongr section7AppendBitCubeEquiv.symm
      (Equiv.refl (BooleanCube (n - 1)))).trans
    ((Equiv.prodAssoc (BooleanCube n₁) Bool
      (BooleanCube (n - 1))).trans
        (Equiv.prodCongr (Equiv.refl (BooleanCube n₁))
          (section7ExtendMatchingCubeEquiv hn e R)))

@[simp] lemma section7SequentialMatchingPointEquiv_apply
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (x : BooleanCube n₁) (bit : Bool) (c : BooleanCube (n - 1)) :
    section7SequentialMatchingPointEquiv hn e R
        (section7AppendBitCubeEquiv (x, bit), c) =
      (x, section7ExtendMatchingCube hn e R bit c) := by
  simp [section7SequentialMatchingPointEquiv]

/-- The source variables whose images are complemented by endpoint-order
normalization. -/
def section7SequentialMatchingVariableFlip
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (v : MatchingVariable (n₁ + 1) (n - 1)) : Bool :=
  match section7SequentialMatchingVariableEquiv hn v with
  | Sum.inl _ => false
  | Sum.inr k => perfectMatchingOfVertexEquivFlip
      (section7ExtendedVertexEquiv hn e R) k

@[simp] lemma section7SequentialMatchingVariableFlip_old
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (i : Fin n₁) :
    section7SequentialMatchingVariableFlip hn e R
        (Sum.inl (finSumFinEquiv (Sum.inl i))) = false := by
  unfold section7SequentialMatchingVariableFlip
  rw [section7SequentialMatchingVariableEquiv_old]

@[simp] lemma section7SequentialMatchingVariableFlip_bit
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7SequentialMatchingVariableFlip (n₁ := n₁) hn e R
        (Sum.inl (finSumFinEquiv
          (Sum.inr (⟨0, by omega⟩ : Fin 1)))) =
      perfectMatchingOfVertexEquivFlip
        (section7ExtendedVertexEquiv hn e R) ⟨0, hn⟩ := by
  unfold section7SequentialMatchingVariableFlip
  rw [section7SequentialMatchingVariableEquiv_bit]

@[simp] lemma section7SequentialMatchingVariableFlip_tail
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (k : Fin (n - 1)) :
    section7SequentialMatchingVariableFlip (n₁ := n₁) hn e R (Sum.inr k) =
      perfectMatchingOfVertexEquivFlip
        (section7ExtendedVertexEquiv hn e R)
          (section7TailIndexEquiv hn k).1 := by
  unfold section7SequentialMatchingVariableFlip
  rw [section7SequentialMatchingVariableEquiv_tail]

lemma section7SequentialMatching_coordinate
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (x : BooleanCube n₁) (bit : Bool) (c : BooleanCube (n - 1))
    (v : MatchingVariable (n₁ + 1) (n - 1)) :
    matchingCoordinate
        (section7SequentialMatchingPointEquiv hn e R
          (section7AppendBitCubeEquiv (x, bit), c))
        (section7SequentialMatchingVariableEquiv hn v) =
      if section7SequentialMatchingVariableFlip hn e R v = true then
        !(matchingCoordinate (section7AppendBitCubeEquiv (x, bit), c) v)
      else matchingCoordinate (section7AppendBitCubeEquiv (x, bit), c) v := by
  rw [section7SequentialMatchingPointEquiv_apply]
  rcases v with i | k
  · rcases hi : (finSumFinEquiv (m := n₁) (n := 1)).symm i with j | u
    · have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      rw [section7SequentialMatchingVariableEquiv_old,
        section7SequentialMatchingVariableFlip_old]
      exact (section7AppendBitCubeEquiv_oldCoordinate x bit j).symm
    · have hu : u = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      subst u
      have hi' : i = finSumFinEquiv
          (Sum.inr (⟨0, by omega⟩ : Fin 1)) := by
        rw [← (finSumFinEquiv (m := n₁) (n := 1)).apply_symm_apply i, hi]
      subst i
      rw [section7SequentialMatchingVariableEquiv_bit,
        section7SequentialMatchingVariableFlip_bit]
      change section7ExtendMatchingCube hn e R bit c ⟨0, hn⟩ =
        if perfectMatchingOfVertexEquivFlip
            (section7ExtendedVertexEquiv hn e R) ⟨0, hn⟩ = true then
          !(section7AppendBitCubeEquiv (x, bit)
            (finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1))))
        else section7AppendBitCubeEquiv (x, bit)
          (finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1)))
      rw [section7ExtendMatchingCube,
        perfectMatchingOfVertexEquivCube_apply]
      rw [section7AppendBitCubeEquiv_newCoordinate]
      simp
  · rw [section7SequentialMatchingVariableEquiv_tail,
      section7SequentialMatchingVariableFlip_tail]
    change section7ExtendMatchingCube hn e R bit c
        (section7TailIndexEquiv hn k).1 =
      if perfectMatchingOfVertexEquivFlip
          (section7ExtendedVertexEquiv hn e R)
            (section7TailIndexEquiv hn k).1 = true then
        !(c k) else c k
    rw [section7ExtendMatchingCube,
      perfectMatchingOfVertexEquivCube_apply]
    simp

/-- Source variables whose matching coordinates are reversed by endpoint-order
normalization. -/
noncomputable def section7SequentialMatchingSourceFlipList
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    List (MatchingVariable (n₁ + 1) (n - 1)) :=
  (Finset.univ.filter fun v =>
    section7SequentialMatchingVariableFlip hn e R v = true).toList

/-- The same flipped coordinates after the matching-variable equivalence. -/
noncomputable def section7SequentialMatchingTargetFlipList
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    List (MatchingVariable n₁ n) :=
  (Finset.image (section7SequentialMatchingVariableEquiv hn)
    (Finset.univ.filter fun v =>
      section7SequentialMatchingVariableFlip hn e R v = true)).toList

@[simp] lemma section7SequentialMatchingSourceFlipList_mem
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (v : MatchingVariable (n₁ + 1) (n - 1)) :
    v ∈ section7SequentialMatchingSourceFlipList hn e R ↔
      section7SequentialMatchingVariableFlip hn e R v = true := by
  simp [section7SequentialMatchingSourceFlipList]

@[simp] lemma section7SequentialMatchingTargetFlipList_mem
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (v : MatchingVariable (n₁ + 1) (n - 1)) :
    section7SequentialMatchingVariableEquiv hn v ∈
        section7SequentialMatchingTargetFlipList hn e R ↔
      section7SequentialMatchingVariableFlip hn e R v = true := by
  simp [section7SequentialMatchingTargetFlipList]

/-- Transport a polynomial from the once-restricted residual matching cube to
the corresponding full matching cube, correcting every reversed endpoint
orientation. -/
noncomputable def section7SequentialMatchingPolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (p : GroupPolynomial (MatchingVariable (n₁ + 1) (n - 1)) G) :
    GroupPolynomial (MatchingVariable n₁ n) G :=
  section7ComplementListPolynomial
    (section7SequentialMatchingTargetFlipList hn e R)
    (groupPolynomialMap (section7SequentialMatchingVariableEquiv hn) p)

lemma section7SequentialMatchingPolynomial_degree
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (p : GroupPolynomial (MatchingVariable (n₁ + 1) (n - 1)) G)
    (hp : p.HasDegreeAtMost d) :
    (section7SequentialMatchingPolynomial hn e R p).HasDegreeAtMost d := by
  exact section7ComplementListPolynomial_degree _ _ _
    (hasDegreeAtMost_groupPolynomialMap _ _ _ hp)

lemma section7SequentialMatchingPolynomial_eval
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (p : GroupPolynomial (MatchingVariable (n₁ + 1) (n - 1)) G)
    (x : BooleanCube n₁) (bit : Bool) (c : BooleanCube (n - 1)) :
    GroupPolynomial.eval (section7SequentialMatchingPolynomial hn e R p)
        matchingCoordinate
        (section7SequentialMatchingPointEquiv hn e R
          (section7AppendBitCubeEquiv (x, bit), c)) =
      GroupPolynomial.eval p matchingCoordinate
        (section7AppendBitCubeEquiv (x, bit), c) := by
  rw [section7SequentialMatchingPolynomial,
    section7ComplementListPolynomial_eval matchingCoordinate
      (section7SequentialMatchingTargetFlipList hn e R)
      (Finset.nodup_toList
        (Finset.image (section7SequentialMatchingVariableEquiv hn)
          (Finset.univ.filter fun v =>
            section7SequentialMatchingVariableFlip hn e R v = true)))]
  calc
    _ = GroupPolynomial.eval p
        (fun y v =>
          section7ComplementListCoordinate matchingCoordinate
            (section7SequentialMatchingTargetFlipList hn e R) y
            (section7SequentialMatchingVariableEquiv hn v))
        (section7SequentialMatchingPointEquiv hn e R
          (section7AppendBitCubeEquiv (x, bit), c)) := by
      exact eval_groupPolynomialMap
        (section7ComplementListCoordinate matchingCoordinate
          (section7SequentialMatchingTargetFlipList hn e R))
        (section7SequentialMatchingVariableEquiv hn) p _
    _ = _ := by
      refine eval_groupPolynomial_congr p _ matchingCoordinate _ _ ?_
      intro v
      rw [section7ComplementListCoordinate]
      simp only [section7SequentialMatchingTargetFlipList_mem]
      rw [section7SequentialMatching_coordinate]
      cases hflip : section7SequentialMatchingVariableFlip hn e R v <;>
        simp

/-- Inverse polynomial transport from the full matching cube back to the
once-restricted residual matching cube. -/
noncomputable def section7SequentialMatchingInversePolynomial
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (q : GroupPolynomial (MatchingVariable n₁ n) G) :
    GroupPolynomial (MatchingVariable (n₁ + 1) (n - 1)) G :=
  section7ComplementListPolynomial
    (section7SequentialMatchingSourceFlipList hn e R)
    (groupPolynomialMap
      (section7SequentialMatchingVariableEquiv hn).symm q)

lemma section7SequentialMatchingInversePolynomial_degree
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (q : GroupPolynomial (MatchingVariable n₁ n) G)
    (hq : q.HasDegreeAtMost d) :
    (section7SequentialMatchingInversePolynomial hn e R q).HasDegreeAtMost d := by
  exact section7ComplementListPolynomial_degree _ _ _
    (hasDegreeAtMost_groupPolynomialMap _ _ _ hq)

lemma section7SequentialMatchingInversePolynomial_eval
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (e : Section7EdgeSample n)
    (R : PerfectMatching (n - 1))
    (q : GroupPolynomial (MatchingVariable n₁ n) G)
    (x : BooleanCube n₁) (bit : Bool) (c : BooleanCube (n - 1)) :
    GroupPolynomial.eval
        (section7SequentialMatchingInversePolynomial hn e R q)
        matchingCoordinate (section7AppendBitCubeEquiv (x, bit), c) =
      GroupPolynomial.eval q matchingCoordinate
        (section7SequentialMatchingPointEquiv hn e R
          (section7AppendBitCubeEquiv (x, bit), c)) := by
  rw [section7SequentialMatchingInversePolynomial,
    section7ComplementListPolynomial_eval matchingCoordinate
      (section7SequentialMatchingSourceFlipList hn e R)
      (Finset.nodup_toList
        (Finset.univ.filter fun v =>
          section7SequentialMatchingVariableFlip hn e R v = true))]
  calc
    _ = GroupPolynomial.eval q
        (fun y w =>
          section7ComplementListCoordinate matchingCoordinate
            (section7SequentialMatchingSourceFlipList hn e R) y
            ((section7SequentialMatchingVariableEquiv hn).symm w))
        (section7AppendBitCubeEquiv (x, bit), c) := by
      exact eval_groupPolynomialMap
        (section7ComplementListCoordinate matchingCoordinate
          (section7SequentialMatchingSourceFlipList hn e R))
        (section7SequentialMatchingVariableEquiv hn).symm q _
    _ = _ := by
      refine eval_groupPolynomial_congr q _ matchingCoordinate _ _ ?_
      intro w
      let v := (section7SequentialMatchingVariableEquiv hn).symm w
      have hw : section7SequentialMatchingVariableEquiv hn v = w :=
        (section7SequentialMatchingVariableEquiv hn).apply_symm_apply w
      have hcoord :=
        section7SequentialMatching_coordinate hn e R x bit c v
      rw [hw] at hcoord
      change section7ComplementListCoordinate matchingCoordinate
          (section7SequentialMatchingSourceFlipList hn e R)
          (section7AppendBitCubeEquiv (x, bit), c) v =
        matchingCoordinate
          (section7SequentialMatchingPointEquiv hn e R
            (section7AppendBitCubeEquiv (x, bit), c)) w
      rw [section7ComplementListCoordinate]
      simp only [section7SequentialMatchingSourceFlipList_mem]
      rw [hcoord]

lemma section7ExtendMatching_selectedVertex_zero {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) :
    matchingSelectedVertex (section7ExtendMatching hn e R)
        (section7ExtendMatchingCube hn e R bit c) ⟨0, hn⟩ =
      edgeVertex e.1.2 e.1.1 bit := by
  rw [section7ExtendMatching, section7ExtendMatchingCube,
    matchingSelectedVertex_perfectMatchingOfVertexEquivCube]
  cases bit <;> simp [edgeVertex]

lemma section7ExtendMatching_selectedVertex_tail {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) (k : Fin (n - 1)) :
    matchingSelectedVertex (section7ExtendMatching hn e R)
        (section7ExtendMatchingCube hn e R bit c)
        (section7TailIndexEquiv hn k).1 =
      ((section7EdgeResidualEquiv e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))).symm
          (matchingSelectedVertex R c k)).1 := by
  rw [section7ExtendMatching, section7ExtendMatchingCube,
    matchingSelectedVertex_perfectMatchingOfVertexEquivCube]
  cases hck : c k <;> simp [matchingSelectedVertex, hck]

/-- Completing the extended matching is exactly edge completion of the
inverse-relabelled residual matching completion. This is the slice-level
commuting identity behind the paper's sequential matching restriction. -/
theorem section7ExtendMatching_completion_val {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) :
    (matchingCompletion (section7ExtendMatching hn e R)
        (section7ExtendMatchingCube hn e R bit c)).1 =
      insert (edgeVertex e.1.2 e.1.1 bit)
        ((matchingCompletion R c).1.image (fun v =>
          ((section7EdgeResidualEquiv e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))).symm v).1)) := by
  ext v
  constructor
  · intro hv
    change v ∈ Finset.univ.image
      (matchingSelectedVertex (section7ExtendMatching hn e R)
        (section7ExtendMatchingCube hn e R bit c)) at hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst i
      exact Finset.mem_insert.mpr
        (Or.inl (section7ExtendMatching_selectedVertex_zero hn e R bit c))
    · let k : Fin (n - 1) :=
        (section7TailIndexEquiv hn).symm ⟨i, hi⟩
      have hik : (section7TailIndexEquiv hn k).1 = i := by
        exact congrArg Subtype.val
          ((section7TailIndexEquiv hn).apply_symm_apply ⟨i, hi⟩)
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨matchingSelectedVertex R c k,
        matchingSelectedVertex_mem_matchingCompletion R c k, ?_⟩
      rw [← hik, section7ExtendMatching_selectedVertex_tail]
  · intro hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · change v ∈ Finset.univ.image
        (matchingSelectedVertex (section7ExtendMatching hn e R)
          (section7ExtendMatchingCube hn e R bit c))
      apply Finset.mem_image.mpr
      refine ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
      rw [section7ExtendMatching_selectedVertex_zero]
      exact hv.symm
    · rcases Finset.mem_image.mp hv with ⟨w, hw, hwv⟩
      change w ∈ Finset.univ.image (matchingSelectedVertex R c) at hw
      rcases Finset.mem_image.mp hw with ⟨k, -, hkw⟩
      change v ∈ Finset.univ.image
        (matchingSelectedVertex (section7ExtendMatching hn e R)
          (section7ExtendMatchingCube hn e R bit c))
      apply Finset.mem_image.mpr
      refine ⟨(section7TailIndexEquiv hn k).1, Finset.mem_univ _, ?_⟩
      rw [section7ExtendMatching_selectedVertex_tail, hkw]
      exact hwv

/-- Completing a residual matching cube point, relabelling it back to the slice minus the fixed
edge, and completing the fixed edge with `bit` gives the slice point obtained by completing the
extended matching `section7ExtendMatching` at the extended cube point. -/
theorem section7EdgeCompletion_residualMatching_eq {n : ℕ} (hn : 2 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (bit : Bool) (c : BooleanCube (n - 1)) :
    (⟨(edgeCompletion e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e)) bit
        ((section7EdgeSliceRelabel hn e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))).symm
            (matchingCompletion R c))).1, by
      have hcard := (edgeCompletion e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e)) bit
        ((section7EdgeSliceRelabel hn e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))).symm
            (matchingCompletion R c))).2
      omega⟩ : Slice (2 * n) n) =
      matchingCompletion (section7ExtendMatching (by omega) e R)
        (section7ExtendMatchingCube (by omega) e R bit c) := by
  apply Subtype.ext
  rw [section7ExtendMatching_completion_val]
  rfl

/-- One relabelled edge restriction followed by a residual matching
restriction is pointwise the same function as restriction by the corresponding
extended complete matching. -/
theorem section7RelabelledEdgeRestriction_matchingRestriction
    {n₁ n : ℕ} {G : Type*} (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (x : BooleanCube n₁) (bit : Bool) (c : BooleanCube (n - 1)) :
    matchingRestriction R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)))
        (section7AppendBitCubeEquiv (x, bit)) c =
      matchingRestriction (section7ExtendMatching (by omega) e R)
        (fun x y => f (x, y)) x
        (section7ExtendMatchingCube (by omega) e R bit c) := by
  unfold matchingRestriction
  let y : EdgeSlice (2 * n) (n - 1) e.1.2 e.1.1 :=
    (section7EdgeSliceRelabel hn e.1.2 e.1.1
      (ne_of_lt (section7EdgeSample_order e))).symm
        (matchingCompletion R c)
  have hdomain :
      section7EdgeRestrictionDomainEquiv hn e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)) (x, (bit, y)) =
        (section7AppendBitCubeEquiv (x, bit), matchingCompletion R c) := by
    simp [section7EdgeRestrictionDomainEquiv, y]
  have happly := section7RelabelledEdgeRestriction_apply_equiv hn f
    e.1.2 e.1.1 (ne_of_lt (section7EdgeSample_order e)) (x, (bit, y))
  rw [hdomain] at happly
  rw [happly]
  unfold lemma61EdgeRestrictedFunction
  change f (x, (⟨(edgeCompletion e.1.2 e.1.1
      (ne_of_lt (section7EdgeSample_order e)) bit y).1, _⟩ :
        Slice (2 * n) n)) =
    f (x, matchingCompletion (section7ExtendMatching (by omega) e R)
      (section7ExtendMatchingCube (by omega) e R bit c))
  congr 2
  exact section7EdgeCompletion_residualMatching_eq hn e R bit c

/-- The forward affine polynomial transport identifies the complete mismatch
set after one revealed matching edge with the mismatch set for the extended
full matching. -/
theorem section7SequentialMatchingErrorSet_card
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G] (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (p : GroupPolynomial (MatchingVariable (n₁ + 1) (n - 1)) G) :
    (matchingErrorSet R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))) p).card =
      (matchingErrorSet (section7ExtendMatching (by omega) e R)
        (fun x y => f (x, y))
        (section7SequentialMatchingPolynomial (by omega) e R p)).card := by
  let pointEquiv :=
    section7SequentialMatchingPointEquiv (n₁ := n₁) (by omega) e R
  let pred : BooleanCube n₁ × BooleanCube n → Prop := fun y =>
    GroupPolynomial.eval
        (section7SequentialMatchingPolynomial (by omega) e R p)
        matchingCoordinate y ≠
      f (y.1, matchingCompletion
        (section7ExtendMatching (by omega) e R) y.2)
  rw [matchingErrorSet, matchingErrorSet]
  calc
    _ = (Finset.univ.filter fun y => pred (pointEquiv y)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro y _
      rcases y with ⟨yold, c⟩
      let xb := section7AppendBitCubeEquiv.symm yold
      rcases hxb : xb with ⟨x, bit⟩
      have hyold : section7AppendBitCubeEquiv (x, bit) = yold := by
        rw [← hxb]
        exact section7AppendBitCubeEquiv.apply_symm_apply yold
      subst yold
      unfold pointEquiv pred
      rw [section7SequentialMatchingPointEquiv_apply]
      have hpoly := section7SequentialMatchingPolynomial_eval
        (n₁ := n₁) (by omega) e R p x bit c
      have hsem := section7RelabelledEdgeRestriction_matchingRestriction
        hn f e R x bit c
      unfold matchingRestriction at hsem
      rw [section7SequentialMatchingPointEquiv_apply] at hpoly
      simp at hsem ⊢
      rw [hpoly, ← hsem]
    _ = _ :=
      PCP.DinurReingold.CodeAssembly.card_filter_equiv pointEquiv pred

/-- The inverse affine polynomial transport gives the reverse mismatch-set
identification needed to compare the two attained minima. -/
theorem section7SequentialMatchingInverseErrorSet_card
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G] (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (q : GroupPolynomial (MatchingVariable n₁ n) G) :
    (matchingErrorSet R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)))
        (section7SequentialMatchingInversePolynomial (by omega) e R q)).card =
      (matchingErrorSet (section7ExtendMatching (by omega) e R)
        (fun x y => f (x, y)) q).card := by
  let pointEquiv :=
    section7SequentialMatchingPointEquiv (n₁ := n₁) (by omega) e R
  let pred : BooleanCube n₁ × BooleanCube n → Prop := fun y =>
    GroupPolynomial.eval q matchingCoordinate y ≠
      f (y.1, matchingCompletion
        (section7ExtendMatching (by omega) e R) y.2)
  rw [matchingErrorSet, matchingErrorSet]
  calc
    _ = (Finset.univ.filter fun y => pred (pointEquiv y)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro y _
      rcases y with ⟨yold, c⟩
      let xb := section7AppendBitCubeEquiv.symm yold
      rcases hxb : xb with ⟨x, bit⟩
      have hyold : section7AppendBitCubeEquiv (x, bit) = yold := by
        rw [← hxb]
        exact section7AppendBitCubeEquiv.apply_symm_apply yold
      subst yold
      unfold pointEquiv pred
      rw [section7SequentialMatchingPointEquiv_apply]
      have hpoly := section7SequentialMatchingInversePolynomial_eval
        (n₁ := n₁) (by omega) e R q x bit c
      have hsem := section7RelabelledEdgeRestriction_matchingRestriction
        hn f e R x bit c
      unfold matchingRestriction at hsem
      simp at hsem ⊢
      rw [hpoly, section7SequentialMatchingPointEquiv_apply, hsem]
    _ = _ :=
      PCP.DinurReingold.CodeAssembly.card_filter_equiv pointEquiv pred

/-- Revealing one matching edge, relabelling the residual slice, and extending
the residual matching preserve the minimum degree-bounded mismatch count. -/
theorem section7SequentialMatchingErrorCard
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G] (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    matchingRestrictionErrorCard (d := d) R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))) =
      matchingRestrictionErrorCard (d := d)
        (section7ExtendMatching (by omega) e R) (fun x y => f (x, y)) := by
  apply le_antisymm
  · rcases matchingRestrictionErrorCard_spec (d := d)
        (section7ExtendMatching (by omega) e R)
        (fun x y => f (x, y)) with ⟨q, hq, hqcard⟩
    calc
      matchingRestrictionErrorCard (d := d) R
          (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))) ≤
        (matchingErrorSet R
          (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e)))
          (section7SequentialMatchingInversePolynomial
            (by omega) e R q)).card :=
        matchingRestrictionErrorCard_min _ _
          (section7SequentialMatchingInversePolynomial_degree
            (d := d) (by omega) e R q hq)
      _ = (matchingErrorSet (section7ExtendMatching (by omega) e R)
          (fun x y => f (x, y)) q).card :=
        section7SequentialMatchingInverseErrorSet_card hn f e R q
      _ = matchingRestrictionErrorCard (d := d)
          (section7ExtendMatching (by omega) e R) (fun x y => f (x, y)) :=
        hqcard
  · rcases matchingRestrictionErrorCard_spec (d := d) R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))) with ⟨p, hp, hpcard⟩
    calc
      matchingRestrictionErrorCard (d := d)
          (section7ExtendMatching (by omega) e R) (fun x y => f (x, y)) ≤
        (matchingErrorSet (section7ExtendMatching (by omega) e R)
          (fun x y => f (x, y))
          (section7SequentialMatchingPolynomial (by omega) e R p)).card :=
        matchingRestrictionErrorCard_min _ _
          (section7SequentialMatchingPolynomial_degree
            (d := d) (by omega) e R p hp)
      _ = (matchingErrorSet R
          (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))) p).card :=
        (section7SequentialMatchingErrorSet_card hn f e R p).symm
      _ = matchingRestrictionErrorCard (d := d) R
          (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))) := hpcard

/-- Revealing one matching edge and transporting the remaining coordinates
preserve the normalized distance to degree-`d` matching polynomials. -/
theorem section7SequentialMatchingDistance
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G] (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    matchingRestrictionDistance (d := d) R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))) =
      matchingRestrictionDistance (d := d)
        (section7ExtendMatching (by omega) e R) (fun x y => f (x, y)) := by
  unfold matchingRestrictionDistance
  rw [section7SequentialMatchingErrorCard (d := d) hn f e R]
  have hexponent : n₁ + 1 + (n - 1) = n₁ + n := by
    omega
  rw [hexponent]

lemma section7ExtendMatching_firstEdge_set {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    matchingEdge (section7ExtendMatching hn e R) ⟨0, hn⟩ =
      section7EdgeVertices e := by
  rw [section7ExtendMatching, matchingEdge_perfectMatchingOfVertexEquiv,
    section7ExtendedVertexEquiv_firstLeft,
    section7ExtendedVertexEquiv_firstRight]
  exact section7EdgeUnitEquiv_pair e

lemma section7ExtendMatching_firstEdge {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7FirstEdge hn (section7ExtendMatching hn e R) = e := by
  apply section7EdgeVertices_injective
  rw [section7EdgeVertices_firstEdge,
    section7ExtendMatching_firstEdge_set]

/-- The inverse direction lands in the exact fixed-first-edge fiber. -/
noncomputable def section7ExtendMatchingFiber {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7FirstEdgeFiber hn e :=
  ⟨section7ExtendMatching hn e R, section7ExtendMatching_firstEdge hn e R⟩

lemma section7ResidualMatching_edge_image {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e)
    (k : Fin (n - 1)) :
    matchingEdge (section7ResidualMatching hn e M) k =
      (matchingEdge M.1 (section7TailIndexEquiv hn k).1).image
        (section7EdgeResidualIndex (by
          have hk := k.isLt
          have hnsub := Nat.sub_add_cancel hn
          omega : 2 ≤ n) e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))) := by
  rw [section7ResidualMatching_edge]
  simp [matchingEdge, section7EdgeResidualIndex_of_mem,
    section7TailLeft_mem_edgeCarrier hn M.1 e M.2 k,
    section7TailRight_mem_edgeCarrier hn M.1 e M.2 k]

lemma section7ExtendMatching_tailEdge_image {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1))
    (k : Fin (n - 1)) :
    matchingEdge (section7ExtendMatching hn e R)
        (section7TailIndexEquiv hn k).1 =
      (matchingEdge R k).image (fun v =>
        ((section7EdgeResidualEquiv e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e))).symm v).1) := by
  rw [section7ExtendMatching, matchingEdge_perfectMatchingOfVertexEquiv,
    section7ExtendedVertexEquiv_tailLeft,
    section7ExtendedVertexEquiv_tailRight]
  simp [matchingEdge]

lemma perfectMatching_ext_edge {m : ℕ} (M N : PerfectMatching m)
    (h : ∀ k, matchingEdge M k = matchingEdge N k) : M = N := by
  have hleft : M.left = N.left := by
    funext k
    exact (matching_left_right_eq_of_matchingEdge_eq (h k)).1
  have hright : M.right = N.right := by
    funext k
    exact (matching_left_right_eq_of_matchingEdge_eq (h k)).2
  cases M
  cases N
  simp_all

/-- Reinserting the first edge into the residual matching of `M` recovers `M`. -/
theorem section7ExtendMatching_residualMatching_eq {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (M : section7FirstEdgeFiber hn e) :
    section7ExtendMatching hn e (section7ResidualMatching hn e M) = M.1 := by
  apply perfectMatching_ext_edge
  intro i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst i
    rw [section7ExtendMatching_firstEdge_set,
      ← section7EdgeVertices_firstEdge hn M.1, M.2]
  · let k : Fin (n - 1) :=
      (section7TailIndexEquiv hn).symm ⟨i, hi⟩
    have hik : (section7TailIndexEquiv hn k).1 = i := by
      exact congrArg Subtype.val
        ((section7TailIndexEquiv hn).apply_symm_apply ⟨i, hi⟩)
    rw [← hik, section7ExtendMatching_tailEdge_image,
      section7ResidualMatching_edge]
    simp [matchingEdge]

/-- Deleting the first edge from an extended matching recovers the residual matching. -/
theorem section7ResidualMatching_extendMatching_eq {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (R : PerfectMatching (n - 1)) :
    section7ResidualMatching hn e (section7ExtendMatchingFiber hn e R) = R := by
  apply perfectMatching_ext_edge
  intro k
  rw [section7ResidualMatching_edge_image]
  change Finset.image _
      (matchingEdge (section7ExtendMatching hn e R)
        (section7TailIndexEquiv hn k).1) = matchingEdge R k
  rw [section7ExtendMatching_tailEdge_image, Finset.image_image]
  simp [matchingEdge, Function.comp_def,
    section7EdgeResidualIndex_of_mem]

/-- Fixing the first edge of an indexed complete matching leaves exactly a
uniformly indexed perfect matching on the relabeled residual carrier. -/
noncomputable def section7FirstEdgeFiberResidualEquiv {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) :
    section7FirstEdgeFiber hn e ≃ PerfectMatching (n - 1) where
  toFun := section7ResidualMatching hn e
  invFun := section7ExtendMatchingFiber hn e
  left_inv M := by
    apply Subtype.ext
    exact section7ExtendMatching_residualMatching_eq hn e M
  right_inv R := section7ResidualMatching_extendMatching_eq hn e R

/-- Conditional on a fixed first edge, the residual complete matching is exactly uniform. This
is the completion marginal used in the corrected equation (21) (ERRATA.md E222). -/
theorem section7FirstEdgeFiber_residual_eventProb_eq {n : ℕ} (hn : 1 ≤ n)
    (e : Section7EdgeSample n) (E : PerfectMatching (n - 1) → Prop) :
    Probability.eventProb (fun M : section7FirstEdgeFiber hn e =>
        E (section7ResidualMatching hn e M)) =
      Probability.eventProb E := by
  change Probability.avg (fun M : section7FirstEdgeFiber hn e =>
      if E (section7ResidualMatching hn e M) then (1 : ℝ) else 0) =
    Probability.avg (fun R : PerfectMatching (n - 1) => if E R then (1 : ℝ) else 0)
  have h := Probability.avg_equiv (section7FirstEdgeFiberResidualEquiv hn e)
    (fun R : PerfectMatching (n - 1) => if E R then (1 : ℝ) else 0)
  change Probability.avg (fun M : section7FirstEdgeFiber hn e =>
      if E (section7ResidualMatching hn e M) then (1 : ℝ) else 0) =
    Probability.avg (fun R : PerfectMatching (n - 1) => if E R then (1 : ℝ) else 0) at h
  exact h

/-- A uniform complete matching decomposes into its uniform first edge and a uniform residual
matching, with the normalized restriction distance transported to the corresponding one-edge
restricted function. This is the one-edge conditional decomposition used to chain equations
(20) and (21) (ERRATA.md E222). -/
theorem section7MatchingDistance_eventProb_decompose
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G] (hn : 2 ≤ n)
    (f : BooleanCube n₁ × Slice (2 * n) n → G) (E : ℚ → Prop) :
    Probability.eventProb (fun M : PerfectMatching n =>
        E (matchingRestrictionDistance (d := d) M (fun x y => f (x, y)))) =
      Probability.avg (fun e : Section7EdgeSample n =>
        Probability.eventProb (fun R : PerfectMatching (n - 1) =>
          E (matchingRestrictionDistance (d := d) R
            (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
              (ne_of_lt (section7EdgeSample_order e)))))) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let first := section7FirstEdge hn1
  let M₀ : PerfectMatching n := (perfectMatching_nonempty n).some
  let e₀ : Section7EdgeSample n := first M₀
  let N := Fintype.card (section7FirstEdgeFiber hn1 e₀)
  have hN : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨M₀, rfl⟩⟩
  have hreg : ∀ e : Section7EdgeSample n,
      Fintype.card {M : PerfectMatching n // first M = e} = N := by
    intro e
    change Fintype.card (section7FirstEdgeFiber hn1 e) =
      Fintype.card (section7FirstEdgeFiber hn1 e₀)
    exact section7FirstEdgeFiber_card_eq hn1 e e₀
  have hdecomp := Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    first
    (fun M : PerfectMatching n =>
      if E (matchingRestrictionDistance (d := d) M
        (fun x y => f (x, y))) then (1 : ℝ) else 0)
    hN hreg
  change Probability.avg (fun M : PerfectMatching n =>
      if E (matchingRestrictionDistance (d := d) M
        (fun x y => f (x, y))) then (1 : ℝ) else 0) =
    Probability.avg (fun e : Section7EdgeSample n =>
      Probability.eventProb (fun R : PerfectMatching (n - 1) =>
        E (matchingRestrictionDistance (d := d) R
          (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
            (ne_of_lt (section7EdgeSample_order e))))))
  rw [hdecomp]
  apply congrArg Probability.avg
  funext e
  change Probability.eventProb (fun M : section7FirstEdgeFiber hn1 e =>
      E (matchingRestrictionDistance (d := d) M.1
        (fun x y => f (x, y)))) =
    Probability.eventProb (fun R : PerfectMatching (n - 1) =>
      E (matchingRestrictionDistance (d := d) R
        (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
          (ne_of_lt (section7EdgeSample_order e)))))
  apply Probability.eventProb_equiv
    (section7FirstEdgeFiberResidualEquiv hn1 e)
  intro M
  change E (matchingRestrictionDistance (d := d) M.1
      (fun x y => f (x, y))) ↔
    E (matchingRestrictionDistance (d := d)
      (section7ResidualMatching hn1 e M)
      (section7RelabelledEdgeRestriction hn f e.1.2 e.1.1
        (ne_of_lt (section7EdgeSample_order e))))
  have hdistance := section7SequentialMatchingDistance
    (d := d) hn f e (section7ResidualMatching hn1 e M)
  rw [section7ExtendMatching_residualMatching_eq hn1 e M] at hdistance
  rw [hdistance]

/-- Consequently the next edge is uniform among the relabeled residual
vertices, conditioned on any fixed first edge. -/
theorem section7FirstEdgeFiber_nextEdge_eventProb_eq {n : ℕ} (hn : 2 ≤ n)
    (e : Section7EdgeSample n) (E : Section7EdgeSample (n - 1) → Prop) :
    Probability.eventProb (fun M : section7FirstEdgeFiber (by omega) e =>
        E (section7FirstEdge (by omega)
          (section7ResidualMatching (by omega) e M))) =
      Probability.eventProb E := by
  have htail : 1 ≤ n - 1 := by omega
  have hres := section7FirstEdgeFiber_residual_eventProb_eq (by omega) e
    (fun R : PerfectMatching (n - 1) => E (section7FirstEdge htail R))
  change Probability.eventProb (fun M : section7FirstEdgeFiber (by omega) e =>
      E (section7FirstEdge htail
        (section7ResidualMatching (by omega) e M))) =
    Probability.eventProb (fun R : PerfectMatching (n - 1) =>
      E (section7FirstEdge htail R)) at hres
  calc
    Probability.eventProb (fun M : section7FirstEdgeFiber (by omega) e =>
        E (section7FirstEdge (by omega)
          (section7ResidualMatching (by omega) e M))) =
        Probability.eventProb (fun R : PerfectMatching (n - 1) =>
          E (section7FirstEdge htail R)) := hres
    _ = Probability.eventProb E := section7FirstEdge_eventProb_eq htail E

end

end Slice.LowDegreeTest
