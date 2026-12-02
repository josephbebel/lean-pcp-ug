import Expanders.ZigZag.Family
import Expanders.ZigZag.Dinur.PerronSign
import PCP.Dinur.Spectral.ExpanderConstruction

/-!
# Vertex transport and the RVW edge-expander family

`ConstraintGraph.mapVertices` transports labelled edges along a vertex map.
For an equivalence, it preserves adjacency counts, regularity, cut-edge counts,
and edge expansion. `toFin` uses `Fintype.equivFin` to put the Reingold–Vadhan–Wigderson
(RVW) family on `Fin (Fintype.card (Vtype D t))` (`rvwGraphFin`), preserving degree `2(D²)`
and the expansion bound.

The RVW family has vertex counts `(D⁴)^{t+1}`. `RelaxedEdgeExpanderSupply`
records graphs at these unbounded geometric sizes; Dinur's `EdgeExpanderSupply`
requires a graph at every size.  The size padding in `Expanders.ZigZag.Regularize`, used by
`Expanders.ZigZag.Construction`, produces the latter.

Both structures restrict positive expansion to graphs with at least two
vertices: `edgeExpansion` is zero at sizes zero and one. The construction
`rvwRelaxedSupply` here takes a base graph with `lambda2 ≤ 1/5` and per-member
connectivity and Perron-sign hypotheses. The separate estimate
`rvwGraphFin_expansion_ge_signfree` needs connectivity but no sign hypothesis.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

namespace ConstraintGraph

variable {V W S : Type*}

/-! ## Vertex transport of a constraint graph -/

/-- Transport a labelled edge's endpoints along a vertex map. -/
def mapEdge (f : V → W) (e : ConstraintEdge V S) : ConstraintEdge W S :=
  ⟨f e.fst, f e.snd, e.rel⟩

/-- **Vertex transport.**  Relabel the vertices of a constraint graph along a map
`f : V → W` (an `Equiv` in the transport lemmas below), mapping each labelled edge's
endpoints through `f` and keeping its constraint. -/
def mapVertices (f : V → W) (G : ConstraintGraph V S) : ConstraintGraph W S :=
  ⟨G.edges.map (mapEdge f)⟩

@[simp] theorem underlyingMultiset_mapVertices (f : V → W) (G : ConstraintGraph V S) :
    underlyingMultiset (mapVertices f G) =
      (underlyingMultiset G).map (fun p => (f p.1, f p.2)) := by
  unfold underlyingMultiset mapVertices mapEdge
  rw [Multiset.map_map, Multiset.map_map]
  rfl

/-! ### `adjCount` and regularity are preserved under an `Equiv` transport -/

variable [DecidableEq V] [DecidableEq W]

/-- `count` of a transported pair: along an equivalence `e`, the multiplicity of
`(e a, e b)` in the transported multiset equals the multiplicity of `(a, b)` in
the original (the map `p ↦ (e p.1, e p.2)` is injective). -/
theorem count_underlying_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) (i j : W) :
    Multiset.count (i, j) (underlyingMultiset (mapVertices e G)) =
      Multiset.count (e.symm i, e.symm j) (underlyingMultiset G) := by
  rw [underlyingMultiset_mapVertices]
  have hinj : Function.Injective (fun p : V × V => (e p.1, e p.2)) := by
    intro p q h
    have h1 : e p.1 = e q.1 := congrArg Prod.fst h
    have h2 : e p.2 = e q.2 := congrArg Prod.snd h
    exact Prod.ext (e.injective h1) (e.injective h2)
  have hval : (fun p : V × V => (e p.1, e p.2)) (e.symm i, e.symm j) = (i, j) := by
    simp [e.apply_symm_apply]
  rw [← hval, Multiset.count_map_eq_count' _ _ hinj]

/-- The adjacency count is preserved under an `Equiv` vertex transport:
`adjCount (mapVertices e G) i j = adjCount G (e.symm i) (e.symm j)`. -/
theorem adjCount_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) (i j : W) :
    (mapVertices e G).adjCount i j = G.adjCount (e.symm i) (e.symm j) := by
  unfold adjCount
  rw [count_underlying_mapVertices, count_underlying_mapVertices]

variable [Fintype V] [Fintype W]

/-- The degree (`∑ j, adjCount i j`) is preserved under an `Equiv` transport:
summing over the transported vertex set reindexes to the original. -/
theorem degree_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) (i : W) :
    (∑ j : W, (mapVertices e G).adjCount i j) = ∑ j : V, G.adjCount (e.symm i) j := by
  rw [← Equiv.sum_comp e (fun j => (mapVertices e G).adjCount i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjCount_mapVertices, e.symm_apply_apply]

/-- **Regularity is preserved** under an `Equiv` vertex transport. -/
theorem isRegularWithLoops_mapVertices (e : V ≃ W) {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) : (mapVertices e G).IsRegularWithLoops d := by
  intro i
  rw [degree_mapVertices]
  exact hreg (e.symm i)

/-! ### `cutEdgeCount` and `edgeExpansion` are preserved under an `Equiv` transport -/

omit [DecidableEq W] [Fintype V] [Fintype W] in
/-- Membership in a transported cut: `e v ∈ X ↔ v ∈ X.image e.symm` (the cut
`X ⊆ W` pulls back to `X.image e.symm ⊆ V`). -/
theorem mem_image_symm_iff (e : V ≃ W) (X : Finset W) (v : V) :
    v ∈ X.image e.symm ↔ e v ∈ X := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [e.apply_symm_apply]
  · intro h; exact ⟨e v, h, e.symm_apply_apply v⟩

omit [Fintype V] [Fintype W] in
/-- **`cutEdgeCount` is preserved** under an `Equiv` transport: the crossing-edge
count of a cut `X ⊆ W` of the transported graph equals the count of the pullback
cut `X.image e.symm ⊆ V` of the original graph. -/
theorem cutEdgeCount_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) (X : Finset W) :
    (mapVertices e G).cutEdgeCount X = G.cutEdgeCount (X.image e.symm) := by
  unfold cutEdgeCount
  rw [underlyingMultiset_mapVertices, Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro p _
  simp only [Function.comp, mem_image_symm_iff]

omit [DecidableEq W] [Fintype V] [Fintype W] in
/-- Pulling a cut `X ⊆ W` back along `e.symm` preserves its cardinality. -/
theorem card_image_symm (e : V ≃ W) (X : Finset W) :
    (X.image e.symm).card = X.card :=
  Finset.card_image_of_injective X e.symm.injective

omit [DecidableEq V] [DecidableEq W] in
/-- `Fintype.card` is preserved by an `Equiv` between the two vertex types. -/
theorem card_eq_of_equiv (e : V ≃ W) : Fintype.card V = Fintype.card W :=
  Fintype.card_congr e

/-- The admissible cuts of `U`: nonempty `X ⊆ U` with `2|X| ≤ |U|`, the family over which
`edgeExpansion` takes its infimum. -/
private def cutsOf (U : Type*) [Fintype U] [DecidableEq U] : Finset (Finset U) :=
  (Finset.univ : Finset (Finset U)).filter
    (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card U)

/-- The cut family of `V` is the image of the cut family of `W` under the pullback
`X ↦ X.image e.symm` (a bijection of admissible cuts). -/
theorem cutsOf_eq_image (e : V ≃ W) :
    cutsOf V = (cutsOf W).image (fun X => X.image e.symm) := by
  ext Y
  simp only [cutsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hYne, hYcard⟩
    refine ⟨Y.image e, ⟨?_, ?_⟩, ?_⟩
    · exact hYne.image e
    · rw [Finset.card_image_of_injective Y e.injective, ← card_eq_of_equiv e]
      exact hYcard
    · rw [Finset.image_image]
      simp
  · rintro ⟨X, ⟨hXne, hXcard⟩, rfl⟩
    refine ⟨hXne.image e.symm, ?_⟩
    rw [card_image_symm, card_eq_of_equiv e]
    exact hXcard

omit [Fintype V] in
/-- The `V`-side ratio-`inf'`, reindexed over the image of the `W`-side cut family
via `inf'_image`, equals the `W`-side ratio-`inf'` of the transported graph. -/
theorem inf'_ratio_image (e : V ≃ W) (G : ConstraintGraph V S)
    (hW : (cutsOf W).Nonempty)
    (himg : ((cutsOf W).image (fun X => X.image e.symm)).Nonempty) :
    ((cutsOf W).image (fun X => X.image e.symm)).inf' himg
        (fun Y => (G.cutEdgeCount Y : ℝ) / Y.card)
      = (cutsOf W).inf' hW
          (fun X => ((mapVertices e G).cutEdgeCount X : ℝ) / X.card) := by
  rw [Finset.inf'_image]
  apply Finset.inf'_congr hW rfl
  intro X _
  simp only [Function.comp]
  rw [cutEdgeCount_mapVertices, card_image_symm]

/-- **`edgeExpansion` is preserved** under an `Equiv` vertex transport.  The cut
families correspond bijectively (`cutsOf_eq_image`) and the ratio
`cutEdgeCount/|X|` is preserved cut-for-cut (`cutEdgeCount_mapVertices`,
`card_image_symm`), so the two `inf'`s agree. -/
theorem edgeExpansion_mapVertices (e : V ≃ W) (G : ConstraintGraph V S) :
    (mapVertices e G).edgeExpansion = G.edgeExpansion := by
  have hcuts : cutsOf V = (cutsOf W).image (fun X => X.image e.symm) :=
    cutsOf_eq_image e
  -- The `cuts` let-binders in the two `edgeExpansion`s are `cutsOf W` / `cutsOf V`.
  show (if h : (cutsOf W).Nonempty then
          (cutsOf W).inf' h
            (fun X => ((mapVertices e G).cutEdgeCount X : ℝ) / X.card)
        else 0)
      = (if h : (cutsOf V).Nonempty then
          (cutsOf V).inf' h (fun X => (G.cutEdgeCount X : ℝ) / X.card)
        else 0)
  by_cases hW : (cutsOf W).Nonempty
  · have himg : ((cutsOf W).image (fun X => X.image e.symm)).Nonempty := hW.image _
    have hV : (cutsOf V).Nonempty := by rw [hcuts]; exact himg
    rw [dite_eq_left hW, dite_eq_left hV]
    -- Transport the V-side `inf'` along `hcuts`, then apply the reindexing lemma.
    rw [← inf'_ratio_image e G hW himg]
    exact Finset.inf'_congr himg hcuts.symm (fun _ _ => rfl)
  · have hV : ¬ (cutsOf V).Nonempty := by
      rw [hcuts]; exact fun h => hW (Finset.Nonempty.of_image h)
    rw [dite_eq_right hW, dite_eq_right hV]

/-! ## Transport onto `Fin (card V)` -/

omit [DecidableEq V] in
/-- Transport a constraint graph on a finite vertex type `V` onto
`Fin (Fintype.card V)` along the canonical `Fintype.equivFin`.  Regularity and
edge expansion are preserved (`isRegularWithLoops_toFin`, `edgeExpansion_toFin`). -/
noncomputable def toFin (G : ConstraintGraph V S) :
    ConstraintGraph (Fin (Fintype.card V)) S :=
  mapVertices (Fintype.equivFin V) G

/-- Regularity is preserved by `toFin`. -/
theorem isRegularWithLoops_toFin {G : ConstraintGraph V S} {d : ℕ}
    (hreg : G.IsRegularWithLoops d) :
    (toFin G).IsRegularWithLoops d :=
  isRegularWithLoops_mapVertices (Fintype.equivFin V) hreg

/-- Edge expansion is preserved by `toFin`. -/
theorem edgeExpansion_toFin (G : ConstraintGraph V S) :
    (toFin G).edgeExpansion = G.edgeExpansion :=
  edgeExpansion_mapVertices (Fintype.equivFin V) G

end ConstraintGraph

/-! ## The RVW family transported onto `Fin (card)`, and the relaxed supply -/

open ZigZag.ConstraintGraph

variable {D : ℕ}

/-- **The RVW member `Gfam H t`, converted and transported onto `Fin (card)`.**
For each RVW index `t`, this is a `2(D²)`-regular constraint graph on
`Fin (Fintype.card (Vtype D t)) = Fin ((D⁴)^{t+1})`. -/
noncomputable def rvwGraphFin (H : RotationGraph (Fin ((D * D) * (D * D))) D) (t : ℕ) :
    ConstraintGraph (Fin (Fintype.card (Vtype D t))) Unit :=
  ConstraintGraph.toFin (toConstraintGraph (Gfam H t))

/-- Every transported RVW member is `2(D²)`-regular (from `isRegular_toConstraintGraph` and
`isRegularWithLoops_toFin`). -/
theorem rvwGraphFin_regular (H : RotationGraph (Fin ((D * D) * (D * D))) D) (t : ℕ) :
    (rvwGraphFin H t).IsRegularWithLoops (2 * (D * D)) :=
  ConstraintGraph.isRegularWithLoops_toFin (isRegular_toConstraintGraph (Gfam H t))

/-- **The edge-expansion bound transported onto `Fin (card)`.**  For `D ≥ 2`, given
the per-member connectivity (`hirr`) and Perron-sign (`hsign`) inputs of the Dinur
conversion, the transported RVW member has edge expansion at least the uniform
positive constant `(D²)·(3/5)` and is strictly positive.  This is
`edgeExpansion_Gfam_ge` pushed through the edge-expansion-preserving `toFin`. -/
theorem rvwGraphFin_expansion_ge (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5) (t : ℕ)
    (hirr : (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (i₀ : Vtype D t) (c : ℝ),
      ((toConstraintGraph (Gfam H t)).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Vtype D t))
        = c • indicatorVec (Finset.univ : Finset (Vtype D t)) → 0 ≤ c) :
    ((D * D : ℕ) : ℝ) * (3 / 5) ≤ (rvwGraphFin H t).edgeExpansion ∧
      0 < (rvwGraphFin H t).edgeExpansion := by
  unfold rvwGraphFin
  rw [ConstraintGraph.edgeExpansion_toFin]
  exact edgeExpansion_Gfam_ge hD H hH t hirr hsign

/-- **Sign-free edge-expansion bound transported onto `Fin (card)`.**  Same as
`rvwGraphFin_expansion_ge` but without the Perron-sign hypothesis, using the
sign-free conversion `edgeExpansion_ge_of_connected_signfree`: for `D ≥ 2`, the per-member
connectivity (`hirr`) alone yields edge expansion `≥ (D²)·(3/5) > 0`. -/
theorem rvwGraphFin_expansion_ge_signfree (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5) (t : ℕ)
    (hirr : (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible) :
    ((D * D : ℕ) : ℝ) * (3 / 5) ≤ (rvwGraphFin H t).edgeExpansion ∧
      0 < (rvwGraphFin H t).edgeExpansion := by
  unfold rvwGraphFin
  rw [ConstraintGraph.edgeExpansion_toFin]
  have : Nonempty (Vtype D t) := nonempty_Vtype hD t
  have hDpos : 0 < D * D := Nat.mul_pos (by omega) (by omega)
  have hV2 : 2 ≤ Fintype.card (Vtype D t) := two_le_card_Vtype hD t
  have hlam2 : lambda2 (Gfam H t) ≤ 2 / 5 := lambda2_Gfam_le (by omega) H hH t
  have hlam : lambda2 (Gfam H t) < 1 := by linarith
  obtain ⟨hb, hp⟩ :=
    edgeExpansion_ge_of_connected_signfree hDpos (Gfam H t) hV2 hirr hlam
  refine ⟨le_trans ?_ hb, hp⟩
  have hmono : ((D * D : ℕ) : ℝ) * (3 / 5) ≤ ((D * D : ℕ) : ℝ) * (1 - lambda2 (Gfam H t)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  exact hmono

/-- An edge-expander family indexed by a sequence of vertex counts `sizeAt`.

The sizes are unbounded and at least two, and every member has the same degree
and a positive uniform expansion bound. Unlike `EdgeExpanderSupply`, this
structure does not require a graph at every natural-number size. The RVW
instance uses `sizeAt t = (D⁴)^{t+1}`. -/
structure RelaxedEdgeExpanderSupply (S : Type*) where
  /-- The uniform degree `d₀`. -/
  d : ℕ
  /-- The uniform edge-expansion lower bound `h₀`. -/
  h : ℝ
  /-- Degree positivity. -/
  d_pos : 0 < d
  /-- The expansion bound is positive. -/
  h_pos : 0 < h
  /-- The vertex count of the `t`-th graph. -/
  sizeAt : ℕ → ℕ
  /-- The vertex counts are at least `2` (so `edgeExpansion` can be positive). -/
  two_le_sizeAt : ∀ t, 2 ≤ sizeAt t
  /-- The vertex counts grow without bound (the family is infinite). -/
  sizeAt_unbounded : ∀ N, ∃ t, N ≤ sizeAt t
  /-- For each step `t`, a graph on `Fin (sizeAt t)`. -/
  graph : ∀ t, ConstraintGraph (Fin (sizeAt t)) S
  /-- Each graph is `d₀`-regular. -/
  regular : ∀ t, (graph t).IsRegularWithLoops d
  /-- Each graph has edge expansion at least `h₀`. -/
  expansion_ge : ∀ t, h ≤ (graph t).edgeExpansion

/-- The RVW family as a `RelaxedEdgeExpanderSupply Unit`.

A base graph `H` of degree `D` with `lambda2 H ≤ 1/5`, together with per-member
connectivity and Perron-sign hypotheses, gives degree `2(D²)` and uniform
edge expansion at least `(D²) · (3/5)`. The vertex counts are `(D⁴)^{t+1}`;
`D ≥ 2` ensures that each count is at least two. -/
noncomputable def rvwRelaxedSupply (hD : 2 ≤ D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D) (hH : lambda2 H ≤ 1 / 5)
    (hirr : ∀ t, (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible)
    (hsign : ∀ (t : ℕ) (i₀ : Vtype D t) (c : ℝ),
      ((toConstraintGraph (Gfam H t)).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ (Vtype D t))
        = c • indicatorVec (Finset.univ : Finset (Vtype D t)) → 0 ≤ c) :
    RelaxedEdgeExpanderSupply Unit where
  d := 2 * (D * D)
  h := ((D * D : ℕ) : ℝ) * (3 / 5)
  d_pos := by
    have : 0 < D * D := Nat.mul_pos (by omega) (by omega)
    omega
  h_pos := by
    have : 0 < D * D := Nat.mul_pos (by omega) (by omega)
    have : (0 : ℝ) < ((D * D : ℕ) : ℝ) := by exact_mod_cast this
    positivity
  sizeAt := fun t => Fintype.card (Vtype D t)
  two_le_sizeAt := two_le_card_Vtype hD
  sizeAt_unbounded := card_Vtype_unbounded hD
  graph := rvwGraphFin H
  regular := rvwGraphFin_regular H
  expansion_ge := fun t =>
    (rvwGraphFin_expansion_ge hD H hH t (hirr t) (hsign t)).1

end Expanders.ZigZag
