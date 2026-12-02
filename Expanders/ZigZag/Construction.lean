import Expanders.ZigZag.Base.Concrete
import Expanders.ZigZag.Base.AffinePlaneConn

/-!
# The RVW expander construction from an affine-plane graph

This file instantiates the Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the zig-zag graph
product, and new constant-degree expanders") construction with the affine-plane graph
`affinePlane F` (spectral bound `lambda2 ≤ 1/√q`, connectivity, and non-bipartiteness),
reindexed to `Fin (q*q)`, as the `(q², q)`-cloud required by `exists_supply_of_cloud`.  This
yields an `EdgeExpanderSupply Unit` (the edge-expander supply of Lemma 2.1 of Dinur, "The PCP
theorem by gap amplification", J. ACM 2007) with no hypotheses.

The cloud construction also requires `SqConnPreserved` after vertex reindexing.
`sqConnPreserved_reindex` transports that property along the vertex equivalence.

Main results:
* `sqConnPreserved_reindex` — `SqConnPreserved` is preserved by vertex `reindex`.
* `exists_edgeExpanderSupply_of_field` — any finite field `F` with `2500 ≤ |F|` yields
  `Nonempty (EdgeExpanderSupply Unit)`.
* `exists_edgeExpanderSupply` — the unconditional statement, instantiated at `F = ZMod 2503`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

/-! ### `SqConnPreserved` is preserved by `reindex` -/

section Reindex

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {D : ℕ}

/-- A `sq`-dart of `reindex e G` corresponds to a `sq`-dart of `G`. -/
lemma dartAdj_sq_reindex_iff (e : V ≃ W) (G : RotationGraph V D) (v w : V) :
    DartAdj (sq (reindex e G)) (e v) (e w) ↔ DartAdj (sq G) v w := by
  rw [dartAdj_sq_iff, dartAdj_sq_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    refine ⟨e.symm u, ?_, ?_⟩
    · rw [← dartAdj_reindex_iff e G v (e.symm u), Equiv.apply_symm_apply]; exact h1
    · rw [← dartAdj_reindex_iff e G (e.symm u) w, Equiv.apply_symm_apply]; exact h2
  · rintro ⟨u, h1, h2⟩
    exact ⟨e u, (dartAdj_reindex_iff e G v u).mpr h1, (dartAdj_reindex_iff e G u w).mpr h2⟩

/-- `sq`-reachability transports forward along `reindex`. -/
lemma dartReaches_sq_reindex_of (e : V ≃ W) (G : RotationGraph V D) {a b : V}
    (h : DartReaches (sq G) a b) : DartReaches (sq (reindex e G)) (e a) (e b) := by
  induction h with
  | single hab => exact Relation.TransGen.single ((dartAdj_sq_reindex_iff e G _ _).mpr hab)
  | tail _ hlast ih => exact Relation.TransGen.tail ih ((dartAdj_sq_reindex_iff e G _ _).mpr hlast)

/-- Adjacency iff with the endpoints pulled back through `e.symm`. -/
lemma dartAdj_reindex_symm_iff (e : V ≃ W) (G : RotationGraph V D) (c d : W) :
    DartAdj (reindex e G) c d ↔ DartAdj G (e.symm c) (e.symm d) := by
  have := dartAdj_reindex_iff e G (e.symm c) (e.symm d)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- Reachability of `reindex e G` pulls back to `G` (the reverse of
`dartReaches_reindex_of`, via `e.symm` on the endpoints). -/
lemma dartReaches_reindex_symm (e : V ≃ W) (G : RotationGraph V D) {c d : W}
    (h : DartReaches (reindex e G) c d) : DartReaches G (e.symm c) (e.symm d) := by
  induction h with
  | single hcd => exact Relation.TransGen.single ((dartAdj_reindex_symm_iff e G _ _).mp hcd)
  | tail _ hlast ih => exact Relation.TransGen.tail ih ((dartAdj_reindex_symm_iff e G _ _).mp hlast)

/-- **`reindex` preserves `SqConnPreserved`.** -/
lemma sqConnPreserved_reindex (e : V ≃ W) (G : RotationGraph V D)
    (h : SqConnPreserved G) : SqConnPreserved (reindex e G) := by
  intro a b hab
  have hG : DartReaches G (e.symm a) (e.symm b) := dartReaches_reindex_symm e G hab
  have hsqG : DartReaches (sq G) (e.symm a) (e.symm b) := h _ _ hG
  have := dartReaches_sq_reindex_of e G hsqG
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

end Reindex

/-! ### The affine plane as the cloud, and the final supply -/

section Final

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The vertex relabelling `F × F ≃ Fin (|F| · |F|)`. -/
noncomputable def apCloudEquiv :
    (F × F) ≃ Fin (Fintype.card F * Fintype.card F) :=
  (Fintype.equivFin (F × F)).trans (finCongr (by rw [Fintype.card_prod]))

/-- **The affine plane as a `(|F|², |F|)`-cloud on `Fin (|F|·|F|)`**: `affinePlane F` with its
vertices relabelled by `apCloudEquiv`, the cloud used in `exists_supply_of_cloud`. -/
noncomputable def affineCloud :
    RotationGraph (Fin (Fintype.card F * Fintype.card F)) (Fintype.card F) :=
  reindex (apCloudEquiv F) (affinePlane (F := F))

/-- **The RVW edge-expander supply from any sufficiently large finite field.**  For a
finite field `F` with `2500 ≤ |F|` (so `1/√|F| ≤ 1/50`), the affine-plane cloud
`affineCloud F` satisfies the hypotheses of `exists_supply_of_cloud`, so an
`EdgeExpanderSupply Unit` exists. -/
theorem exists_edgeExpanderSupply_of_field (hcard : 2500 ≤ Fintype.card F) :
    Nonempty (EdgeExpanderSupply Unit) := by
  have : Nonempty F := Fintype.card_pos_iff.mp (by omega)
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hqpos : 0 < Fintype.card F := by omega
  -- spectral bound of the cloud: `lambda2 ≤ 1/√|F| ≤ 1/50`.
  have hlam : lambda2 (affineCloud F) ≤ 1 / 50 := by
    have hre : lambda2 (affineCloud F) = lambda2 (affinePlane (F := F)) :=
      lambda2_reindex (apCloudEquiv F) (affinePlane (F := F))
    have h1 : lambda2 (affinePlane (F := F)) ≤ 1 / Real.sqrt (Fintype.card F) :=
      lambda2_affinePlane_le (F := F) hqpos
    have h50 : (50 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
      have : Real.sqrt 2500 ≤ Real.sqrt (Fintype.card F) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hcard)
      rwa [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have h2 : 1 / Real.sqrt (Fintype.card F) ≤ 1 / 50 :=
      one_div_le_one_div_of_le (by norm_num) h50
    rw [hre]; linarith
  -- connectivity + non-bipartiteness of the cloud, transported from the affine plane.
  have hirr : (toConstraintGraph (affineCloud F)).adjCountMatrix.IsIrreducible :=
    isIrreducible_reindex (apCloudEquiv F) (affinePlane (F := F)) affinePlane_isIrreducible
  have hsqcp : SqConnPreserved (affineCloud F) :=
    sqConnPreserved_reindex (apCloudEquiv F) (affinePlane (F := F)) affinePlane_sqConnPreserved
  exact exists_supply_of_cloud hq2 (affineCloud F) hlam (by norm_num) (le_refl _) hsqcp hirr

end Final

/-! ### Unconditional existence (field `ZMod 2503`) -/

/-- `2503` is prime, so `ZMod 2503` is a field of size `2503 ≥ 2500`. -/
instance : Fact (Nat.Prime 2503) := ⟨by norm_num⟩

/-- **The RVW → Dinur construction.**  A constant-degree edge-expander supply (Dinur
Lemma 2.1: graphs on every number `n` of vertices, with a uniform positive lower bound on edge
expansion for `n ≥ 2`) exists, with no hypotheses: the explicit affine-plane base graph over
`ZMod 2503` supplies the spectral bound, and the RVW recursion with its spectral bounds,
size-padding, regularization, connectivity, and the conversion of spectral bounds to edge
expansion supplies the rest. -/
theorem exists_edgeExpanderSupply : Nonempty (EdgeExpanderSupply Unit) :=
  exists_edgeExpanderSupply_of_field (ZMod 2503)
    (by have : Fintype.card (ZMod 2503) = 2503 := ZMod.card 2503; omega)

end Expanders.ZigZag
