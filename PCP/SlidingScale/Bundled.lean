import PCP.SlidingScale.LabelCover
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bundled Label-Cover instances

The conjectures of Moshkovitz's column *Sliding Scale Conjectures in PCP* quantify over all
finite Label-Cover instances of a given size, and constrain the sizes.  Following
`UniqueGames.DKKMS.BundledGame`, we bundle the five cardinalities (two vertex counts, the edge
count and two alphabet sizes) into the instance and use `Fin`, which loses nothing since every
finite type is equivalent to a `Fin`.

`BundledProjectionGame` uses `PCP.ProjectionLabelCoverMultigraph` as its underlying instance
rather than the `Finset`-of-pairs form, because the column's Conjecture 2.5 asks for a
*bi-regular* graph and degrees are only meaningful when parallel edges are represented
faithfully.  The degree predicates are `PCP.ProjectionLabelCoverMultigraph.LeftRegular` and
`PCP.ProjectionLabelCoverMultigraph.RightRegular`.

This file also provides:

* `Multigraph.reindexLabels`, transporting an instance along alphabet equivalences, with the
  exact `satFrac` correspondence; this lets a structured alphabet (a vector space, say) be
  presented as a `Fin` alphabet without changing the value;
* `BundledProjectionGame.HasMixing`, the set-vs-set expander mixing property of
  Conjecture 2.5, in the same shape as `PCP.MRTwoQuery.BipartiteMixingBound`;
* `BundledLinearProjectionGame`, the linear-algebraic instances of Conjecture 2.4.
-/

namespace PCP.SlidingScale

noncomputable section

open Finset PCP

/-! ## Transporting an instance along alphabet equivalences -/

namespace Multigraph

variable {A B E LA LA' LB LB' : Type*}

/-- Relabel the two alphabets of a projection Label-Cover multigraph. -/
def reindexLabels (I : ProjectionLabelCoverMultigraph A B E LA LB)
    (eA : LA ≃ LA') (eB : LB ≃ LB') : ProjectionLabelCoverMultigraph A B E LA' LB' where
  left := I.left
  right := I.right
  project := fun e a => (I.project e (eA.symm a)).map eB
  edge_nonempty := I.edge_nonempty

@[simp] theorem reindexLabels_left (I : ProjectionLabelCoverMultigraph A B E LA LB)
    (eA : LA ≃ LA') (eB : LB ≃ LB') : (reindexLabels I eA eB).left = I.left := rfl

@[simp] theorem reindexLabels_right (I : ProjectionLabelCoverMultigraph A B E LA LB)
    (eA : LA ≃ LA') (eB : LB ≃ LB') : (reindexLabels I eA eB).right = I.right := rfl

/-- Transport a labeling along the alphabet equivalences. -/
def reindexLabeling (eA : LA ≃ LA') (eB : LB ≃ LB')
    (L : ProjectionLabelCoverMultigraph.Labeling A B LA LB) :
    ProjectionLabelCoverMultigraph.Labeling A B LA' LB' :=
  (fun a => eA (L.1 a), fun b => eB (L.2 b))

theorem satisfiesEdge_reindexLabels (I : ProjectionLabelCoverMultigraph A B E LA LB)
    (eA : LA ≃ LA') (eB : LB ≃ LB')
    (L : ProjectionLabelCoverMultigraph.Labeling A B LA LB) (e : E) :
    (reindexLabels I eA eB).SatisfiesEdge (reindexLabeling eA eB L) e ↔ I.SatisfiesEdge L e := by
  unfold ProjectionLabelCoverMultigraph.SatisfiesEdge reindexLabels reindexLabeling
  simp only [Equiv.symm_apply_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, hbe⟩
    rw [hb, eB.injective hbe]
  · intro h
    exact ⟨L.2 (I.right e), h, rfl⟩

/-- Relabelling the alphabets does not change the satisfied fraction. -/
theorem satFrac_reindexLabels [Fintype E] [DecidableEq LB] [DecidableEq LB']
    (I : ProjectionLabelCoverMultigraph A B E LA LB) (eA : LA ≃ LA') (eB : LB ≃ LB')
    (L : ProjectionLabelCoverMultigraph.Labeling A B LA LB) :
    (reindexLabels I eA eB).satFrac (reindexLabeling eA eB L) = I.satFrac L := by
  have hset : (Finset.univ : Finset E).filter
        ((reindexLabels I eA eB).SatisfiesEdge (reindexLabeling eA eB L))
      = (Finset.univ : Finset E).filter (I.SatisfiesEdge L) := by
    ext e
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => satisfiesEdge_reindexLabels I eA eB L e
  unfold ProjectionLabelCoverMultigraph.satFrac
  rw [hset]

/-- Relabelling is a bijection on labelings, so `ValueAtMost` transfers. -/
theorem valueAtMost_reindexLabels [Fintype E] [DecidableEq LB] [DecidableEq LB']
    (I : ProjectionLabelCoverMultigraph A B E LA LB) (eA : LA ≃ LA') (eB : LB ≃ LB')
    {ε : ℝ} (h : I.ValueAtMost ε) : (reindexLabels I eA eB).ValueAtMost ε := by
  intro L'
  have hL : reindexLabeling eA eB (fun a => eA.symm (L'.1 a), fun b => eB.symm (L'.2 b)) = L' := by
    ext a <;> simp [reindexLabeling]
  rw [← hL, satFrac_reindexLabels]
  exact h _

theorem completelySatisfiable_reindexLabels (I : ProjectionLabelCoverMultigraph A B E LA LB)
    (eA : LA ≃ LA') (eB : LB ≃ LB') (h : I.CompletelySatisfiable) :
    (reindexLabels I eA eB).CompletelySatisfiable := by
  obtain ⟨L, hL⟩ := h
  exact ⟨reindexLabeling eA eB L, fun e => (satisfiesEdge_reindexLabels I eA eB L e).mpr (hL e)⟩

theorem leftRegular_reindexLabels [Fintype E] [DecidableEq A]
    (I : ProjectionLabelCoverMultigraph A B E LA LB) (eA : LA ≃ LA') (eB : LB ≃ LB')
    {d : ℕ} (h : I.LeftRegular d) : (reindexLabels I eA eB).LeftRegular d := h

theorem rightRegular_reindexLabels [Fintype E] [DecidableEq B]
    (I : ProjectionLabelCoverMultigraph A B E LA LB) (eA : LA ≃ LA') (eB : LB ≃ LB')
    {d : ℕ} (h : I.RightRegular d) : (reindexLabels I eA eB).RightRegular d := h

end Multigraph

/-! ## Bundled instances -/

/--
A finite projection Label-Cover instance with all five cardinalities bundled in.

`nX`, `nY` are the two vertex counts, `nE` the edge count, and `sX`, `sY` the two alphabet
sizes.  Compare `UniqueGames.DKKMS.BundledGame`.
-/
structure BundledProjectionGame where
  /-- number of left vertices -/
  nX : ℕ
  /-- number of right vertices -/
  nY : ℕ
  /-- number of edges -/
  nE : ℕ
  /-- size of `Σ_X` -/
  sX : ℕ
  /-- size of `Σ_Y` -/
  sY : ℕ
  /-- the instance itself -/
  game : ProjectionLabelCoverMultigraph (Fin nX) (Fin nY) (Fin nE) (Fin sX) (Fin sY)

namespace BundledProjectionGame

variable (G : BundledProjectionGame)

/-- A labeling of a bundled instance. -/
abbrev Labeling (G : BundledProjectionGame) :=
  ProjectionLabelCoverMultigraph.Labeling (Fin G.nX) (Fin G.nY) (Fin G.sX) (Fin G.sY)

/-- The instance size: vertices plus edges.  This is the `N` of the column's Table 1. -/
def size : ℕ := G.nX + G.nY + G.nE

/-- The fraction of edges satisfied by a labeling. -/
def satFrac (L : G.Labeling) : ℝ := G.game.satFrac L

/-- The YES side of a gap: some labeling achieves value at least `t`. -/
def Yes (t : ℝ) : Prop := ∃ L : G.Labeling, t ≤ G.satFrac L

/-- The NO side of a gap: no labeling achieves value more than `t`. -/
def No (t : ℝ) : Prop := ∀ L : G.Labeling, G.satFrac L ≤ t

/-- Perfect completeness: some labeling satisfies every edge. -/
def Perfect : Prop := G.game.CompletelySatisfiable

theorem no_iff_valueAtMost (t : ℝ) : G.No t ↔ G.game.ValueAtMost t := Iff.rfl

theorem nE_pos : 0 < G.nE := Fin.pos_iff_nonempty.mpr G.game.edge_nonempty

theorem card_edge_pos : (0 : ℝ) < (Fintype.card (Fin G.nE) : ℝ) := by
  simp only [Fintype.card_fin]
  exact_mod_cast G.nE_pos

theorem yes_one_of_perfect (h : G.Perfect) : G.Yes 1 := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  have hfilter : (Finset.univ : Finset (Fin G.nE)).filter (G.game.SatisfiesEdge L)
      = Finset.univ := Finset.filter_true_of_mem fun e _ => hL e
  unfold satFrac ProjectionLabelCoverMultigraph.satFrac
  rw [hfilter]
  simp only [Finset.card_univ]
  rw [div_self G.card_edge_pos.ne']

theorem satFrac_nonneg (L : G.Labeling) : 0 ≤ G.satFrac L := by
  unfold satFrac ProjectionLabelCoverMultigraph.satFrac
  positivity

theorem satFrac_le_one (L : G.Labeling) : G.satFrac L ≤ 1 := by
  unfold satFrac ProjectionLabelCoverMultigraph.satFrac
  rw [div_le_one G.card_edge_pos]
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin G.nE)) (G.game.SatisfiesEdge L))

/-! ### Structural properties (Conjecture 2.5) -/

/-- Bi-regularity with the stated left and right degrees. -/
def IsBiregular (dX dY : ℕ) : Prop := G.game.LeftRegular dX ∧ G.game.RightRegular dY

/-- The fraction of edges running between `S ⊆ X` and `T ⊆ Y`. -/
def edgeFrac (S : Finset (Fin G.nX)) (T : Finset (Fin G.nY)) : ℝ :=
  (((Finset.univ : Finset (Fin G.nE)).filter
      fun e => G.game.left e ∈ S ∧ G.game.right e ∈ T).card : ℝ) / (G.nE : ℝ)

/-- The set-vs-set expander mixing property, in the shape of
`PCP.MRTwoQuery.BipartiteMixingBound`.  This is the "expander" clause of Conjecture 2.5. -/
def HasMixing (alpha : ℝ) : Prop :=
  ∀ (S : Finset (Fin G.nX)) (T : Finset (Fin G.nY)),
    |G.edgeFrac S T - ((S.card : ℝ) / (G.nX : ℝ)) * ((T.card : ℝ) / (G.nY : ℝ))| ≤
      alpha * Real.sqrt (((S.card : ℝ) / (G.nX : ℝ)) * ((T.card : ℝ) / (G.nY : ℝ)))

end BundledProjectionGame

/-! ## Linear instances (Conjecture 2.4)

Conjecture 2.4 asks for vector spaces over a finite field and affine edge maps.  The field is
therefore part of the bundled instance rather than being encoded by `ZMod p`: a nonzero modulus
need not be prime, so `ZMod p` with only `[NeZero p]` is not a field.
-/

/-- A finite field whose underlying type lives in `Type`, so that it can be a parameter of
`BundledLinearProjectionGame`. -/
structure FiniteFieldSpec where
  /-- The underlying field type. -/
  carrier : Type
  /-- Its field operations. -/
  field : Field carrier
  /-- The field is finite. -/
  fintype : Fintype carrier
  /-- Decidable equality on the field. -/
  decEq : DecidableEq carrier

namespace FiniteFieldSpec

instance (K : FiniteFieldSpec) : Field K.carrier := K.field
instance (K : FiniteFieldSpec) : Fintype K.carrier := K.fintype
instance (K : FiniteFieldSpec) : DecidableEq K.carrier := K.decEq

end FiniteFieldSpec

/--
A projection Label-Cover instance whose alphabets are vector spaces `F^kX`, `F^kY` over a finite
field `F` and whose per-edge projections `f_e` are total affine maps.

The affine offset is part of the column's definition (Conjecture 2.4): dropping it would exclude
the instances to which the Hadamard composition applies.
-/
structure BundledLinearProjectionGame (K : FiniteFieldSpec) where
  /-- number of left vertices -/
  nX : ℕ
  /-- number of right vertices -/
  nY : ℕ
  /-- number of edges -/
  nE : ℕ
  /-- dimension of `Σ_X` -/
  kX : ℕ
  /-- dimension of `Σ_Y` -/
  kY : ℕ
  /-- the instance itself -/
  game : ProjectionLabelCoverMultigraph (Fin nX) (Fin nY) (Fin nE)
    (Fin kX → K.carrier) (Fin kY → K.carrier)
  /-- the linear projection `f_e` on each edge -/
  proj : Fin nE → ((Fin kX → K.carrier) →ₗ[K.carrier] (Fin kY → K.carrier))
  /-- the affine offset of `f_e` on each edge -/
  offset : Fin nE → (Fin kY → K.carrier)
  /-- on every edge `e`, the projection is the affine map `a ↦ proj e a + offset e` -/
  project_eq : ∀ (e : Fin nE) (a : Fin kX → K.carrier),
    game.project e a = some (proj e a + offset e)

namespace BundledLinearProjectionGame

variable {K : FiniteFieldSpec} (G : BundledLinearProjectionGame K)

/-- A labeling of a bundled linear instance. -/
abbrev Labeling (G : BundledLinearProjectionGame K) :=
  ProjectionLabelCoverMultigraph.Labeling (Fin G.nX) (Fin G.nY)
    (Fin G.kX → K.carrier) (Fin G.kY → K.carrier)

/-- The instance size: vertices plus edges. -/
def size : ℕ := G.nX + G.nY + G.nE

/-- Size of the left alphabet, `|F| ^ kX`. -/
def leftAlphabetSize : ℕ := Fintype.card (Fin G.kX → K.carrier)

/-- Size of the right alphabet, `|F| ^ kY`. -/
def rightAlphabetSize : ℕ := Fintype.card (Fin G.kY → K.carrier)

theorem card_leftAlphabet : Fintype.card (Fin G.kX → K.carrier) = G.leftAlphabetSize := rfl

theorem card_rightAlphabet : Fintype.card (Fin G.kY → K.carrier) = G.rightAlphabetSize := rfl

/-- The fraction of edges satisfied by a labeling. -/
def satFrac (L : G.Labeling) : ℝ := G.game.satFrac L

/-- The YES side of a gap: some labeling satisfies at least a `t` fraction of the edges (in
the imperfect-completeness gap of Conjecture 2.4, `t = 1 - δ`). -/
def Yes (t : ℝ) : Prop := ∃ L : G.Labeling, t ≤ G.satFrac L

/-- The NO side of a gap: no labeling satisfies more than a `t` fraction of the edges. -/
def No (t : ℝ) : Prop := ∀ L : G.Labeling, G.satFrac L ≤ t

/-- Bi-regularity. -/
def IsBiregular (dX dY : ℕ) : Prop := G.game.LeftRegular dX ∧ G.game.RightRegular dY

/-- Presenting a linear instance with `Fin`-alphabets, by any choice of coordinatizations.

The satisfied fractions correspond exactly (`satFrac_toBundled`), so no information about the
gap is lost by forgetting the linear structure. -/
def toBundled (eX : (Fin G.kX → K.carrier) ≃ Fin G.leftAlphabetSize)
    (eY : (Fin G.kY → K.carrier) ≃ Fin G.rightAlphabetSize) : BundledProjectionGame where
  nX := G.nX
  nY := G.nY
  nE := G.nE
  sX := G.leftAlphabetSize
  sY := G.rightAlphabetSize
  game := Multigraph.reindexLabels G.game eX eY

theorem satFrac_toBundled (eX : (Fin G.kX → K.carrier) ≃ Fin G.leftAlphabetSize)
    (eY : (Fin G.kY → K.carrier) ≃ Fin G.rightAlphabetSize) (L : G.Labeling) :
    (G.toBundled eX eY).satFrac (Multigraph.reindexLabeling eX eY L) = G.satFrac L :=
  Multigraph.satFrac_reindexLabels _ _ _ _

theorem no_toBundled (eX : (Fin G.kX → K.carrier) ≃ Fin G.leftAlphabetSize)
    (eY : (Fin G.kY → K.carrier) ≃ Fin G.rightAlphabetSize) {t : ℝ} (h : G.No t) :
    (G.toBundled eX eY).No t :=
  Multigraph.valueAtMost_reindexLabels _ _ _ h

@[simp] theorem size_toBundled (eX : (Fin G.kX → K.carrier) ≃ Fin G.leftAlphabetSize)
    (eY : (Fin G.kY → K.carrier) ≃ Fin G.rightAlphabetSize) :
    (G.toBundled eX eY).size = G.size := rfl

end BundledLinearProjectionGame

end

end PCP.SlidingScale
