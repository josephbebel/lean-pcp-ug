import PCP.SlidingScale.Basic
import PCP.EncodedLabelCover.Projection
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Definition 1 of the column: Label-Cover

Definition 1 of Moshkovitz's column *Sliding Scale Conjectures in PCP*:

> The input is a bipartite graph `G = (X, Y, E)`, alphabets `Σ_X, Σ_Y`, functions
> `{f_e : Σ_X → Σ_Y}_{e ∈ E}` and sets `{V_x ⊆ Σ_X}_{x ∈ X}`.  We say that assignments
> `A : X → Σ_X`, `B : Y → Σ_Y` satisfy an edge `e = (x,y) ∈ E` if `A(x) ∈ V_x` and
> `f_e(A(x)) = B(y)`.  The goal is to find assignments to the vertices that satisfy as many
> edges as possible.

`SurveyLabelCover` below is that definition transcribed literally, with the `f_e` and the
`V_x` as separate fields.

The projection Label-Cover `PCP.ProjectionLabelCover` combines the two into a single partial
projection `project : A × B → LabelA → Option LabelB`, with "undefined" playing the role of
"`a ∉ V_x`".  Definition 1 corresponds to the partial projections whose domain of definition
depends only on the left endpoint (`ProjectionToSurvey.VertexLocal`).  `toProjection` maps a
Definition-1 instance to such a projection (`ProjectionToSurvey.ofSurvey`), and
`ProjectionToSurvey.toSurvey` maps a vertex-local projection back; both preserve the satisfied
fraction exactly (`satFrac_toProjection`, `ProjectionToSurvey.satFrac_toSurvey`), so statements
may be read in whichever presentation is convenient.
-/

namespace PCP.SlidingScale

noncomputable section

open Finset

variable {X Y LX LY : Type*}

/--
**Definition 1 (Label-Cover).**  A bipartite graph with per-edge projection functions
`f` and per-left-vertex admissible sets `V`.
-/
structure SurveyLabelCover (X Y LX LY : Type*) where
  /-- The edge set of the bipartite graph `G = (X, Y, E)`. -/
  edges : Finset (X × Y)
  /-- The projection `f_e : Σ_X → Σ_Y` attached to each edge. -/
  f : X × Y → LX → LY
  /-- The admissible set `V_x ⊆ Σ_X` attached to each left vertex. -/
  V : X → Finset LX
  /-- Label-Cover instances are required to have at least one edge, so that the satisfied
  fraction is a well-defined average. -/
  edges_nonempty : edges.Nonempty

namespace SurveyLabelCover

/-- A pair of assignments `A : X → Σ_X`, `B : Y → Σ_Y`. -/
abbrev Labeling (X Y LX LY : Type*) := (X → LX) × (Y → LY)

variable (I : SurveyLabelCover X Y LX LY)

/-- The column's satisfaction condition: `A(x) ∈ V_x` **and** `f_e(A(x)) = B(y)`. -/
def SatisfiesEdge (L : Labeling X Y LX LY) (e : X × Y) : Prop :=
  L.1 e.1 ∈ I.V e.1 ∧ I.f e (L.1 e.1) = L.2 e.2

instance [DecidableEq LX] [DecidableEq LY] (L : Labeling X Y LX LY) (e : X × Y) :
    Decidable (I.SatisfiesEdge L e) := by
  unfold SatisfiesEdge; infer_instance

/-- The fraction of edges satisfied by a labeling. -/
def satFrac [DecidableEq LX] [DecidableEq LY] (L : Labeling X Y LX LY) : ℝ :=
  ((I.edges.filter (I.SatisfiesEdge L)).card : ℝ) / (I.edges.card : ℝ)

/-- Every edge can be satisfied simultaneously. -/
def CompletelySatisfiable : Prop :=
  ∃ L : Labeling X Y LX LY, ∀ e ∈ I.edges, I.SatisfiesEdge L e

/-- No labeling satisfies more than an `ε` fraction of the edges. -/
def ValueAtMost [DecidableEq LX] [DecidableEq LY] (ε : ℝ) : Prop :=
  ∀ L : Labeling X Y LX LY, I.satFrac L ≤ ε

/-! ### Basic bounds on `satFrac` -/

theorem edges_card_pos : 0 < I.edges.card :=
  Finset.card_pos.mpr I.edges_nonempty

theorem satFrac_nonneg [DecidableEq LX] [DecidableEq LY] (L : Labeling X Y LX LY) :
    0 ≤ I.satFrac L := by
  unfold satFrac
  positivity

theorem satFrac_le_one [DecidableEq LX] [DecidableEq LY] (L : Labeling X Y LX LY) :
    I.satFrac L ≤ 1 := by
  unfold satFrac
  rw [div_le_one (by exact_mod_cast I.edges_card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

theorem satFrac_eq_one_of_forall [DecidableEq LX] [DecidableEq LY] {L : Labeling X Y LX LY}
    (h : ∀ e ∈ I.edges, I.SatisfiesEdge L e) : I.satFrac L = 1 := by
  have hfilter : I.edges.filter (I.SatisfiesEdge L) = I.edges :=
    Finset.filter_true_of_mem h
  unfold satFrac
  rw [hfilter]
  exact div_self (by exact_mod_cast I.edges_card_pos.ne')

/-! ## Translation to the partial-projection presentation `PCP.ProjectionLabelCover` -/

open PCP

/-- The partial projection encoding `V_x` as "undefined outside `V_x`". -/
def toProjection [DecidableEq LX] : ProjectionLabelCover X Y LX LY where
  edges := I.edges
  project := fun e a => if a ∈ I.V e.1 then some (I.f e a) else none
  edges_nonempty := I.edges_nonempty

@[simp] theorem toProjection_edges [DecidableEq LX] : (I.toProjection).edges = I.edges := rfl

/-- The two satisfaction predicates agree edge by edge. -/
theorem satisfiesEdge_toProjection [DecidableEq LX] (L : Labeling X Y LX LY) (e : X × Y) :
    (I.toProjection).SatisfiesEdge L e ↔ I.SatisfiesEdge L e := by
  unfold ProjectionLabelCover.SatisfiesEdge SatisfiesEdge toProjection
  by_cases hmem : L.1 e.1 ∈ I.V e.1
  · simp [hmem]
  · simp [hmem]

/-- Hence the satisfied fractions agree. -/
theorem satFrac_toProjection [DecidableEq LX] [DecidableEq LY] (L : Labeling X Y LX LY) :
    (I.toProjection).satFrac L = I.satFrac L := by
  have hset : (I.toProjection).edges.filter ((I.toProjection).SatisfiesEdge L)
      = I.edges.filter (I.SatisfiesEdge L) := by
    ext e
    simp only [Finset.mem_filter, toProjection_edges]
    exact and_congr_right fun _ => I.satisfiesEdge_toProjection L e
  unfold ProjectionLabelCover.satFrac satFrac
  rw [hset, toProjection_edges]

theorem completelySatisfiable_toProjection [DecidableEq LX] :
    (I.toProjection).CompletelySatisfiable ↔ I.CompletelySatisfiable := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun e he => (I.satisfiesEdge_toProjection L e).mp (hL e he)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun e he => (I.satisfiesEdge_toProjection L e).mpr (hL e he)⟩

theorem valueAtMost_toProjection [DecidableEq LX] [DecidableEq LY] (ε : ℝ) :
    (I.toProjection).ValueAtMost ε ↔ I.ValueAtMost ε := by
  unfold ProjectionLabelCover.ValueAtMost ValueAtMost
  exact forall_congr' fun L => by rw [I.satFrac_toProjection L]

end SurveyLabelCover

/-! ## The reverse translation

A partial projection is defined per edge, while `V_x` in Definition 1 is per left vertex, so a
general partial projection is a Definition-1 instance only after refining the left vertex set
to the edge set.  The translation below handles the instances whose partiality is already
vertex-local: `project e a` is defined exactly when `a ∈ W e.1` (`VertexLocal`).
-/

namespace ProjectionToSurvey

open PCP

variable [DecidableEq LX] [DecidableEq LY]

/-- A partial projection instance whose domain of definition depends only on the left
endpoint, as Definition 1 requires. -/
structure VertexLocal (J : ProjectionLabelCover X Y LX LY) where
  /-- The admissible set at each left vertex. -/
  W : X → Finset LX
  /-- The value taken by the projection where it is defined. -/
  g : X × Y → LX → LY
  /-- `project` is defined exactly on `W` and agrees with `g` there. -/
  project_eq : ∀ (e : X × Y) (a : LX),
    J.project e a = if a ∈ W e.1 then some (g e a) else none

variable {J : ProjectionLabelCover X Y LX LY}

/-- The Definition-1 instance underlying a vertex-local partial projection. -/
def toSurvey (H : VertexLocal J) : SurveyLabelCover X Y LX LY where
  edges := J.edges
  f := H.g
  V := H.W
  edges_nonempty := J.edges_nonempty

omit [DecidableEq LY] in
@[simp] theorem toSurvey_edges (H : VertexLocal J) : (toSurvey H).edges = J.edges := rfl

omit [DecidableEq LY] in
theorem satisfiesEdge_toSurvey (H : VertexLocal J) (L : SurveyLabelCover.Labeling X Y LX LY)
    (e : X × Y) : (toSurvey H).SatisfiesEdge L e ↔ J.SatisfiesEdge L e := by
  unfold SurveyLabelCover.SatisfiesEdge ProjectionLabelCover.SatisfiesEdge toSurvey
  rw [H.project_eq e (L.1 e.1)]
  by_cases hmem : L.1 e.1 ∈ H.W e.1
  · simp [hmem]
  · simp [hmem]

/-- The reverse translation also preserves the satisfied fraction exactly. -/
theorem satFrac_toSurvey (H : VertexLocal J) (L : SurveyLabelCover.Labeling X Y LX LY) :
    (toSurvey H).satFrac L = J.satFrac L := by
  have hset : (toSurvey H).edges.filter ((toSurvey H).SatisfiesEdge L)
      = J.edges.filter (J.SatisfiesEdge L) := by
    ext e
    simp only [Finset.mem_filter, toSurvey_edges]
    exact and_congr_right fun _ => satisfiesEdge_toSurvey H L e
  unfold SurveyLabelCover.satFrac ProjectionLabelCover.satFrac
  rw [hset, toSurvey_edges]

/-- Every Definition-1 instance is vertex-local when viewed through `toProjection`. -/
def ofSurvey (I : SurveyLabelCover X Y LX LY) : VertexLocal I.toProjection where
  W := I.V
  g := I.f
  project_eq := fun _ _ => rfl

end ProjectionToSurvey

end

end PCP.SlidingScale
