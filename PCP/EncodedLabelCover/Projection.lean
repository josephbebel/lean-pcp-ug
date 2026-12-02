import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Projection Label-Cover instances

Finite Label-Cover instances in the two-query projection-test form: each edge carries a
partial projection from the left alphabet to the right alphabet. Both a `Finset`-of-edges
version and a multigraph version with an explicit edge type are given.
-/

namespace PCP
section

noncomputable section

/--
A finite Label-Cover instance with partial projection constraints: a nonempty finite set of
edges `(a, b)`, and on each edge a partial map `project e : LabelA → Option LabelB` giving the
right label forced by a left label (`none` rejects that left label).

Finiteness and decidable equality are required only by the quantitative definitions below.
-/
structure ProjectionLabelCover (A B LabelA LabelB : Type*) where
  edges : Finset (A × B)
  project : A × B → LabelA → Option LabelB
  edges_nonempty : edges.Nonempty

namespace ProjectionLabelCover

variable {A B LabelA LabelB : Type*}

/-- A labeling of both sides of a Label-Cover instance. -/
abbrev Labeling (A B LabelA LabelB : Type*) :=
  (A → LabelA) × (B → LabelB)

/-- An edge is satisfied when the partial projection is defined and returns the right label. -/
def SatisfiesEdge (I : ProjectionLabelCover A B LabelA LabelB)
    (L : Labeling A B LabelA LabelB) (e : A × B) : Prop :=
  I.project e (L.1 e.1) = some (L.2 e.2)

instance [DecidableEq LabelB] (I : ProjectionLabelCover A B LabelA LabelB)
    (L : Labeling A B LabelA LabelB) (e : A × B) :
    Decidable (I.SatisfiesEdge L e) := by
  unfold SatisfiesEdge
  infer_instance

/-- Fraction of edges satisfied by a labeling. -/
def satFrac [DecidableEq LabelB]
    (I : ProjectionLabelCover A B LabelA LabelB) (L : Labeling A B LabelA LabelB) : ℝ :=
  ((I.edges.filter (I.SatisfiesEdge L)).card : ℝ) / (I.edges.card : ℝ)

/-- Complete satisfiability of a Label-Cover instance. -/
def CompletelySatisfiable (I : ProjectionLabelCover A B LabelA LabelB) : Prop :=
  ∃ L : Labeling A B LabelA LabelB, ∀ e ∈ I.edges, I.SatisfiesEdge L e

/-- Soundness form: every labeling satisfies at most an `ε` fraction of edges. -/
def ValueAtMost [DecidableEq LabelB]
    (I : ProjectionLabelCover A B LabelA LabelB) (ε : ℝ) : Prop :=
  ∀ L : Labeling A B LabelA LabelB, I.satFrac L ≤ ε

/-- Number of vertices in the two sides. -/
def vertexSize [Fintype A] [Fintype B] (_I : ProjectionLabelCover A B LabelA LabelB) : ℕ :=
  Fintype.card A + Fintype.card B

/-- Size of the left alphabet. -/
def leftAlphabetSize [Fintype LabelA] (_I : ProjectionLabelCover A B LabelA LabelB) : ℕ :=
  Fintype.card LabelA

/-- Size of the right alphabet. -/
def rightAlphabetSize [Fintype LabelB] (_I : ProjectionLabelCover A B LabelA LabelB) : ℕ :=
  Fintype.card LabelB

end ProjectionLabelCover

/--
A finite bipartite projection Label-Cover multigraph.

Unlike `ProjectionLabelCover`, the edges form an explicit type `Edge`, so parallel
edges and edge-dependent projections are represented faithfully.
-/
structure ProjectionLabelCoverMultigraph
    (A B Edge LabelA LabelB : Type*) where
  left : Edge → A
  right : Edge → B
  project : Edge → LabelA → Option LabelB
  edge_nonempty : Nonempty Edge

namespace ProjectionLabelCoverMultigraph

variable {A B Edge LabelA LabelB : Type*}

/-- A labeling of both sides of a multigraph Label-Cover instance. -/
abbrev Labeling (A B LabelA LabelB : Type*) :=
  (A → LabelA) × (B → LabelB)

/-- An edge is satisfied when its partial projection is defined and returns the right label. -/
def SatisfiesEdge (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB)
    (L : Labeling A B LabelA LabelB) (e : Edge) : Prop :=
  I.project e (L.1 (I.left e)) = some (L.2 (I.right e))

instance [DecidableEq LabelB] (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB)
    (L : Labeling A B LabelA LabelB) (e : Edge) :
    Decidable (I.SatisfiesEdge L e) := by
  unfold SatisfiesEdge
  infer_instance

/-- Fraction of multigraph edges satisfied by a labeling. -/
def satFrac [Fintype Edge] [DecidableEq LabelB]
    (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB)
    (L : Labeling A B LabelA LabelB) : ℝ :=
  (((Finset.univ : Finset Edge).filter (I.SatisfiesEdge L)).card : ℝ) /
    (Fintype.card Edge : ℝ)

/-- Complete satisfiability of a multigraph Label-Cover instance. -/
def CompletelySatisfiable
    (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) : Prop :=
  ∃ L : Labeling A B LabelA LabelB, ∀ e : Edge, I.SatisfiesEdge L e

/-- Soundness form: every labeling satisfies at most an `ε` fraction of edges. -/
def ValueAtMost [Fintype Edge] [DecidableEq LabelB]
    (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) (ε : ℝ) : Prop :=
  ∀ L : Labeling A B LabelA LabelB, I.satFrac L ≤ ε

/-- Number of vertices in the two sides. -/
def vertexSize [Fintype A] [Fintype B]
    (_I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) : ℕ :=
  Fintype.card A + Fintype.card B

/-- Size of the left alphabet. -/
def leftAlphabetSize [Fintype LabelA]
    (_I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) : ℕ :=
  Fintype.card LabelA

/-- Size of the right alphabet. -/
def rightAlphabetSize [Fintype LabelB]
    (_I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) : ℕ :=
  Fintype.card LabelB

/-- Left-regularity: every left vertex is the left endpoint of exactly `degree` edges. -/
def LeftRegular [Fintype Edge] [DecidableEq A]
    (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) (degree : ℕ) : Prop :=
  ∀ a : A, Fintype.card {e : Edge // I.left e = a} = degree

/-- Right-regularity: every right vertex is the right endpoint of exactly `degree` edges. -/
def RightRegular [Fintype Edge] [DecidableEq B]
    (I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB) (degree : ℕ) : Prop :=
  ∀ b : B, Fintype.card {e : Edge // I.right e = b} = degree

/--
A completely satisfiable instance does not have value at most `ε` for any `ε < 1`: a labeling
satisfying every edge has `satFrac = 1`.
-/
theorem not_valueAtMost_of_completelySatisfiable [Fintype Edge] [DecidableEq LabelB]
    {I : ProjectionLabelCoverMultigraph A B Edge LabelA LabelB}
    (hcomplete : I.CompletelySatisfiable) {ε : ℝ} (hε : ε < 1) :
    ¬ I.ValueAtMost ε := by
  obtain ⟨L, hL⟩ := hcomplete
  intro hsound
  have hfilter : (Finset.univ : Finset Edge).filter (I.SatisfiesEdge L) = Finset.univ :=
    Finset.filter_true_of_mem (fun e _ => hL e)
  have hfrac : I.satFrac L = 1 := by
    unfold satFrac
    rw [hfilter, Finset.card_univ]
    exact div_self (by exact_mod_cast (Fintype.card_pos_iff.mpr I.edge_nonempty).ne')
  have hle := hsound L
  rw [hfrac] at hle
  exact not_le_of_gt hε hle

end ProjectionLabelCoverMultigraph

end

end
end PCP
