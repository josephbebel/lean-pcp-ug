import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Label Cover and Unique Games

This file defines the Label Cover problem and its special cases: d-to-1 games and Unique Games.

## Main definitions

* `Games.LabelCover`: a Label Cover instance G = (A, B, E, Π, Σ_A, Σ_B) consisting of a
  bipartite graph (A, B, E), two label sets Σ_A and Σ_B, and edge constraints Π.
* `Games.LabelCover.Assignment`: an assignment of labels to vertices.
* `Games.LabelCover.satisfies`: whether an assignment satisfies a given edge constraint.
* `Games.LabelCover.value`: the fraction of constraints satisfied by an assignment.
* `Games.LabelCover.optValue`: the supremum of `value` over all assignments.
* `Games.LabelCover.IsDTo1Constraint`: a constraint is d-to-1 if it is the graph of a map
  Σ_A → Σ_B all of whose fibres have size d.
* `Games.LabelCover.IsDTo1`: a Label Cover instance all of whose constraints are d-to-1.
* `Games.LabelCover.IsUniqueGame`: a 1-to-1 instance (Unique Game).

## Two-prover game view

The Label Cover problem is equivalent to a two-prover one-round game where:
- a verifier picks an edge (u,v) uniformly at random,
- asks question u to prover 1 and question v to prover 2,
- accepts iff (answer₁, answer₂) ∈ π_{uv}.

The maximum acceptance probability equals the maximum fraction of satisfiable constraints.
-/

namespace Games
open Finset BigOperators

/-!
## Label Cover Instance

A Label Cover instance G = (A, B, E, Π, Σ_A, Σ_B) is given by:
- A bipartite graph (A, B, E)
- Two sets of colors/labels Σ_A and Σ_B
- Edge constraints Π = {π_{uv}}_{uv ∈ E} where each π_{uv} ⊆ Σ_A × Σ_B
-/

/-- A Label Cover instance with vertex sets A and B, and label sets LA and LB.
    Here LA corresponds to Σ_A (labels for A-vertices) and LB to Σ_B (labels for B-vertices). -/
structure LabelCover (A B LA LB : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype LA] [Fintype LB]
    [DecidableEq LA] [DecidableEq LB] where
  /-- The set of edges in the bipartite graph -/
  edges : Finset (A × B)
  /-- The constraint for each edge: a subset of LA × LB -/
  constraint : A × B → Finset (LA × LB)
  /-- Edges must be nonempty for well-defined value -/
  edges_nonempty : edges.Nonempty

namespace LabelCover

variable {A B LA LB : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype LA] [Fintype LB]
    [DecidableEq LA] [DecidableEq LB]

/-- An assignment assigns labels to vertices: labelA for A-vertices, labelB for B-vertices. -/
structure Assignment (G : LabelCover A B LA LB) where
  /-- Label assignment for A vertices -/
  labelA : A → LA
  /-- Label assignment for B vertices -/
  labelB : B → LB

/-- An assignment satisfies edge (u, v) if (labelA(u), labelB(v)) ∈ π_{uv}. -/
def satisfies (G : LabelCover A B LA LB) (c : Assignment G) (e : A × B) : Prop :=
  (c.labelA e.1, c.labelB e.2) ∈ G.constraint e

instance (G : LabelCover A B LA LB) (c : Assignment G) (e : A × B) :
    Decidable (G.satisfies c e) :=
  Finset.decidableMem _ _

/-- The number of constraints satisfied by an assignment. -/
noncomputable def numSatisfied (G : LabelCover A B LA LB) (c : Assignment G) : ℕ :=
  (G.edges.filter fun e => G.satisfies c e).card

/-- The fraction of constraints satisfied by an assignment (the value). -/
noncomputable def value (G : LabelCover A B LA LB) (c : Assignment G) : ℝ :=
  (G.numSatisfied c : ℝ) / (G.edges.card : ℝ)

/-- The optimal value: the maximum fraction of satisfiable constraints.
    This is the supremum of values over all assignments. Since values are in [0,1],
    the supremum exists as a real number. -/
noncomputable def optValue (G : LabelCover A B LA LB) : ℝ :=
  iSup (fun c : Assignment G => G.value c)

/-- An instance is satisfiable if there exists an assignment satisfying all constraints. -/
def IsSatisfiable (G : LabelCover A B LA LB) : Prop :=
  ∃ c : Assignment G, ∀ e ∈ G.edges, G.satisfies c e

/-- The value of an assignment is nonnegative. -/
lemma value_nonneg (G : LabelCover A B LA LB) (c : Assignment G) : 0 ≤ G.value c := by
  unfold value
  apply div_nonneg <;> simp

/-- The value of an assignment is at most 1. -/
lemma value_le_one (G : LabelCover A B LA LB) (c : Assignment G) : G.value c ≤ 1 := by
  unfold value numSatisfied
  have h : (filter (fun e => satisfies G c e) G.edges).card ≤ G.edges.card :=
    card_filter_le _ _
  have hpos : (0 : ℝ) < G.edges.card := by
    have hpos_nat : 0 < G.edges.card := Finset.card_pos.mpr G.edges_nonempty
    exact_mod_cast hpos_nat
  rw [div_le_one hpos]
  exact_mod_cast h

/-!
## d-to-1 Constraints and Games

A constraint π_{uv} is d-to-1 if there exists a partition S₁, ..., S_r of Σ_A into sets of
size d and an ordering b₁, ..., b_r of Σ_B such that π_{uv} = ⋃ᵢ (Sᵢ × {bᵢ}).

Equivalently, the constraint defines a function f : Σ_A → Σ_B where each label in Σ_B
has exactly d preimages.
-/

/-- A constraint is d-to-1 if it can be expressed as a functional relation where each
    element of LB has exactly d preimages in LA. -/
def IsDTo1Constraint (d : ℕ) (π : Finset (LA × LB)) : Prop :=
  ∃ f : LA → LB,
    -- The constraint is exactly the graph of f
    (∀ a b, (a, b) ∈ π ↔ f a = b) ∧
    -- Each label in LB has exactly d preimages
    (∀ b : LB, (Finset.univ.filter fun a => f a = b).card = d)

/-- A Label Cover instance is a d-to-1 game if all edge constraints are d-to-1. -/
def IsDTo1 (G : LabelCover A B LA LB) (d : ℕ) : Prop :=
  ∀ e ∈ G.edges, IsDTo1Constraint d (G.constraint e)

/-- A Unique Game is a 1-to-1 Label Cover instance. -/
def IsUniqueGame (G : LabelCover A B LA LB) : Prop :=
  G.IsDTo1 1

/-!
## Properties of d-to-1 Games
-/

omit [Fintype LB] [DecidableEq LA] in
/-- If some constraint is d-to-1 with `d ≥ 1`, then there is a surjection `LA → LB` (namely its
constraint function). The statement records only the existence of the surjection, not its link
to `π`. -/
lemma IsDTo1Constraint.surjective {d : ℕ} (hd : d ≥ 1) {π : Finset (LA × LB)}
    (h : IsDTo1Constraint d π) : ∃ f : LA → LB, Function.Surjective f := by
  obtain ⟨f, _, hcard⟩ := h
  refine ⟨f, fun b => ?_⟩
  have : (Finset.univ.filter fun a => f a = b).card = d := hcard b
  have hne : (Finset.univ.filter fun a => f a = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    simp only [hemp, card_empty] at this
    omega
  obtain ⟨a, ha⟩ := hne
  simp only [mem_filter, mem_univ, true_and] at ha
  exact ⟨a, ha⟩

/-- In a Unique Game (1-to-1), the constraint function is a bijection. -/
lemma IsUniqueGame.bijective {G : LabelCover A B LA LB} (hG : G.IsUniqueGame)
    {e : A × B} (he : e ∈ G.edges) :
    ∃ f : LA → LB, Function.Bijective f ∧ ∀ a b, (a, b) ∈ G.constraint e ↔ f a = b := by
  obtain ⟨f, hgraph, hcard⟩ := hG e he
  refine ⟨f, ⟨?_, ?_⟩, hgraph⟩
  · -- Injective: each b has exactly 1 preimage
    intro a₁ a₂ hf
    have h1 : a₁ ∈ Finset.univ.filter fun a => f a = f a₁ := by simp [hf]
    have h2 : a₂ ∈ Finset.univ.filter fun a => f a = f a₁ := by simp [hf]
    have hc : (Finset.univ.filter fun a => f a = f a₁).card = 1 := hcard (f a₁)
    rw [Finset.card_eq_one] at hc
    obtain ⟨x, hx⟩ := hc
    have ha1 : a₁ = x := by rw [← Finset.mem_singleton, ← hx]; exact h1
    have ha2 : a₂ = x := by rw [← Finset.mem_singleton, ← hx]; exact h2
    rw [ha1, ha2]
  · -- Surjective: each b has exactly 1 preimage, so f is surjective
    intro b
    have hc : (Finset.univ.filter fun a => f a = b).card = 1 := hcard b
    have hne : (Finset.univ.filter fun a => f a = b).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      simp only [hemp, card_empty] at hc
      omega
    obtain ⟨a, ha⟩ := hne
    simp only [mem_filter, mem_univ, true_and] at ha
    exact ⟨a, ha⟩

/-!
## Two-prover one-round game view

The verifier picks an edge (u,v) uniformly at random, asks question u to prover 1
and question v to prover 2, and accepts iff (answer₁, answer₂) ∈ π_{uv}.
-/

/-- The acceptance probability of an assignment in the two-prover one-round game view; it is
    defined to be `value`. -/
noncomputable def acceptanceProbability (G : LabelCover A B LA LB) (c : Assignment G) : ℝ :=
  G.value c

end LabelCover
end Games
