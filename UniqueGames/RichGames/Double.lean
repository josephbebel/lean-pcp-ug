import UniqueGames.RichGames.Transport

/-!
# Appendix B footnote 3: making the alphabet of a Unique Game even

Appendix B of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), assumes `|Σ|` is
even, and footnote 3 explains why that is free:

> Otherwise, we may construct a Unique Games instance `φ'` on the same graph whose alphabet is
> `Σ × {0,1}`, and for each edge `(u,v)` the constraint `Φ'(u,v)` demands that the label
> `(σ_u, b_u)` of `u` and `(σ_v, b_v)` of `v` satisfy `(σ_u, σ_v) ∈ Φ(u,v)` and `b_u = b_v`.
> It is easy to see that the value of both instances is equal.

`richify` needs the *right* alphabet to have even size (it is the one that gets halved), so this
file doubles both alphabets of a `LabelCover`, which is what keeps the doubled instance a Unique
Game. The main results are `double_isUniqueGame` and the two value comparisons `double_value`
and `double_value_symm`.
-/

namespace UniqueGames.RichGames
open Games

open Finset

noncomputable section

section Double

variable {A B LA LB : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype LA] [DecidableEq LA] [Fintype LB] [DecidableEq LB]

/-- The doubled constraint: `((a,b),(c,b')) ∈ doubleConstraint C` iff `(a,c) ∈ C` and `b = b'`. -/
def doubleConstraint (C : Finset (LA × LB)) : Finset ((LA × Bool) × (LB × Bool)) :=
  univ.filter fun x => (x.1.1, x.2.1) ∈ C ∧ x.1.2 = x.2.2

@[simp]
theorem mem_doubleConstraint {C : Finset (LA × LB)} {x : (LA × Bool) × (LB × Bool)} :
    x ∈ doubleConstraint C ↔ (x.1.1, x.2.1) ∈ C ∧ x.1.2 = x.2.2 := by
  simp [doubleConstraint]

/-- Doubling the alphabet of a projection constraint gives the graph of the doubled map. -/
theorem doubleConstraint_graphOf (f : LA → LB) :
    doubleConstraint (graphOf f) = graphOf (fun p : LA × Bool => (f p.1, p.2)) := by
  classical
  ext x
  rw [mem_doubleConstraint, mem_graphOf, mem_graphOf, Prod.ext_iff]

/-- **TR19-141 Appendix B footnote 3**: the alphabet of a Unique Game doubled, on the same
graph, with the extra bit demanded to agree. -/
def double (G : LabelCover A B LA LB) : LabelCover A B (LA × Bool) (LB × Bool) where
  edges := G.edges
  constraint := fun e => doubleConstraint (G.constraint e)
  edges_nonempty := G.edges_nonempty

@[simp]
theorem double_edges (G : LabelCover A B LA LB) : (double G).edges = G.edges := rfl

@[simp]
theorem double_constraint (G : LabelCover A B LA LB) (e : A × B) :
    (double G).constraint e = doubleConstraint (G.constraint e) := rfl

/-- **The doubled game is still a Unique Game.** -/
theorem double_isUniqueGame {G : LabelCover A B LA LB} (h : G.IsUniqueGame) :
    (double G).IsUniqueGame := by
  classical
  intro e he
  obtain ⟨f, hbij, hgraph⟩ := h.bijective he
  have hg : G.constraint e = graphOf f := eq_graphOf_iff.mpr hgraph
  refine ⟨fun p : LA × Bool => (f p.1, p.2), ?_, ?_⟩
  · intro a b
    rw [double_constraint, hg, doubleConstraint_graphOf, mem_graphOf]
  · have hbij' : Function.Bijective (fun p : LA × Bool => (f p.1, p.2)) :=
      (Equiv.prodCongr (Equiv.ofBijective f hbij) (Equiv.refl Bool)).bijective
    exact (isDToOne_one_iff_bijective).mpr hbij'

/-- An assignment lifted to the doubled game, using the bit `false` everywhere. -/
def doubleAssignment {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    LabelCover.Assignment (double G) where
  labelA := fun a => (c.labelA a, false)
  labelB := fun b => (c.labelB b, false)

/-- An assignment of the doubled game, projected back. -/
def doubleAssignmentSymm {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (double G)) : LabelCover.Assignment G where
  labelA := fun a => (c.labelA a).1
  labelB := fun b => (c.labelB b).1

theorem double_satisfies_iff {G : LabelCover A B LA LB} (c : LabelCover.Assignment G)
    (e : A × B) : (double G).satisfies (doubleAssignment c) e ↔ G.satisfies c e := by
  classical
  rw [LabelCover.satisfies, double_constraint, mem_doubleConstraint, LabelCover.satisfies]
  simp [doubleAssignment]

theorem double_satisfies_of_satisfies {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (double G)) {e : A × B}
    (h : (double G).satisfies c e) : G.satisfies (doubleAssignmentSymm c) e := by
  classical
  rw [LabelCover.satisfies, double_constraint, mem_doubleConstraint] at h
  exact h.1

/-- **Doubling preserves the value**, first half: an assignment lifts with the same value. -/
theorem double_value {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    (double G).value (doubleAssignment c) = G.value c := by
  classical
  have hset : ((double G).edges.filter fun e => (double G).satisfies (doubleAssignment c) e)
      = G.edges.filter fun e => G.satisfies c e := by
    rw [double_edges]
    exact Finset.filter_congr fun e _ => double_satisfies_iff c e
  rw [LabelCover.value, LabelCover.value, LabelCover.numSatisfied, LabelCover.numSatisfied,
    hset, double_edges]

/-- **Doubling preserves the value**, second half: an assignment of the doubled game projects to
one of at least the same value. -/
theorem double_value_symm {G : LabelCover A B LA LB}
    (c : LabelCover.Assignment (double G)) :
    (double G).value c ≤ G.value (doubleAssignmentSymm c) := by
  classical
  have hsub : ((double G).edges.filter fun e => (double G).satisfies c e)
      ⊆ G.edges.filter fun e => G.satisfies (doubleAssignmentSymm c) e := by
    intro e he
    rw [Finset.mem_filter, double_edges] at he
    exact Finset.mem_filter.mpr ⟨he.1, double_satisfies_of_satisfies c he.2⟩
  have hcard : (((double G).edges.filter fun e => (double G).satisfies c e).card : ℝ)
      ≤ ((G.edges.filter fun e => G.satisfies (doubleAssignmentSymm c) e).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpos : (0 : ℝ) < (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr G.edges_nonempty
  rw [LabelCover.value, LabelCover.value, LabelCover.numSatisfied, LabelCover.numSatisfied,
    double_edges]
  rw [div_le_div_iff_of_pos_right hpos]
  rw [double_edges] at hcard
  exact hcard

end Double

end

end UniqueGames.RichGames
