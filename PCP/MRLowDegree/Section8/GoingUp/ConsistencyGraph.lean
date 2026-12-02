import PCP.LDT.Graph.AlmostTransitive
import PCP.LDT.GraphDeletion.SeparationInvariant

/-!
# Off-diagonal consistency graphs

The consistency graph `G_T` of Raz–Safra, *A sub-constant error-probability low-degree test*
(RS97, "The Consistency-Graph"), as used in Section 8 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*: the vertices are planes or hyperplanes, and two
distinct vertices are adjacent exactly when their local objects are consistent.

A vertex is not adjacent to itself, although its local polynomial is consistent with itself, so
the edge relation `offDiagonalRelation Consistent` adds `u ≠ v` to a symmetric consistency
predicate. It is symmetric and loopless, as the Raz–Safra deletion process requires.

The almost-transitivity criteria below are the formal counterpart of RS97 Claim 3, which bounds
the non-transitivity parameter

  `β(G_T) ≤ α⁺ := α + 1/|F|`:

a non-edge `(u, v)` of `G_T` has small common-neighbour probability
`β(u, v) = Pr_w[⟨u,w⟩, ⟨w,v⟩ ∈ E]`. The conclusion `AlmostTransitive E ε` is the bound
`β(G_T) ≤ ε`, from which RS97 Lemma 2 extracts a transitive subgraph whose edge weight drops by
at most `3·√β(G_T)`. Here `ε = β + ζ` splits the common-neighbour mass into a bad-geometry part
`β` and a polynomial-zero (Schwartz–Zippel) part `ζ`, matching the split `α + 1/|F|` of
Claim 3.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {V : Type*}

/-- The loopless graph relation associated to a consistency predicate: two distinct vertices `u`,
`v` are adjacent exactly when `Consistent u v`. This is the edge relation of the RS97
consistency graph `G_T`. -/
def offDiagonalRelation (Consistent : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ Consistent u v

section Basic

variable {Consistent : V → V → Prop}

/-- Symmetric consistency gives a symmetric off-diagonal graph relation. -/
theorem graphSymmetric_offDiagonalRelation
    (hsymm : ∀ u v : V, Consistent u v → Consistent v u) :
    GraphSymmetric (offDiagonalRelation Consistent) := by
  intro u v huv
  exact ⟨huv.1.symm, hsymm u v huv.2⟩

/-- The off-diagonal graph relation is loopless. -/
theorem graphAdjLoopless_offDiagonalRelation :
    GraphAdjLoopless (offDiagonalRelation Consistent) := by
  intro v hv
  rcases hv with hvv | hvv
  · exact hvv.1 rfl
  · exact hvv.1 rfl

/-- A common neighbour for the off-diagonal relation is a common neighbour for the consistency
predicate itself. -/
theorem commonNeighborEvent_offDiagonalRelation_mono_raw
    {u v w : V}
    (h :
      commonNeighborEvent (offDiagonalRelation Consistent) u v w) :
    Consistent u w ∧ Consistent w v := by
  exact ⟨h.1.2, h.2.2⟩

/-- For distinct vertices, being a nonedge of the off-diagonal relation is the same as being
inconsistent. -/
theorem not_offDiagonalRelation_iff_not_consistent_of_ne
    {u v : V} (hne : u ≠ v) :
    ¬ offDiagonalRelation Consistent u v ↔ ¬ Consistent u v := by
  constructor
  · intro hnon hcons
    exact hnon ⟨hne, hcons⟩
  · intro hnon hrel
    exact hnon hrel.2

/--
RS97 Claim 3 for the off-diagonal relation: if, for every nonedge `(u, v)` with `u ≠ v`, every
common neighbour `w` lies in a bad-geometry event `Bad u v` of probability at most `β` or a
polynomial-zero event `Zero u v` of probability at most `ζ`, then the relation is
`(β + ζ)`-almost-transitive. Taking `ζ = 1/|F|` gives the paper's bound `β(G_T) ≤ α + 1/|F|`.
-/
theorem almostTransitive_offDiagonalRelation_of_bad_or_zero
    [Fintype V] {β ζ : ℝ}
    (Bad Zero : V → V → V → Prop)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ offDiagonalRelation Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          Bad u v w ∨ Zero u v w)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ offDiagonalRelation Consistent u v →
        eventProb (Bad u v) ≤ β)
    (hZero :
      ∀ u v : V, u ≠ v → ¬ offDiagonalRelation Consistent u v →
        eventProb (Zero u v) ≤ ζ) :
    AlmostTransitive (offDiagonalRelation Consistent) (β + ζ) :=
  almostTransitive_of_bad_or_zero
    (E := offDiagonalRelation Consistent) Bad Zero hcover hBad hZero

/--
The previous criterion with the nonedge hypothesis stated as inconsistency: for every pair
`u ≠ v` with `¬ Consistent u v`, every common neighbour lies in `Bad u v` or `Zero u v`, of
probabilities at most `β` and `ζ`.
-/
theorem almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
    [Fintype V] {β ζ : ℝ}
    (Bad Zero : V → V → V → Prop)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          Bad u v w ∨ Zero u v w)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (Bad u v) ≤ β)
    (hZero :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (Zero u v) ≤ ζ) :
    AlmostTransitive (offDiagonalRelation Consistent) (β + ζ) :=
  almostTransitive_offDiagonalRelation_of_bad_or_zero
    (Consistent := Consistent) Bad Zero
    (fun u v w hne hnon hw =>
      hcover u v w hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon)
        hw)
    (fun u v hne hnon =>
      hBad u v hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon))
    (fun u v hne hnon =>
      hZero u v hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon))

/--
The previous criterion with counting bounds: `Bad u v` and `Zero u v` have at most `β * |V|` and
`ζ * |V|` elements for every inconsistent pair `u ≠ v`.
-/
theorem almostTransitive_offDiagonalRelation_of_raw_bad_or_zero_card_bounds
    [Fintype V] [Nonempty V] [DecidableEq V] {β ζ : ℝ}
    (Bad Zero : V → V → V → Prop)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          Bad u v w ∨ Zero u v w)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (Bad u v) : ℝ) ≤
          β * (Fintype.card V : ℝ))
    (hZero :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (Zero u v) : ℝ) ≤
          ζ * (Fintype.card V : ℝ)) :
    AlmostTransitive (offDiagonalRelation Consistent) (β + ζ) :=
  almostTransitive_of_bad_or_zero_card_bounds
    (E := offDiagonalRelation Consistent) Bad Zero
    (fun u v w hne hnon hw =>
      hcover u v w hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon)
        hw)
    (fun u v hne hnon =>
      hBad u v hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon))
    (fun u v hne hnon =>
      hZero u v hne
        ((not_offDiagonalRelation_iff_not_consistent_of_ne
          (Consistent := Consistent) hne).1 hnon))

end Basic

end

end
end PCP.MRLowDegree
