import PCP.Hastad.Verifier
import Probability.FDist.Prod
import Probability.FDist.TotalVariation.Basic

/-!
# Håstad's verifier as a weighted MAX-3LIN instance

This file defines the acceptance probability `verifierAcceptance` of Håstad's three-query verifier
and the weighted MAX-3LIN instance `max3Lin` whose constraints are the verifier's random samples,
weighted by their probability.  The variables are all long-code query locations, with no folding
imposed (the folded instance, with one variable per pair `{x, ¬x}`, is in
`PCP.Hastad.FoldedMax3Lin`).  An assignment satisfies a constraint exactly when the corresponding
proof is accepted on that sample, so the instance's satisfied weight equals the verifier's
acceptance probability.
-/

namespace PCP.Hastad

open scoped BigOperators

noncomputable section

section

open Probability Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- One random sample of the verifier: an edge `(u, v)` of the projection game, the right query
`x`, the left query `y` and the noise `z`. -/
structure Sample (X Y A B : Type*) where
  edge : X × Y
  x : BoolCube B
  y : BoolCube A
  z : BoolCube B

namespace Sample

variable {X Y A B : Type*}

/-- A sample is equivalent to a nested product of its four fields. -/
def equivProduct : Sample X Y A B ≃ ((((X × Y) × BoolCube B) × BoolCube A) × BoolCube B) where
  toFun s := (((s.edge, s.x), s.y), s.z)
  invFun t :=
    { edge := t.1.1.1
      x := t.1.1.2
      y := t.1.2
      z := t.2 }
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro t
    rcases t with ⟨⟨⟨edge, x⟩, y⟩, z⟩
    rfl

instance : DecidableEq (Sample X Y A B) :=
  Classical.decEq _

instance [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype (Sample X Y A B) :=
  Fintype.ofEquiv ((((X × Y) × BoolCube B) × BoolCube A) × BoolCube B)
    (equivProduct (X := X) (Y := Y) (A := A) (B := B)).symm

@[simp]
theorem edge_fst_mk (edge : X × Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    (Sample.mk edge x y z).edge.1 = edge.1 :=
  rfl

@[simp]
theorem edge_snd_mk (edge : X × Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    (Sample.mk edge x y z).edge.2 = edge.2 :=
  rfl

end Sample

/-- The verifier's product distribution over outer edges, two uniform long-code queries, and
biased noise. -/
def sampleDist
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) :
    FDist (Sample X Y A B) :=
  ((((G.q.prod (FDist.uniform (BoolCube B))).prod (FDist.uniform (BoolCube A))).prod
        (PCP.FDist.noiseCube B ρ hρ)).map
      fun t =>
        { edge := t.1.1.1
          x := t.1.1.2
          y := t.1.2
          z := t.2 })

/-- The probability, under `sampleDist`, that the verifier accepts the proof `P`. -/
def verifierAcceptance
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1) : ℝ :=
  by
    classical
    exact
      (sampleDist G ρ hρ).prob fun s =>
        accepts G P s.edge.1 s.edge.2 s.x s.y s.z

/-- Variables of the MAX-3LIN instance: one per left question and point of `BoolCube A`, and one
per right question and point of `BoolCube B`. -/
abbrev QueryVar (X Y A B : Type*) :=
  (X × BoolCube A) ⊕ (Y × BoolCube B)

namespace QueryVar

/-- The variable for the left long code of `u` at the point `x`. -/
def left (u : X) (x : BoolCube A) : QueryVar X Y A B :=
  Sum.inl (u, x)

/-- The variable for the right long code of `v` at the point `y`. -/
def right (v : Y) (y : BoolCube B) : QueryVar X Y A B :=
  Sum.inr (v, y)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem left_ne_right (u : X) (x : BoolCube A) (v : Y) (y : BoolCube B) :
    left (X := X) (Y := Y) (A := A) (B := B) u x ≠ right v y := by
  simp [left, right]

end QueryVar

/-- The inner proof whose long codes read off the values of a MAX-3LIN assignment. -/
def proofOfAssignment
    (G : ProjectionGame X Y A B) (τ : QueryVar X Y A B → Bool) : InnerProof G where
  left u x := τ (QueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x)
  right v y := τ (QueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y)

/-- The MAX-3LIN assignment given by the values of an inner proof's long codes. -/
def assignmentOfProof
    (G : ProjectionGame X Y A B) (P : InnerProof G) : QueryVar X Y A B → Bool
  | Sum.inl (u, x) => P.left u x
  | Sum.inr (v, y) => P.right v y

omit [DecidableEq A] [DecidableEq B] in
@[simp]
theorem proofOfAssignment_assignmentOfProof
    (G : ProjectionGame X Y A B) (P : InnerProof G) :
    proofOfAssignment G (assignmentOfProof G P) = P := by
  cases P
  rfl

/-- The weighted MAX-3LIN instance of the verifier: one constraint per sample, of weight its
probability under `sampleDist`, asserting that the three queried bits XOR to `0`. -/
def max3Lin
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3Lin (QueryVar X Y A B) where
  Constraint := Sample X Y A B
  weight := sampleDist G ρ hρ
  lit₁ := fun s =>
    ⟨QueryVar.right (X := X) (Y := Y) (A := A) (B := B) s.edge.2 s.x, false⟩
  lit₂ := fun s =>
    ⟨QueryVar.left (X := X) (Y := Y) (A := A) (B := B) s.edge.1 s.y, false⟩
  lit₃ := fun s =>
    ⟨QueryVar.right (X := X) (Y := Y) (A := A) (B := B) s.edge.2
      (thirdRightQuery G s.edge.1 s.edge.2 s.x s.y s.z), false⟩
  rhs := fun _ => false

/-- A 3LIN constraint is satisfied exactly when the corresponding verifier sample accepts. -/
theorem max3Lin_accepts_iff
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : QueryVar X Y A B → Bool) (s : Sample X Y A B) :
    (max3Lin G ρ hρ).accepts τ s ↔
      accepts G (proofOfAssignment G τ) s.edge.1 s.edge.2 s.x s.y s.z := by
  unfold WeightedMax3Lin.accepts accepts testProduct proofOfAssignment max3Lin
    BoolCube.signEval Literal.eval
  simp [QueryVar.left, QueryVar.right]

/-- The weighted MAX-3LIN objective is exactly the verifier acceptance probability for the
corresponding unfolded proof. -/
theorem max3Lin_satProb_eq_verifierAcceptance
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : QueryVar X Y A B → Bool) :
    (max3Lin G ρ hρ).satProb τ =
      verifierAcceptance G (proofOfAssignment G τ) ρ hρ := by
  classical
  unfold WeightedMax3Lin.satProb verifierAcceptance
  apply FDist.prob_congr
  intro s
  exact max3Lin_accepts_iff G ρ hρ τ s

/-- Every unfolded proof gives a MAX-3LIN assignment with the same acceptance probability. -/
theorem max3Lin_satProb_assignmentOfProof_eq_verifierAcceptance
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) (P : InnerProof G) :
    (max3Lin G ρ hρ).satProb (assignmentOfProof G P) =
      verifierAcceptance G P ρ hρ := by
  rw [max3Lin_satProb_eq_verifierAcceptance]
  simp

/-- The MAX-3LIN value is at least the acceptance probability of every inner proof. -/
theorem verifierAcceptance_le_max3Lin_value
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) (P : InnerProof G) :
    verifierAcceptance G P ρ hρ ≤ (max3Lin G ρ hρ).value := by
  rw [← max3Lin_satProb_assignmentOfProof_eq_verifierAcceptance (G := G) (ρ := ρ) (hρ := hρ)
    (P := P)]
  exact (max3Lin G ρ hρ).satProb_le_value (assignmentOfProof G P)

end

end

end PCP.Hastad
