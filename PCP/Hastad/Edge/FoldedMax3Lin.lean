import PCP.Max3Lin.Bit
import PCP.Hastad.Edge.Verifier
import PCP.Hastad.FoldedMax3Lin
import Games.Projection.ToEdge

/-!
# Folded MAX-3LIN instance for the edge-sampled Håstad verifier

This module mirrors `PCP.Hastad.FoldedMax3Lin` for `EdgeProjectionGame`, a projection game whose
edges are sampled from a hidden edge set `E` with visible endpoints: constraints of
`edgeFoldedMax3Lin` are edge-verifier samples, and variables are folded long-code query locations
attached to the visible endpoints.  The MAX-3LIN optimum equals the optimum acceptance probability
of the verifier over folded proofs (`edgeFoldedMax3Lin_value_eq_edgeFoldedVerifierValue`), the
canonical edge presentation `G.toEdge` of an ordinary projection game gives the same Boolean value
as `foldedMax3Lin G` (`foldedMax3Lin_toEdge_bitValue`), and completeness is
`edgeFoldedMax3Lin_value_ge_completeness`.
-/

namespace PCP.Hastad

open scoped BigOperators
open Games

noncomputable section

section

open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- Convert canonical edge verifier samples back to visible-pair verifier samples. -/
def edgeSampleToSample (s : EdgeSample X Y A B (X × Y)) : Sample X Y A B where
  edge := s.edge
  x := s.x
  y := s.y
  z := s.z

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
@[simp]
theorem edgeSampleToSample_mk (edge : X × Y) (x : BoolCube B) (y : BoolCube A)
    (z : BoolCube B) :
    edgeSampleToSample (EdgeSample.mk edge x y z : EdgeSample X Y A B (X × Y)) =
      (Sample.mk edge x y z : Sample X Y A B) :=
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The canonical edge sample distribution pushes forward to the visible-pair sample
distribution. -/
theorem edgeSampleDist_toEdge_map_sample
    (G : ProjectionGame X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1) :
    (edgeSampleDist G.toEdge ρ hρ).map edgeSampleToSample = sampleDist G ρ hρ := by
  unfold edgeSampleDist sampleDist edgeSampleToSample ProjectionGame.toEdge
  rw [FDist.map_map]

/-- Proofs for the edge-sampled verifier whose long-code tables are all folded. -/
abbrev EdgeFoldedProof (G : EdgeProjectionGame X Y A B E) :=
  { P : EdgeInnerProof G // (∀ u : X, BoolCube.Folded (P.left u)) ∧
    (∀ v : Y, BoolCube.Folded (P.right v)) }

instance instEdgeFoldedProofFintype (G : EdgeProjectionGame X Y A B E) :
    Fintype (EdgeFoldedProof G) := by
  classical
  infer_instance

instance instEdgeFoldedProofNonempty
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] :
    Nonempty (EdgeFoldedProof G) := by
  classical
  let σ : Strategy X Y A B :=
    (fun _ => Classical.choice inferInstance, fun _ => Classical.choice inferInstance)
  refine ⟨⟨EdgeInnerProof.dictator G σ, ?_⟩⟩
  exact ⟨EdgeInnerProof.dictator_left_folded G σ, EdgeInnerProof.dictator_right_folded G σ⟩

/-- The maximum acceptance probability of the edge-sampled verifier over folded proofs. -/
def edgeFoldedVerifierValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (EdgeFoldedProof G)).image
      fun P => edgeVerifierAcceptance G P.1 ρ hρ).max'
        (by
          rw [Finset.image_nonempty]
          exact Finset.univ_nonempty)

/-- Every folded edge proof has acceptance at most the folded edge verifier value. -/
theorem edgeVerifierAcceptance_le_edgeFoldedVerifierValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeVerifierAcceptance G P ρ hρ ≤ edgeFoldedVerifierValue G ρ hρ := by
  classical
  unfold edgeFoldedVerifierValue
  let S : Finset ℝ :=
    ((Finset.univ : Finset (EdgeFoldedProof G)).image
      fun P => edgeVerifierAcceptance G P.1 ρ hρ)
  have hS : S.Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  change edgeVerifierAcceptance G P ρ hρ ≤ S.max' hS
  exact Finset.le_max' S (edgeVerifierAcceptance G P ρ hρ)
    (Finset.mem_image.mpr ⟨⟨P, ⟨hleft, hright⟩⟩, Finset.mem_univ _, rfl⟩)

/-- Convert an assignment to folded-query variables into the corresponding folded edge proof. -/
def edgeFoldedProofOfAssignment
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) : EdgeInnerProof G where
  left u x :=
    foldedEval τ (FoldedQueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x)
      x (foldedCubeRep (foldedCubeClass x))
  right v y :=
    foldedEval τ (FoldedQueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y)
      y (foldedCubeRep (foldedCubeClass y))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem edgeFoldedProofOfAssignment_left_folded
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (u : X) :
    BoolCube.Folded ((edgeFoldedProofOfAssignment G τ).left u) := by
  intro x
  unfold edgeFoldedProofOfAssignment
  dsimp
  rw [FoldedQueryVar.left, FoldedQueryVar.left, foldedCube_neg_class]
  exact foldedEval_neg τ (Sum.inl (u, foldedCubeClass x) : FoldedQueryVar X Y A B)
    x (foldedCubeRep (foldedCubeClass x)) (foldedCube_eq_or_eq_neg_rep x)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem edgeFoldedProofOfAssignment_right_folded
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (v : Y) :
    BoolCube.Folded ((edgeFoldedProofOfAssignment G τ).right v) := by
  intro y
  unfold edgeFoldedProofOfAssignment
  dsimp
  rw [FoldedQueryVar.right, FoldedQueryVar.right, foldedCube_neg_class]
  exact foldedEval_neg τ (Sum.inr (v, foldedCubeClass y) : FoldedQueryVar X Y A B)
    y (foldedCubeRep (foldedCubeClass y)) (foldedCube_eq_or_eq_neg_rep y)

/-- The folded edge proof determined by an assignment to the folded-query variables. -/
def edgeFoldedProof
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) : EdgeFoldedProof G :=
  ⟨edgeFoldedProofOfAssignment G τ,
    ⟨edgeFoldedProofOfAssignment_left_folded G τ,
      edgeFoldedProofOfAssignment_right_folded G τ⟩⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem signEval_edgeFoldedProofOfAssignment_left
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (u : X) (x : BoolCube A) :
    BoolCube.signEval ((edgeFoldedProofOfAssignment G τ).left u) x =
      Literal.eval τ (foldedLeftLiteral (X := X) (Y := Y) (A := A) (B := B) u x) := by
  unfold BoolCube.signEval edgeFoldedProofOfAssignment foldedLeftLiteral
  exact foldedEval_sign_eq_literal_eval (α := A) τ
    (FoldedQueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x) x

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem signEval_edgeFoldedProofOfAssignment_right
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (v : Y) (y : BoolCube B) :
    BoolCube.signEval ((edgeFoldedProofOfAssignment G τ).right v) y =
      Literal.eval τ (foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) v y) := by
  unfold BoolCube.signEval edgeFoldedProofOfAssignment foldedRightLiteral
  exact foldedEval_sign_eq_literal_eval (α := B) τ
    (FoldedQueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y) y

/-- Convert a folded edge verifier proof into an assignment on antipodal-pair variables. -/
def edgeFoldedAssignmentOfProof
    (G : EdgeProjectionGame X Y A B E) (P : EdgeInnerProof G) :
    FoldedQueryVar X Y A B → Bool
  | Sum.inl (u, q) => P.left u (foldedCubeRep q)
  | Sum.inr (v, q) => P.right v (foldedCubeRep q)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem edgeFoldedProofOfAssignment_assignmentOfProof
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    edgeFoldedProofOfAssignment G (edgeFoldedAssignmentOfProof G P) = P := by
  cases P with
  | mk left right =>
      unfold edgeFoldedProofOfAssignment edgeFoldedAssignmentOfProof foldedEval
      congr
      · funext u x
        rcases foldedCube_eq_or_eq_neg_rep x with hx | hx
        · rw [ite_eq_left hx]
          unfold FoldedQueryVar.left
          exact congrArg (left u) hx.symm
        · have hxne : x ≠ foldedCubeRep (foldedCubeClass x) := by
            intro h
            exact BoolCube.self_ne_neg (foldedCubeRep (foldedCubeClass x)) (h.symm.trans hx)
          rw [ite_eq_right hxne]
          unfold FoldedQueryVar.left
          change (!(left u (foldedCubeRep (foldedCubeClass x)))) = left u x
          calc
            (!(left u (foldedCubeRep (foldedCubeClass x))))
                = left u (BoolCube.neg (foldedCubeRep (foldedCubeClass x))) :=
                  (hleft u (foldedCubeRep (foldedCubeClass x))).symm
            _ = left u x := congrArg (left u) hx.symm
      · funext v y
        rcases foldedCube_eq_or_eq_neg_rep y with hy | hy
        · rw [ite_eq_left hy]
          unfold FoldedQueryVar.right
          exact congrArg (right v) hy.symm
        · have hyne : y ≠ foldedCubeRep (foldedCubeClass y) := by
            intro h
            exact BoolCube.self_ne_neg (foldedCubeRep (foldedCubeClass y)) (h.symm.trans hy)
          rw [ite_eq_right hyne]
          unfold FoldedQueryVar.right
          change (!(right v (foldedCubeRep (foldedCubeClass y)))) = right v y
          calc
            (!(right v (foldedCubeRep (foldedCubeClass y))))
                = right v (BoolCube.neg (foldedCubeRep (foldedCubeClass y))) :=
                  (hright v (foldedCubeRep (foldedCubeClass y))).symm
            _ = right v y := congrArg (right v) hy.symm

/-- The folded weighted MAX-3LIN instance obtained from edge-sampled verifier choices. -/
@[reducible] def edgeFoldedMax3Lin
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3Lin (FoldedQueryVar X Y A B) where
  Constraint := EdgeSample X Y A B E
  weight := edgeSampleDist G ρ hρ
  lit₁ := fun s =>
    foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) (G.right s.edge) s.x
  lit₂ := fun s =>
    foldedLeftLiteral (X := X) (Y := Y) (A := A) (B := B) (G.left s.edge) s.y
  lit₃ := fun s =>
    foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) (G.right s.edge)
      (edgeThirdRightQuery G s.edge s.x s.y s.z)
  rhs := fun _ => false

omit [DecidableEq X] [DecidableEq Y] in
/-- A folded edge 3LIN constraint is satisfied exactly when its verifier sample accepts. -/
theorem edgeFoldedMax3Lin_accepts_iff
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) (s : EdgeSample X Y A B E) :
    (edgeFoldedMax3Lin G ρ hρ).accepts τ s ↔
      edgeAccepts G (edgeFoldedProofOfAssignment G τ) s.edge s.x s.y s.z := by
  unfold WeightedMax3Lin.accepts edgeAccepts edgeTestProduct edgeFoldedMax3Lin
  rw [← signEval_edgeFoldedProofOfAssignment_right G τ (G.right s.edge) s.x,
    ← signEval_edgeFoldedProofOfAssignment_left G τ (G.left s.edge) s.y,
    ← signEval_edgeFoldedProofOfAssignment_right G τ (G.right s.edge)
      (edgeThirdRightQuery G s.edge s.x s.y s.z)]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Folded edge MAX-3LIN satisfaction is edge-verifier acceptance for the induced proof. -/
theorem edgeFoldedMax3Lin_satProb_eq_edgeVerifierAcceptance
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) :
    (edgeFoldedMax3Lin G ρ hρ).satProb τ =
      edgeVerifierAcceptance G (edgeFoldedProofOfAssignment G τ) ρ hρ := by
  classical
  unfold WeightedMax3Lin.satProb edgeVerifierAcceptance
  exact (edgeSampleDist G ρ hρ).prob_congr
    (fun s => edgeFoldedMax3Lin_accepts_iff G ρ hρ τ s)

/-- The folded edge MAX-3LIN value is at most the folded edge verifier value. -/
theorem edgeFoldedMax3Lin_value_le_edgeFoldedVerifierValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (edgeFoldedMax3Lin G ρ hρ).value ≤ edgeFoldedVerifierValue G ρ hρ := by
  classical
  refine weightedMax3Lin_value_le_of_forall_assignment (edgeFoldedMax3Lin G ρ hρ) ?_
  intro τ
  rw [edgeFoldedMax3Lin_satProb_eq_edgeVerifierAcceptance]
  exact edgeVerifierAcceptance_le_edgeFoldedVerifierValue G (edgeFoldedProofOfAssignment G τ)
    (edgeFoldedProofOfAssignment_left_folded G τ)
    (edgeFoldedProofOfAssignment_right_folded G τ) ρ hρ

omit [DecidableEq X] [DecidableEq Y] in
/-- Every folded edge verifier proof has a folded MAX-3LIN assignment with the same value. -/
theorem edgeVerifierAcceptance_le_edgeFoldedMax3Lin_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (P : EdgeInnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeVerifierAcceptance G P ρ hρ ≤ (edgeFoldedMax3Lin G ρ hρ).value := by
  calc
    edgeVerifierAcceptance G P ρ hρ =
        edgeVerifierAcceptance G
          (edgeFoldedProofOfAssignment G (edgeFoldedAssignmentOfProof G P)) ρ hρ := by
          rw [edgeFoldedProofOfAssignment_assignmentOfProof G P hleft hright]
    _ = (edgeFoldedMax3Lin G ρ hρ).satProb (edgeFoldedAssignmentOfProof G P) := by
          rw [edgeFoldedMax3Lin_satProb_eq_edgeVerifierAcceptance]
    _ ≤ (edgeFoldedMax3Lin G ρ hρ).value :=
          (edgeFoldedMax3Lin G ρ hρ).satProb_le_value (edgeFoldedAssignmentOfProof G P)

/-- The folded edge verifier value is at most the folded edge MAX-3LIN value. -/
theorem edgeFoldedVerifierValue_le_edgeFoldedMax3Lin_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    edgeFoldedVerifierValue G ρ hρ ≤ (edgeFoldedMax3Lin G ρ hρ).value := by
  classical
  unfold edgeFoldedVerifierValue
  refine Finset.max'_le _ _ _ ?_
  intro value hvalue
  rcases Finset.mem_image.mp hvalue with ⟨P, _hP, rfl⟩
  exact edgeVerifierAcceptance_le_edgeFoldedMax3Lin_value G P.1 P.2.1 P.2.2 ρ hρ

/-- The folded edge MAX-3LIN optimum is exactly the folded edge verifier optimum. -/
theorem edgeFoldedMax3Lin_value_eq_edgeFoldedVerifierValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (edgeFoldedMax3Lin G ρ hρ).value = edgeFoldedVerifierValue G ρ hρ :=
  le_antisymm (edgeFoldedMax3Lin_value_le_edgeFoldedVerifierValue G ρ hρ)
    (edgeFoldedVerifierValue_le_edgeFoldedMax3Lin_value G ρ hρ)

/-- Boolean/XOR value of the folded edge MAX-3LIN instance equals folded verifier value. -/
theorem edgeFoldedMax3Lin_bitValue_eq_edgeFoldedVerifierValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (edgeFoldedMax3Lin G ρ hρ).bitValue = edgeFoldedVerifierValue G ρ hρ := by
  rw [WeightedMax3Lin.bitValue_eq_value, edgeFoldedMax3Lin_value_eq_edgeFoldedVerifierValue]

omit [DecidableEq X] [DecidableEq Y] in
/-- For the canonical edge presentation `G.toEdge` of a projection game, each folded edge
constraint is satisfied iff the corresponding visible-pair folded constraint is. -/
theorem edgeFoldedMax3Lin_toEdge_bitAccepts_iff
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) (s : EdgeSample X Y A B (X × Y)) :
    (edgeFoldedMax3Lin G.toEdge ρ hρ).bitAccepts τ s ↔
      (foldedMax3Lin G ρ hρ).bitAccepts τ (edgeSampleToSample s) := by
  unfold WeightedMax3Lin.bitAccepts edgeFoldedMax3Lin foldedMax3Lin edgeSampleToSample
  simp [edgeLocalProjectionGame, ProjectionGame.toEdge, thirdRightQuery]

omit [DecidableEq X] [DecidableEq Y] in
/-- Every Boolean assignment has the same satisfaction probability for the canonical edge
presentation and the visible-pair presentation. -/
theorem edgeFoldedMax3Lin_toEdge_bitSatProb
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) :
    (edgeFoldedMax3Lin G.toEdge ρ hρ).bitSatProb τ =
      (foldedMax3Lin G ρ hρ).bitSatProb τ := by
  classical
  unfold WeightedMax3Lin.bitSatProb
  calc
    (edgeFoldedMax3Lin G.toEdge ρ hρ).weight.prob
        (fun c => (edgeFoldedMax3Lin G.toEdge ρ hρ).bitAccepts τ c)
        = (edgeFoldedMax3Lin G.toEdge ρ hρ).weight.prob
            (fun c => (foldedMax3Lin G ρ hρ).bitAccepts τ (edgeSampleToSample c)) := by
          exact (edgeFoldedMax3Lin G.toEdge ρ hρ).weight.prob_congr
            (fun c => edgeFoldedMax3Lin_toEdge_bitAccepts_iff G ρ hρ τ c)
    _ = (((edgeFoldedMax3Lin G.toEdge ρ hρ).weight).map edgeSampleToSample).prob
            (fun c => (foldedMax3Lin G ρ hρ).bitAccepts τ c) := by
          rw [FDist.prob_map_preimage]
    _ = (foldedMax3Lin G ρ hρ).weight.prob
            (fun c => (foldedMax3Lin G ρ hρ).bitAccepts τ c) := by
          change (((edgeSampleDist G.toEdge ρ hρ).map edgeSampleToSample).prob
              (fun c => (foldedMax3Lin G ρ hρ).bitAccepts τ c)) =
            (sampleDist G ρ hρ).prob
              (fun c => (foldedMax3Lin G ρ hρ).bitAccepts τ c)
          rw [edgeSampleDist_toEdge_map_sample]

omit [DecidableEq X] [DecidableEq Y] in
/-- The folded MAX-3LIN instance is unchanged in Boolean value by passing to the canonical
edge-sampled presentation. -/
theorem foldedMax3Lin_toEdge_bitValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (edgeFoldedMax3Lin G.toEdge ρ hρ).bitValue =
      (foldedMax3Lin G ρ hρ).bitValue := by
  exact WeightedMax3Lin.bitValue_eq_of_forall_bitSatProb_eq
    (edgeFoldedMax3Lin G.toEdge ρ hρ) (foldedMax3Lin G ρ hρ)
    (edgeFoldedMax3Lin_toEdge_bitSatProb G ρ hρ)

omit [DecidableEq X] [DecidableEq Y] in
/-- Completeness for the folded edge MAX-3LIN instance: its value is at least
`1/2 + (1/2 - ρ)·G.value`. -/
theorem edgeFoldedMax3Lin_value_ge_completeness
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value ≤ (edgeFoldedMax3Lin G ρ hρ).value := by
  rcases exists_edgeVerifierAcceptance_dictator_eq_value (G := G) (ρ := ρ) hρ with ⟨σ, hσ⟩
  rw [← hσ]
  exact edgeVerifierAcceptance_le_edgeFoldedMax3Lin_value G (EdgeInnerProof.dictator G σ)
    (EdgeInnerProof.dictator_left_folded G σ) (EdgeInnerProof.dictator_right_folded G σ) ρ hρ

end

end

end PCP.Hastad
