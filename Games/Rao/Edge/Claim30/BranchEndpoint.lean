import Games.Rao.Edge.Claim30.BranchWeighted

/-!
# Claim 30 of Rao: from the full edge to the revealed endpoint

In Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, after
conditioning on the bit `V_i` the hidden edge `E_i` is replaced by the endpoint that `R` reveals:
`X_i` when `V_i = true` and `Y_i` when `V_i = false`. This file applies that map to both laws in the
comparison of `Games.Rao.Edge.Claim30.BranchWeighted`; total variation (TV) distance does not
increase under a map, so the bound `13β` is preserved.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Claim 30 averaged over `V_i`, after replacing the hidden edge `E_i` by the endpoint revealed
when `V_i = b`: `X_i` for `b = true`, `Y_i` for `b = false`. Under `0 < β < 1/18` and the
hypotheses of Lemma 17, the average over `i ∉ S` of `∑_b Pr[V_i = b]` times the TV distance
between the two laws of (endpoint, `(A, R_{-i})`) is at most `13β`. This is the data-processing
step from the comparison of `(E_i, A, R_{-i})` to the two endpoint displays of Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      13 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let fullTv : I → Bool → ℝ := fun i b =>
    FDist.tv
      (μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      ((Q i).condFst b)
  let endpointTv : I → Bool → ℝ := fun i b =>
    FDist.tv
      (μ.map fun rv =>
        (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))
  have hfull :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * fullTv i b) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, endpoint, Q, fullTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le
        n σ S hβ hsmall hS hsize hdense
  have hpoint : ∀ i : I, ∀ b : Bool, endpointTv i b ≤ fullTv i b := by
    intro i b
    let φ : E × ((Fin n → Option A) × EdgeRaoR G n) →
        (X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n) :=
      fun z => (endpoint b z.1, z.2)
    have hP :
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv)).map φ =
          μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
      dsimp [φ]
      rw [FDist.map_map]
    have hQ :
        ((Q i).condFst b).map φ =
          ((Q i).condFst b).map fun z => (endpoint b z.1, z.2) := by
      rfl
    calc
      endpointTv i b =
          FDist.tv
            ((μ.map fun rv =>
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)).map φ)
            (((Q i).condFst b).map φ) := by
          dsimp [endpointTv]
          rw [hP, hQ]
      _ ≤ fullTv i b := by
          dsimp [fullTv]
          exact
            FDist.tv_map_le
              (μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv))
              ((Q i).condFst b) φ
  have hsum :
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) ≤
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * fullTv i b := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact Finset.sum_le_sum (by
        intro b _hb
        exact mul_le_mul_of_nonneg_left (hpoint i b) (NNReal.coe_nonneg _)))
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * fullTv i b) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ 13 * β := hfull

end

end

end Games.Rao
