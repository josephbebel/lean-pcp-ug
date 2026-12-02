import Games.Rao.Edge.Claim30.ProductLaw

/-!
# Claim 30 of Rao, averaged over the mask bit `V_i`

In the proof of Lemma 28 (Section 6.2 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*), the public variable `R` reveals, at each coordinate `i ∉ S`, the endpoint of
the hidden edge selected by a fair bit `V_i`, and Claim 30 is obtained by conditioning the
comparison of Corollary 27 on `V_i`. This file proves that comparison averaged over both values of
`V_i` with their weight `1/2`, which loses no constant. The single-value form in
`Games.Rao.Edge.Claim30.Endpoint` divides by the mass `1/2` of one value and so loses a factor `2`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Claim 30 averaged over the bit `V_i`. Assume `0 < β < 1/18` and the hypotheses of Lemma 17. For
`i ∉ S` let `L_i` be the law of `(E_i, (A, R_{-i}))` on the source conditioned on winning `S`, and
let `Q_i` be the product law of `(V_i, E_i, (A, R_{-i}))` in which `(R, A)` is drawn from that
source and `E_i` is resampled from the unconditioned edge-and-mask law given the public view of
coordinate `i`. Then the average over `i ∉ S` of `∑_b Pr[V_i = b] · tv(L_i, Q_i | V_i = b)` is at
most `13β`. The proof identifies the true law of `(V_i, E_i, (A, R_{-i}))` conditioned on
`V_i = b` with `L_i` (`edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq`) and applies
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le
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
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          ((Q i).condFst b)) /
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
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfiber :
      ((∑ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b)) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le
        n σ S hβ hsmall hS hsize hdense
  have hpoint :
      ∀ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) =
          ∑ b : Bool,
            (edgeRaoFairBool.p b : ℝ) *
              FDist.tv
                (μ.map fun rv =>
                  (edgeRaoTargetEdge (E := E) i.1 rv,
                    G.edgeRaoPaperARMinusVar n σ S i.1 rv))
                ((Q i).condFst b) := by
    intro i
    have hbase : (P i).map Prod.fst = edgeRaoFairBool := by
      calc
        (P i).map Prod.fst =
            μ.map (fun rv => (G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1) := by
          dsimp [P]
          rw [FDist.map_map]
        _ = edgeRaoFairBool := by
          simpa [μ] using
            G.edgeRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i.1
    calc
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b) =
        ∑ b : Bool,
          (((P i).map Prod.fst).p b : ℝ) *
            FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
          rfl
      _ =
        ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) *
            FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
          rw [hbase]
      _ =
        ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) *
            FDist.tv
              (μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv))
              ((Q i).condFst b) := by
          apply Finset.sum_congr rfl
          intro b _hb
          have htrue :=
            G.edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq
              n σ S hS i.1 b
          rw [show
            (P i).condFst b =
              μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv) by
              simpa [μ, P] using htrue]
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b)) /
          (Fintype.card I : ℝ)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact (hpoint i).symm
    _ ≤ 13 * β := hfiber

end

end

end Games.Rao
