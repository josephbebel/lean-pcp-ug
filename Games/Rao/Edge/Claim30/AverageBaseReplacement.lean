import Games.Rao.Edge.Claim30.BaseReplacement
import Games.Rao.Edge.MainLemma

/-!
# Averaged endpoint base replacement in Rao's Claim 30

This file averages the endpoint base replacement of
`edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacementTv_le` over the coordinates
`i ∉ S` and the fair bit `b` (Rao's `V_i`, which selects Alice's or Bob's endpoint), in the proof of
Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*. Under the
density hypothesis `2^(-β² (n - |S|)) ≤ P[σ wins on S]` the average cost is at most `β`
(`avgOutside_conditionedEdgeCoordTv_le_beta`); adding the `13β` bound of the averaged endpoint
comparison gives `14β`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Averaged endpoint base replacement for Rao's Claim 30: if `0 < β` and
`2^(-β² (n - |S|)) ≤ P[σ wins on S]`, then, averaged over `i ∉ S` and a fair bit `b`, the total
variation distance between the law of `(t, ζ)` with the endpoint `t` drawn from the game's edge
distribution (and `ζ = (A, R_{-i})` from its conditional law given `t`) and the true conditioned
law of `(t, ζ)` is at most `β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacement_branchWeightedTv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let I : Type := edgeRaoOutsideIndex S
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
          fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
        let Paper : ((Fin n → E) × (Fin n → Bool)) →
            (Fin n → Option A) × EdgeRaoR G n :=
          fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
        let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
          fun t => FDist.condLawGiven μ EndpointVar Paper t
        (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
    let Ptrue : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        μ.map fun rv =>
          (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
            G.edgeRaoPaperARMinusVar n σ S i.1 rv)
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) * FDist.tv (Pbase i b) (Ptrue i b)) /
        (Fintype.card I : ℝ)) ≤ β := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let I : Type := edgeRaoOutsideIndex S
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
        fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
      let Paper : ((Fin n → E) × (Fin n → Bool)) →
          (Fin n → Option A) × EdgeRaoR G n :=
        fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
      let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
        fun t => FDist.condLawGiven μ EndpointVar Paper t
      (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
  let Ptrue : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      μ.map fun rv =>
        (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
          G.edgeRaoPaperARMinusVar n σ S i.1 rv)
  let tvErr : Fin n → ℝ := fun i =>
    FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q
  let baseTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Ptrue i b)
  have hpoint : ∀ i : I, ∀ b : Bool, baseTv i b ≤ tvErr i.1 := by
    intro i b
    simpa [μ, endpoint, Pbase, Ptrue, tvErr, baseTv] using
      G.edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacementTv_le
        n σ S hS i.1 b
  have hsum :
      (∑ i : I, ∑ b : Bool, (edgeRaoFairBool.p b : ℝ) * baseTv i b) ≤
        ∑ i : I, tvErr i.1 := by
    calc
      (∑ i : I, ∑ b : Bool, (edgeRaoFairBool.p b : ℝ) * baseTv i b)
          ≤
        ∑ i : I, ∑ b : Bool, (edgeRaoFairBool.p b : ℝ) * tvErr i.1 := by
          exact Finset.sum_le_sum (by
            intro i _hi
            exact Finset.sum_le_sum (by
              intro b _hb
              exact mul_le_mul_of_nonneg_left (hpoint i b) (NNReal.coe_nonneg _)))
      _ = ∑ i : I, tvErr i.1 := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Fintype.sum_bool]
          rw [edgeRaoFairBool_real_p true, edgeRaoFairBool_real_p false]
          ring
  have hdense' :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S := by
    simpa [outsideCard] using hdense
  have hcoord :
      avgOutside S tvErr ≤ β := by
    simpa [tvErr] using
      G.avgOutside_conditionedEdgeCoordTv_le_beta n σ S hβ.le hS hdense'
  have hsubtypeAvg :
      ((∑ i : I, tvErr i.1) / (Fintype.card I : ℝ)) ≤ β := by
    let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ S
    by_cases hU : U.Nonempty
    · have hrewrite :
          avgOutside S tvErr =
            (∑ i : I, tvErr i.1) / (Fintype.card I : ℝ) := by
        simpa [I, edgeRaoOutsideIndex, U] using
          avgOutside_eq_subtype_sum_div_of_nonempty S hU tvErr
      rwa [← hrewrite]
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      have hIempty : IsEmpty I := by
        refine ⟨?_⟩
        intro i
        have hi : i.1 ∈ U := by
          change i.1 ∈ (Finset.univ : Finset (Fin n)) \ S
          exact i.2
        simp [hUempty] at hi
      let : IsEmpty I := hIempty
      simp [hβ.le]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) * FDist.tv (Pbase i b) (Ptrue i b)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) /
          (Fintype.card I : ℝ)) := by
        rfl
    _ ≤ ((∑ i : I, tvErr i.1) / (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ β := hsubtypeAvg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Claim 30 averaged over `i ∉ S` and the fair bit `b`, with the endpoint drawn from the game's
edge distribution: if `0 < β < 1/18`, `log₂(1 / (5 β²)) / (2 β²) ≤ n - |S|` and
`2^(-β² (n - |S|)) ≤ P[σ wins on S]`, the average total variation distance between the
base-replaced law of `(t, ζ)` and the law of `(t, ζ)` given `V_i = b` under the product target
`Q i` is at most `14β`. Here `Q i` draws the public data from its `μ`-law and then the hidden edge
at `i` from `G.q` conditioned on that data. The proof adds the `β` cost of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacement_branchWeightedTv_le`
to the `13β` bound of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_branchWeightedTv_le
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
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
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
    let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
          fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
        let Paper : ((Fin n → E) × (Fin n → Bool)) →
            (Fin n → Option A) × EdgeRaoR G n :=
          fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
        let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
          fun t => FDist.condLawGiven μ EndpointVar Paper t
        (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv (Pbase i b)
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      14 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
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
  let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
        fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
      let Paper : ((Fin n → E) × (Fin n → Bool)) →
          (Fin n → Option A) × EdgeRaoR G n :=
        fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
      let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
        fun t => FDist.condLawGiven μ EndpointVar Paper t
      (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
  let Ptrue : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      μ.map fun rv =>
        (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
          G.edgeRaoPaperARMinusVar n σ S i.1 rv)
  let Qend : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b => ((Q i).condFst b).map fun z => (endpoint b z.1, z.2)
  let baseTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Ptrue i b)
  let endpointTv : I → Bool → ℝ := fun i b => FDist.tv (Ptrue i b) (Qend i b)
  let totalTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Qend i b)
  have hbase :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) /
          (Fintype.card I : ℝ)) ≤ β := by
    simpa [μ, I, endpoint, Pbase, Ptrue, baseTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacement_branchWeightedTv_le
        n σ S hβ hS hdense
  have hbranch :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) ≤
        13 * β := by
    simpa [μ, Xvar, I, endpoint, Q, Ptrue, Qend, endpointTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le
        n σ S hβ hsmall hS hsize hdense
  have hpoint : ∀ i : I, ∀ b : Bool, totalTv i b ≤ baseTv i b + endpointTv i b := by
    intro i b
    exact FDist.tv_triangle (Pbase i b) (Ptrue i b) (Qend i b)
  have hsum :
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b) ≤
        (∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b := by
    calc
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b)
          ≤
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * (baseTv i b + endpointTv i b) := by
          exact Finset.sum_le_sum (by
            intro i _hi
            exact Finset.sum_le_sum (by
              intro b _hb
              exact mul_le_mul_of_nonneg_left (hpoint i b) (NNReal.coe_nonneg _)))
      _ =
        (∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b := by
          simp [mul_add, Finset.sum_add_distrib]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv (Pbase i b)
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b) /
          (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) /
          (Fintype.card I : ℝ)) +
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        ring
    _ ≤ β + 13 * β := by
        exact add_le_add hbase hbranch
    _ = 14 * β := by
        ring

end

end

end Games.Rao
