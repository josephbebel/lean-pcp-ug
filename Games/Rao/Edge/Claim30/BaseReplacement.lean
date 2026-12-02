import Games.Rao.Edge.Claim30.BranchEndpoint

/-!
# Endpoint base replacement in Rao's Claim 30

This file proves one step of the proof of Claim 30 of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, for edge-sampled projection games. Let `μ` be the law of the
hidden edges and side bits conditioned on the event `W_S` that the strategy wins every coordinate
of `S` (`edgeRaoConditionedSource`), let `t` be one endpoint of the hidden edge at coordinate `i`,
and let `ζ` be Rao's variable `(A, R_{-i})` (`edgeRaoPaperARMinusVar`). Replacing the law of `t`
under `μ` by its law under the game's edge distribution, while keeping the conditional law of `ζ`
given `t`, moves the joint law of `(t, ζ)` by at most the total variation distance between the
conditioned edge marginal at `i` and the game's edge distribution.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Endpoint base replacement in Rao's Claim 30. Fix a coordinate `i` and `b : Bool`, and let `t` be
Alice's endpoint `left e` (`b = true`) or Bob's endpoint `right e` (`b = false`) of the hidden edge
`e` at coordinate `i`. Drawing `t` from the game's edge distribution `G.q` and then
`ζ = (A, R_{-i})` from its `μ`-conditional law given `t` gives a joint law within
`TV(conditionedCoordinateEdgeMarginal i, G.q)` of the `μ`-law of `(t, ζ)`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacementTv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (b : Bool) :
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
      fun rv => endpoint b (edgeRaoTargetEdge (E := E) i rv)
    let Paper : ((Fin n → E) × (Fin n → Bool)) →
        (Fin n → Option A) × EdgeRaoR G n :=
      fun rv => G.edgeRaoPaperARMinusVar n σ S i rv
    let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
      fun t => FDist.condLawGiven μ EndpointVar Paper t
    FDist.tv
      ((G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ))
      (μ.map fun rv => (EndpointVar rv, Paper rv))
      ≤ FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q := by
  classical
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
    fun rv => endpoint b (edgeRaoTargetEdge (E := E) i rv)
  let Paper : ((Fin n → E) × (Fin n → Bool)) →
      (Fin n → Option A) × EdgeRaoR G n :=
    fun rv => G.edgeRaoPaperARMinusVar n σ S i rv
  let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
    fun t => FDist.condLawGiven μ EndpointVar Paper t
  let conditionedEdge : FDist E :=
    G.conditionedCoordinateEdgeMarginal n σ S hS i
  have htrueBind :
      (μ.map EndpointVar).bind (fun t => (K t).map fun ζ => (t, ζ)) =
        μ.map fun rv => (EndpointVar rv, Paper rv) := by
    simpa [K] using
      FDist.bind_condLawGiven_map_pair_eq_map
        μ EndpointVar Paper (fun t ζ => (t, ζ))
  have hendpointMarginal :
      μ.map EndpointVar = conditionedEdge.map (endpoint b) := by
    calc
      μ.map EndpointVar =
          (μ.map (edgeRaoTargetEdge (E := E) i)).map (endpoint b) := by
            dsimp [EndpointVar]
            rw [FDist.map_map]
      _ = conditionedEdge.map (endpoint b) := by
            rw [G.edgeRaoConditionedSource_targetEdge_marginal n σ S hS i]
  have hpost :
      FDist.tv (G.q.map (endpoint b)) (μ.map EndpointVar) ≤
        FDist.tv G.q conditionedEdge := by
    rw [hendpointMarginal]
    exact FDist.tv_map_le G.q conditionedEdge (endpoint b)
  have hbind :
      FDist.tv
        ((G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ))
        ((μ.map EndpointVar).bind fun t => (K t).map fun ζ => (t, ζ)) ≤
        FDist.tv (G.q.map (endpoint b)) (μ.map EndpointVar) :=
    FDist.tv_bind_le (G.q.map (endpoint b)) (μ.map EndpointVar)
      (fun t => (K t).map fun ζ => (t, ζ))
  calc
    FDist.tv
        ((G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ))
        (μ.map fun rv => (EndpointVar rv, Paper rv))
        =
      FDist.tv
        ((G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ))
        ((μ.map EndpointVar).bind fun t => (K t).map fun ζ => (t, ζ)) := by
        rw [htrueBind]
    _ ≤ FDist.tv (G.q.map (endpoint b)) (μ.map EndpointVar) := hbind
    _ ≤ FDist.tv G.q conditionedEdge := hpost
    _ = FDist.tv conditionedEdge G.q := by
        rw [FDist.tv_comm]

end

end

end Games.Rao
