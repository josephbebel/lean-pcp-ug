import Hardness.Feige.Dinur.ClauseWire
import CslibFrontier.Computability.PCP.Encoded.Basic

/-! Write bounded-occurrence clauses from a Frontier constraint graph. -/

namespace Hardness.Feige.DinurCNF

open Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

noncomputable section

variable {A C : Type} [Fintype A]

/-- The clause block for one edge and one numbered label pair. -/
def frontierPairBlock {N : ℕ} (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (vertices : ℕ) (e : Edge C × ℕ) (p : Fin (Fintype.card (A × A))) : List Cl :=
  let pair := (Fintype.equivFin (A × A)).symm p
  let bits := List.ofFn (label pair.1) ++ List.ofFn (label pair.2)
  let lit := fun i =>
    (if i < N then N * e.1.src + i else N * e.1.dst + (i - N), !(bits.getD i false))
  let aux := fun s => N * vertices + ((e.2 * Fintype.card (A × A) + p.val) * (2 * N - 3) + s)
  if !(eval e.1.constraint pair.1 pair.2) then
    (List.range (2 * N - 2)).map (chainClause lit aux (2 * N))
  else []

theorem frontierPairBlock_computableInPolyTime [Finite C] {N : ℕ}
    (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool) (encC : C ↪ List Bool)
    (p : Fin (Fintype.card (A × A))) :
    ComputableInPolyTime (fun x : ℕ × (Edge C × ℕ) =>
      frontierPairBlock label eval x.1 x.2 p)
      (encPair encUnary (encPair (Edge.encoding encC) encUnary)) (encList W.clauseEncoding) := by
  let edgeEnc := encPair (Edge.encoding encC) encUnary
  let input := encPair encUnary edgeEnc
  let pair := (Fintype.equivFin (A × A)).symm p
  let bits := List.ofFn (label pair.1) ++ List.ofFn (label pair.2)
  have hparam := fst input encUnary
  have he := (fst (Edge.encoding encC) encUnary).comp ((snd encUnary edgeEnc).comp hparam)
  have hi := snd input encUnary
  have hsrc := Edge.isPolyTime_src he
  have hdst := Edge.isPolyTime_dst he
  have hvar := ite_decide (unary_lt' hi (const N))
    (unary_add' (unary_mul' (const N) hsrc) hi)
    (unary_add' (unary_mul' (const N) hdst) (unary_sub' hi (const N)))
  have hbits := (listGetD (encA := encBool) (encL := encList encBool) false).comp
    ((const bits).prod hi)
  have hlit := hvar.prod (bool_not.comp hbits)
  have hvertices := (fst encUnary edgeEnc).comp hparam
  have heIdx := (snd (Edge.encoding encC) encUnary).comp ((snd encUnary edgeEnc).comp hparam)
  have haux := unary_add' (unary_mul' (const N) hvertices)
    (unary_add' (unary_mul'
      (unary_add' (unary_mul' heIdx (const (Fintype.card (A × A)))) (const p.val))
      (const (2 * N - 3))) hi)
  have hconstraint := Edge.isPolyTime_constraint
    (fst (Edge.encoding encC) encUnary |>.comp (snd encUnary edgeEnc))
  have htest : ComputableInPolyTime (fun c => !(eval c pair.1 pair.2)) encC encBool := of_finite _
  unfold frontierPairBlock
  exact W.rejectedPairClauses_computableInPolyTime (2 * N) hlit haux (htest.comp hconstraint)

/-- The CNF of a Frontier graph, preserving edge order and including the initial tautology. -/
def frontierCNF {N : ℕ} (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool)
    (G : Graph C) : CNFB :=
  ofList (Cl.mk3 (0, true) (0, false) (0, true) :: G.edges.zipIdx.flatMap fun e =>
    (List.finRange (Fintype.card (A × A))).flatMap (frontierPairBlock label eval G.vertices e))

theorem frontierCNF_computableInPolyTime [Finite C] {N : ℕ}
    (label : A ≃ (Fin N → Bool)) (eval : C → A → A → Bool) (encC : C ↪ List Bool) :
    ComputableInPolyTime (frontierCNF label eval) (Graph.encoding encC) cnfBEncoding := by
  let edgeEnc := encPair (Edge.encoding encC) encUnary
  have hblock : ComputableInPolyTime (fun x : ℕ × (Edge C × ℕ) =>
      (List.finRange (Fintype.card (A × A))).flatMap (frontierPairBlock label eval x.1 x.2))
      (encPair encUnary edgeEnc) (encList W.clauseEncoding) :=
    flatMapConst _ fun p _ => frontierPairBlock_computableInPolyTime label eval encC p
  have hg : ComputableInPolyTime (id : Graph C → Graph C)
      (Graph.encoding encC) (Graph.encoding encC) := id'
  have hedges := (zipIdx (Edge.encoding encC)).comp (Graph.isPolyTime_edges hg)
  have hvertices := (Graph.isPolyTime_vertices hg).comp (fst (Graph.encoding encC) edgeEnc)
  have hrow := hblock.comp (hvertices.prod (snd (Graph.encoding encC) edgeEnc))
  have hlist := flatMapWithInput (f := fun (G : Graph C) e =>
    (List.finRange (Fintype.card (A × A))).flatMap (frontierPairBlock label eval G.vertices e))
    hedges hrow
  exact W.ofList_computableInPolyTime.comp
    ((const (Cl.mk3 (0, true) (0, false) (0, true))).cons' hlist)

end

end Hardness.Feige.DinurCNF
