import PCP.Dinur.Encoded.FrontierHardness
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! Certificate verification for Frontier's explicit constraint graphs. -/

namespace PCP.Dinur

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Scan all edge occurrences against a list of vertex labels. -/
def frontierGraphCheck {C α : Type} (eval : C → α → α → Bool)
    (fallback : C) (label : α) (g : Graph C) (labels : List α) : Bool :=
  (List.range g.edges.length).all (g.checkEdge eval fallback label labels)

theorem frontierGraphCheck_eq_true_iff {C α : Type} (eval : C → α → α → Bool)
    (fallback : C) (label : α) (g : Graph C) (labels : List α) :
    frontierGraphCheck eval fallback label g labels = true ↔
      ∀ e, (g.toGraph eval).Satisfies (fun v => labels.getD v label) e := by
  simp only [frontierGraphCheck, List.all_eq_true, List.mem_range]
  constructor
  · intro h e
    exact (g.checkEdge_eq_true_iff eval fallback label labels e).mp (h e.val e.isLt)
  · intro h i hi
    exact (g.checkEdge_eq_true_iff eval fallback label labels ⟨i, hi⟩).mpr (h ⟨i, hi⟩)

theorem frontierGraphCheck_computableInPolyTime {C α : Type}
    (enc : C ↪ List Bool) (alphabet : α ↪ List Bool)
    (eval : C → α → α → Bool) (fallback : C) (label : α)
    (heval : ComputableInPolyTime (fun p : C × α × α => eval p.1 p.2.1 p.2.2)
      (encEvalInput enc alphabet) encBool) :
    ComputableInPolyTime (fun p : Graph C × List α =>
      frontierGraphCheck eval fallback label p.1 p.2)
      (encPair (Graph.encoding enc) (encList alphabet)) encBool := by
  let input := encPair (Graph.encoding enc) (encList alphabet)
  have hg := fst (Graph.encoding enc) (encList alphabet)
  have hi := unary_range' ((length (Edge.encoding enc)).comp (Graph.isPolyTime_edges hg))
  have htest : ComputableInPolyTime
      (fun p : (Graph C × List α) × ℕ => p.1.1.checkEdge eval fallback label p.1.2 p.2)
      (encPair input encUnary) encBool := by
    have hs := fst input encUnary
    exact Graph.isPolyTime_checkEdge fallback label (hg.comp hs) heval
      ((snd (Graph.encoding enc) (encList alphabet)).comp hs) (snd input encUnary)
  exact allWithInput hi htest

theorem frontierGraph_endpoint_le {C : Type} (enc : C ↪ List Bool)
    (g : Graph C) (e : Edge C) (he : e ∈ g.edges) :
    e.src ≤ (Graph.encoding enc g).length ∧ e.dst ≤ (Graph.encoding enc g).length := by
  have hmem : (Edge.encoding enc e).length ∈
      g.edges.map (fun d => (Edge.encoding enc d).length) := List.mem_map.mpr ⟨e, he, rfl⟩
  have hsum := (List.le_sum_of_mem hmem).trans
    (sum_length_le_length_encList (Edge.encoding enc) g.edges)
  have hedge : (Edge.encoding enc e).length ≤ (Graph.encoding enc g).length := by
    change _ ≤ (encPair encUnary (encList (Edge.encoding enc)) (g.vertices, g.edges)).length
    simp only [length_encPair]
    omega
  have hn : e.src + e.dst ≤ (Edge.encoding enc e).length := by
    change _ ≤ (encPair encUnary (encPair encUnary enc) (e.src, e.dst, e.constraint)).length
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  omega

/-- A satisfying assignment only needs labels at addresses that can occur in the input. -/
theorem frontierGraphCheck_complete {C α : Type} (enc : C ↪ List Bool)
    (eval : C → α → α → Bool) (fallback : C) (label : α) (g : Graph C)
    (h : (g.toGraph eval).Satisfiable) :
    ∃ labels, frontierGraphCheck eval fallback label g labels = true ∧
      labels.length = (Graph.encoding enc g).length + 1 := by
  obtain ⟨σ, hσ⟩ := h
  let labels := List.ofFn (fun j : Fin ((Graph.encoding enc g).length + 1) => σ j.val)
  refine ⟨labels, (frontierGraphCheck_eq_true_iff eval fallback label g labels).mpr ?_, by simp [labels]⟩
  intro i
  have hb := frontierGraph_endpoint_le enc g (g.edges.get i) (List.get_mem ..)
  have hlabel (v : ℕ) (hv : v ≤ (Graph.encoding enc g).length) :
      labels.getD v label = σ v := by
    have hv' : v < labels.length := by simp [labels]; omega
    rw [List.getD_eq_getElem _ _ hv']
    exact List.getElem_ofFn ..
  simpa only [ConstraintGraph.Satisfies, Graph.toGraph, hlabel _ hb.1, hlabel _ hb.2] using hσ i

/-- Satisfiability of executable constraint graphs over a fixed finite alphabet is in NP. -/
theorem frontierGraphSat_mem_NP {C α : Type} [Finite α]
    (enc : C ↪ List Bool) (alphabet : α ↪ List Bool)
    (eval : C → α → α → Bool) (fallback : C) (label : α)
    (heval : ComputableInPolyTime (fun p : C × α × α => eval p.1 p.2.1 p.2.2)
      (encEvalInput enc alphabet) encBool) :
    {g : Graph C | (g.toGraph eval).Satisfiable} ∈ NP (Graph.encoding enc) := by
  let : Nonempty α := ⟨label⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a => (alphabet a).length)
  let bound := 2 * (alphabet a).length + 1
  apply mem_NP_of_check (p := Polynomial.C bound * (Polynomial.X + 1))
    (Decoder.list (finiteConstraintDecoder alphabet))
    (frontierGraphCheck_computableInPolyTime enc alphabet eval fallback label heval)
  · intro g labels h
    exact ⟨fun v => labels.getD v label,
      (frontierGraphCheck_eq_true_iff eval fallback label g labels).mp h⟩
  · intro g hg
    obtain ⟨labels, hcheck, hlen⟩ := frontierGraphCheck_complete enc eval fallback label g hg
    refine ⟨labels, hcheck, ?_⟩
    have hsize := length_encList_le alphabet labels (fun a' _ => ha a')
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, hlen, bound, Nat.mul_comm] using hsize

theorem encodePromise_mem_PromiseNP {α : Type} {enc : α ↪ List Bool}
    {P : PromiseProblem α} (D : Decoder enc) (h : P ∈ PromiseNP enc) :
    encodePromise enc P ∈ PromiseNP encBits := by
  apply (show PromiseProblem.PolyTimeReducible encBits enc (encodePromise enc P) P from ?_).mem_PromiseNP h
  refine ⟨D.decode, D.computableInPolyTime, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [D.decode_enc] using hx
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [D.decode_enc] using hx

theorem frontierBinaryCSPGap_mem_PromiseNP : frontierBinaryCSPGap ∈ PromiseNP encBits := by
  let alphabet : (Bool × (Fin 6 → Bool)) ↪ List Bool := encPair encBool (encPi encBool)
  let fallback : Bool × (Fin 6 → Bool) := (false, fun _ => false)
  apply encodePromise_mem_PromiseNP (graphDecoder (finiteConstraintDecoder encConstraintTable))
  refine ⟨_, frontierGraphSat_mem_NP encConstraintTable alphabet id
    (fun _ _ => false) fallback (ComputableInPolyTime.of_finite _), ?_, ?_⟩
  · exact fun _ h => mem_yes_GapTwoCSP.mp h
  · exact Set.disjoint_left.mpr fun _ h hn =>
      Set.disjoint_left.mp (GapTwoCSP _ _).disjoint (mem_yes_GapTwoCSP.mpr h) hn

theorem frontierProjectionGameGap_mem_PromiseNP : frontierProjectionGameGap ∈ PromiseNP encBits := by
  classical
  let A := Bool × (Fin 6 → Bool)
  let alphabet : A ↪ List Bool := encPair encBool (encPi encBool)
  let projection : (A × A → A) ↪ List Bool := encPi alphabet
  let a : A := (false, fun _ => false)
  apply encodePromise_mem_PromiseNP (graphDecoder (finiteConstraintDecoder projection))
  have hyes (g : Graph (A × A → A)) :
      g ∈ (GapLabelCover (A × A) A 1 (1 - 1 / 2 ^ 62)).yes ↔
        (g.toGraph projectionEval).Satisfiable := by
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax, ← ConstraintGraph.unsatVal_eq_zero_iff]
    have := (g.toGraph projectionEval).unsatVal_nonneg
    constructor <;> intro h <;> linarith
  refine ⟨_, frontierGraphSat_mem_NP projection (encPair (encPair alphabet alphabet) alphabet)
    projectionEval (fun _ => a) ((a, a), a) (ComputableInPolyTime.of_finite _), ?_, ?_⟩
  · exact fun g h => (hyes g).mp h
  · exact Set.disjoint_left.mpr fun g h hn =>
      Set.disjoint_left.mp (GapLabelCover _ _ _ _).disjoint ((hyes g).mpr h) hn

/-- The encoded binary CSP gap promise is promise-NP-complete. -/
theorem frontierBinaryCSPGap_npComplete :
    frontierBinaryCSPGap ∈ PromiseNP encBits ∧
      PromiseProblem.NPHard encBits frontierBinaryCSPGap :=
  ⟨frontierBinaryCSPGap_mem_PromiseNP, frontierBinaryCSPGap_npHard⟩

/-- The encoded projection-game gap promise is promise-NP-complete. -/
theorem frontierProjectionGameGap_npComplete :
    frontierProjectionGameGap ∈ PromiseNP encBits ∧
      PromiseProblem.NPHard encBits frontierProjectionGameGap :=
  ⟨frontierProjectionGameGap_mem_PromiseNP, frontierProjectionGameGap_npHard⟩

end PCP.Dinur
