import Hardness.Feige.Dinur.FrontierCorrect
import CslibFrontier.Computability.PCP.RegularConstraintGraph
import CslibFrontier.Computability.PCP.SelectedComposition

namespace Hardness.Feige.DinurCNF

open Cslib Cslib.PCP Cslib.PCP.Encoded

/-- Outgoing and incoming edge bounds give an incident-edge bound, even when the graph is
irregular or has loops. -/
theorem incidentDegreeLE_of_endpointCounts {C : Type} (G : Graph C) (outDegree inDegree : ℕ)
    (hout : ∀ v : Fin G.vertices,
      (Finset.univ.filter fun e : Fin G.edges.length => (G.edges.get e).src = v.val).card ≤
        outDegree)
    (hin : ∀ v : Fin G.vertices,
      (Finset.univ.filter fun e : Fin G.edges.length => (G.edges.get e).dst = v.val).card ≤
        inDegree) :
    incidentDegreeLE G (outDegree + inDegree) := by
  classical
  intro v
  let S := Finset.univ.filter fun e : Fin G.edges.length => (G.edges.get e).src = v.val
  let T := Finset.univ.filter fun e : Fin G.edges.length => (G.edges.get e).dst = v.val
  have hUnion : Finset.univ.filter (fun e : Fin G.edges.length =>
      (G.edges.get e).src = v.val ∨ (G.edges.get e).dst = v.val) = S ∪ T := by
    ext e
    simp [S, T]
  rw [hUnion]
  exact (Finset.card_union_le S T).trans (Nat.add_le_add (hout v) (hin v))

/-- Distinct labels within each endpoint fiber bound incidence without requiring the same label
type at the two endpoints. -/
theorem incidentDegreeLE_of_endpointLabels {C Out In : Type} [Fintype Out] [Fintype In]
    (G : Graph C) (outLabel : Fin G.edges.length → Out) (inLabel : Fin G.edges.length → In)
    (hout : ∀ e f, (G.edges.get e).src = (G.edges.get f).src → outLabel e = outLabel f → e = f)
    (hin : ∀ e f, (G.edges.get e).dst = (G.edges.get f).dst → inLabel e = inLabel f → e = f) :
    incidentDegreeLE G (Fintype.card Out + Fintype.card In) := by
  classical
  apply incidentDegreeLE_of_endpointCounts
  · intro v
    refine Finset.card_le_card_of_injOn (t := Finset.univ) outLabel (fun _ _ => Finset.mem_univ _) ?_
    intro e he f hf h
    exact hout e f ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h
  · intro v
    refine Finset.card_le_card_of_injOn (t := Finset.univ) inLabel (fun _ _ => Finset.mem_univ _) ?_
    intro e he f hf h
    exact hin e f ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) h

/-- A numbered rotation map has at most twice its dart count per vertex in the incident-edge
bound. Outgoing darts are indexed by their own labels and incoming darts by their reverse
labels. Loops can occur in both counts. -/
theorem incidentDegreeLE_of_rotation {C V D : Type} [Fintype D] (G : Graph C)
    (R : RotationMap V D) (number : V ↪ ℕ) (dart : Fin G.edges.length ↪ V × D)
    (hsrc : ∀ e, (G.edges.get e).src = number (dart e).1)
    (hdst : ∀ e, (G.edges.get e).dst = number (R.rot (dart e)).1) :
    incidentDegreeLE G (2 * Fintype.card D) := by
  rw [two_mul]
  apply incidentDegreeLE_of_endpointLabels G (fun e => (dart e).2) (fun e => (R.rot (dart e)).2)
  · intro e f hv hl
    exact dart.injective (Prod.ext (number.injective ((hsrc e).symm.trans (hv.trans (hsrc f)))) hl)
  · intro e f hv hl
    exact dart.injective (R.rot_involutive.injective
      (Prod.ext (number.injective ((hdst e).symm.trans (hv.trans (hdst f)))) hl))

/-- A certificate that numbers a regular constraint graph and enumerates its darts supplies
the incident bound required by the graph-to-CNF reduction. -/
theorem incidentDegreeLE_of_regular {A C V D : Type} [Fintype D]
    (G : Graph C) (eval : C → A → A → Bool) (H : RegularConstraintGraph V D A)
    (number : V ↪ ℕ) (e : Fin G.edges.length ≃ V × D)
    (he : G.toGraph eval = (H.toConstraintGraph.map number).comap e) :
    incidentDegreeLE G (2 * Fintype.card D) := by
  apply incidentDegreeLE_of_rotation _ H.graph number e.toEmbedding
  · intro j
    exact congrArg (fun K => K.src j) he
  · intro j
    exact congrArg (fun K => K.dst j) he

/-- The selected tester's proof bit is the first coordinate of the seven-bit CNF label. -/
def selectedAlphabetBits : SelectedAlphabet ≃ (Fin 7 → Bool) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0, Fin.tail x)
  left_inv x := by simp
  right_inv x := Fin.cons_self_tail x

open Cslib.Complexity Turing.MultiTapeTM in
/-- A gap-producing program with regular output yields the encoded bounded-degree gap promise
without changing the program or its encoding. -/
theorem polyTimeReducible_boundedGraphGap_of_regular {X A C D : Type}
    [Nonempty A] [Fintype D] {source : PromiseProblem X} {input : X ↪ List Bool}
    (eval : C → A → A → Bool) (encC : C ↪ List Bool) {δ : ℝ} (hδ : 0 < δ)
    (output : X → Graph C)
    (houtput : ComputableInPolyTime output input (Graph.encoding encC))
    (hwell : ∀ x, (output x).WellFormed)
    (hregular : ∀ x, ∃ (V : Type) (H : RegularConstraintGraph V D A)
      (number : V ↪ ℕ) (e : Fin (output x).edges.length ≃ V × D),
      (output x).toGraph eval = (H.toConstraintGraph.map number).comap e)
    (hyes : ∀ x ∈ source.yes, ((output x).toGraph eval).Satisfiable)
    (hno : ∀ x ∈ source.no, δ ≤ ((output x).toGraph eval).unsatVal) :
    PromiseProblem.PolyTimeReducible input (Graph.encoding encC) source
      (boundedGraphGap eval (2 * Fintype.card D) δ hδ) := by
  have hdegree x : incidentDegreeLE (output x) (2 * Fintype.card D) := by
    obtain ⟨V, H, number, e, he⟩ := hregular x
    exact incidentDegreeLE_of_regular (output x) eval H number e he
  exact ⟨output, houtput, fun x hx => ⟨hwell x, hdegree x, hyes x hx⟩,
    fun x hx => ⟨hwell x, hdegree x, hno x hx⟩⟩

open Cslib.Complexity Turing.MultiTapeTM in
/-- A regular output of Dinur's selected composition can be compiled into the bounded-occurrence
CNF promise with the selected alphabet's seven-bit codes. -/
theorem selectedRegularGap_reduces_cnf {X C D : Type} [Finite C] [Fintype D]
    {source : PromiseProblem X} {input : X ↪ List Bool}
    (eval : C → SelectedAlphabet → SelectedAlphabet → Bool) (encC : C ↪ List Bool)
    {γ : ℝ} (hγ : 0 < γ) (output : X → Graph C)
    (houtput : ComputableInPolyTime output input (Graph.encoding encC))
    (hwell : ∀ x, (output x).WellFormed)
    (hregular : ∀ x, ∃ (V : Type) (H : RegularConstraintGraph V D SelectedAlphabet)
      (number : V ↪ ℕ) (e : Fin (output x).edges.length ≃ V × D),
      (output x).toGraph eval = (H.toConstraintGraph.map number).comap e)
    (hyes : ∀ x ∈ source.yes, ((output x).toGraph eval).Satisfiable)
    (hno : ∀ x ∈ source.no, γ ≤ ((output x).toGraph eval).unsatVal) :
    let B := 3 + 3 * (Fintype.card (SelectedAlphabet × SelectedAlphabet) * (2 * 7 - 2)) *
      (2 * Fintype.card D + 1)
    let δ := γ / (1 + ((Fintype.card (SelectedAlphabet × SelectedAlphabet) * (2 * 7 - 2) : ℕ) : ℝ))
    PromiseProblem.PolyTimeReducible input cnfBEncoding source
      (boundedCNFGap B δ (div_pos hγ (by positivity))) :=
  (polyTimeReducible_boundedGraphGap_of_regular eval encC hγ output houtput hwell hregular
    hyes hno).trans
    (boundedGraphGap_reduces_cnf (by decide) selectedAlphabetBits eval encC _ hγ)

end Hardness.Feige.DinurCNF
