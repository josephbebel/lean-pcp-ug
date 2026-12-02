import PCP.Dinur.Unsat
import PCP.Composition.PaperSoundness
import PCP.Verifier.Query
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Constraint graphs as two-query verifiers

A finite constraint graph gives a two-query `QueryPCPVerifier`: the proof table holds one
encoded label per vertex, and the verifier samples an edge occurrence uniformly and checks its
constraint. The verifier has perfect completeness on satisfiable graphs
(`verifier_completenessOne`), its acceptance probability on a proof is one minus the unsat
fraction of the decoded assignment (`verifier_acceptanceProb_eq_one_sub_unsatFracOn`), and a
graph with `1 - UNSAT G ≤ ε` gives soundness error `ε` (`verifier_soundness`).

The construction is local to a fixed graph; `PCP.Dinur.VerifierPadding` and
`PCP.Dinur.VerifierFamily` make the proof length uniform over a finite family of graphs, one
for each input of a given size.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators

noncomputable section

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable [Nonempty S]

/-! ## Bit-table encoding of a finite alphabet -/

/-- The number of answer bits per proof location: `|S|` bits, which suffice to encode a
symbol of `S` since `|S| ≤ 2^|S|` (`card_le_two_pow_card`). -/
def verifierAnswerBits (S : Type*) [Fintype S] : ℕ :=
  Fintype.card S

theorem card_le_two_pow_card (S : Type*) [Fintype S] :
    Fintype.card S ≤ 2 ^ Fintype.card S := by
  calc
    Fintype.card S ≤ 2 * Fintype.card S := by omega
    _ ≤ 2 ^ Fintype.card S := Nat.mul_le_pow (by norm_num) _

/-- Encode an alphabet symbol as a proof-table symbol, through `Fintype.equivFin S`. -/
def encodeSymbol (s : S) : Fin (2 ^ verifierAnswerBits S) :=
  let i : Fin (Fintype.card S) := Fintype.equivFin S s
  ⟨i, lt_of_lt_of_le i.2 (card_le_two_pow_card S)⟩

/-- Decode proof-table symbols back to alphabet symbols.  Out-of-range symbols
decode to an arbitrary default value. -/
def decodeSymbol (a : Fin (2 ^ verifierAnswerBits S)) : S :=
  if h : (a : ℕ) < Fintype.card S then
    (Fintype.equivFin S).symm ⟨a, h⟩
  else
    Classical.choice ‹Nonempty S›

omit [DecidableEq S] in
@[simp]
theorem decode_encodeSymbol (s : S) : decodeSymbol (encodeSymbol s) = s := by
  unfold decodeSymbol encodeSymbol verifierAnswerBits
  simp

/-- The proof table obtained from a graph assignment. -/
def proofOfAssignment (σ : Assignment V S) :
    PCP.QueryProof (Fintype.card V) (verifierAnswerBits S) :=
  fun i => encodeSymbol (σ ((Fintype.equivFin V).symm i))

/-- Decode a proof table into a graph assignment. -/
def assignmentOfProof
    (π : PCP.QueryProof (Fintype.card V) (verifierAnswerBits S)) : Assignment V S :=
  fun v => decodeSymbol (π (Fintype.equivFin V v))

omit [DecidableEq V] [DecidableEq S] in
@[simp]
theorem assignmentOfProof_proofOfAssignment (σ : Assignment V S) :
    assignmentOfProof (V := V) (S := S) (proofOfAssignment σ) = σ := by
  funext v
  simp [assignmentOfProof, proofOfAssignment]

/-! ## Edge occurrences -/

/-- The list of edge occurrences of a constraint graph.  A list is used only to
index multiset occurrences faithfully, including parallel equal edges. -/
def edgeList (G : ConstraintGraph V S) : List (ConstraintEdge V S) :=
  G.edges.toList

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
@[simp]
theorem edgeList_length (G : ConstraintGraph V S) :
    G.edgeList.length = G.numEdges := by
  simp [edgeList, numEdges]

/-- The edge occurrence selected by a random index. -/
def edgeAt (G : ConstraintGraph V S) (r : Fin G.edgeList.length) : ConstraintEdge V S :=
  G.edgeList.get r

theorem card_subtype_fin_get {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {i : Fin l.length // p (l.get i)} = (l.filter p).length := by
  classical
  induction l with
  | nil =>
      simp
  | cons a xs ih =>
      have ihsum :
          (∑ i : Fin xs.length, if p (xs.get i) then 1 else 0) =
            (List.filter (fun b => decide (p b)) xs).length := by
        rw [← ih]
        rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
        simp only [Finset.sum_filter]
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]
      change
        (∑ i : Fin (xs.length + 1), if p ((a :: xs).get i) then 1 else 0) =
          (List.filter (fun b => decide (p b)) (a :: xs)).length
      rw [Fin.sum_univ_succ]
      by_cases ha : p a
      · simp [ha, Nat.add_comm]
        rw [Finset.card_filter]
        exact ihsum
      · simp [ha]
        rw [Finset.card_filter]
        exact ihsum

omit [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S] in
theorem edgeAt_unsat_card (G : ConstraintGraph V S) (σ : Assignment V S) :
    Fintype.card {r : Fin G.edgeList.length // ¬ SatisfiesEdge σ (G.edgeAt r)}
      = G.unsatCount σ := by
  classical
  unfold edgeAt
  change Fintype.card {r : Fin G.edgeList.length //
      (fun e => ¬ SatisfiesEdge σ e) (G.edgeList.get r)}
    = G.unsatCount σ
  rw [card_subtype_fin_get (l := G.edgeList) (p := fun e => ¬ SatisfiesEdge σ e)]
  unfold unsatCount unsatEdges
  rw [← Multiset.countP_eq_card_filter]
  rw [← List.countP_eq_length_filter]
  change List.countP (fun b => decide (¬ SatisfiesEdge σ b)) G.edges.toList =
    Multiset.countP (fun e => ¬ SatisfiesEdge σ e) G.edges
  rw [← Multiset.coe_countP (p := fun e => ¬ SatisfiesEdge σ e) (l := G.edges.toList)]
  simp

omit [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S] in
theorem eventProb_edgeAt_unsat (G : ConstraintGraph V S) (σ : Assignment V S) :
    Probability.eventProb (fun r : Fin G.edgeList.length => ¬ SatisfiesEdge σ (G.edgeAt r))
      = G.unsatFracOn σ := by
  classical
  unfold Probability.eventProb Probability.avg unsatFracOn
  have hsum :
      (∑ ω : Fin G.edgeList.length,
          if (fun r : Fin G.edgeList.length => ¬ SatisfiesEdge σ (G.edgeAt r)) ω
          then (1 : ℝ) else 0)
        = (G.unsatCount σ : ℝ) := by
    rw [← edgeAt_unsat_card G σ]
    rw [Fintype.card_subtype]
    rw [← Finset.sum_boole
      (p := fun r : Fin G.edgeList.length => ¬ SatisfiesEdge σ (G.edgeAt r))
      (s := Finset.univ)]
  rw [← hsum, Fintype.card_fin]
  have hlen : (G.edgeList.length : ℝ) = (G.numEdges : ℝ) := by
    exact_mod_cast edgeList_length G
  rw [hlen]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ¬ SatisfiesEdge σ (G.edgeAt r) <;> simp [h]

/-! ## The verifier -/

/-- The edge-checking verifier for a fixed constraint graph: the random string picks an edge
occurrence `e`, the two queries read the labels of `e.fst` and `e.snd`, and the verifier
accepts iff the decoded pair satisfies `e.rel`. A proof is valid iff its decoded assignment
satisfies `G`. -/
def verifier (G : ConstraintGraph V S) :
    PCP.QueryPCPVerifier PUnit
      (Fintype.card V) (verifierAnswerBits S) 2 (Fin G.edgeList.length) where
  query := fun _ r i =>
    let e := G.edgeAt r
    match i with
    | 0 => Fintype.equivFin V e.fst
    | 1 => Fintype.equivFin V e.snd
  acceptLocal := fun _ r answers =>
    let e := G.edgeAt r
    (decodeSymbol (answers 0), decodeSymbol (answers 1)) ∈ e.rel
  validProof := fun _ π => G.Satisfies (assignmentOfProof π)

omit [DecidableEq V] [DecidableEq S] in
theorem verifier_accepts_iff (G : ConstraintGraph V S)
    (π : PCP.QueryProof (Fintype.card V) (verifierAnswerBits S))
    (r : Fin G.edgeList.length) :
    (G.verifier).accepts PUnit.unit π r ↔ SatisfiesEdge (assignmentOfProof π) (G.edgeAt r) := by
  cases r
  unfold PCP.QueryPCPVerifier.accepts PCP.QueryPCPVerifier.localView verifier
    assignmentOfProof SatisfiesEdge
  simp

omit [DecidableEq V] [DecidableEq S] in
theorem verifier_hasValidProof_iff (G : ConstraintGraph V S) :
    (G.verifier).HasValidProof PUnit.unit ↔ G.Satisfiable := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨assignmentOfProof π, hπ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨proofOfAssignment σ, ?_⟩
    change G.Satisfies (assignmentOfProof (proofOfAssignment σ))
    rw [assignmentOfProof_proofOfAssignment]
    exact hσ

omit [DecidableEq V] [DecidableEq S] in
theorem verifier_completenessOne (G : ConstraintGraph V S) :
    (G.verifier).CompletenessOne := by
  intro φ hvalid
  obtain ⟨σ, hσ⟩ := (verifier_hasValidProof_iff G).mp hvalid
  refine ⟨proofOfAssignment σ, fun r => ?_⟩
  rw [verifier_accepts_iff]
  simpa using hσ (G.edgeAt r) (by
    have : G.edgeAt r ∈ G.edgeList := List.get_mem _ _
    simpa [edgeList] using this)

omit [DecidableEq V] in
theorem verifier_acceptanceProb_eq_one_sub_unsatFracOn (G : ConstraintGraph V S)
    (hE : 0 < G.numEdges)
    (π : PCP.QueryProof (Fintype.card V) (verifierAnswerBits S)) :
    (G.verifier).acceptanceProb PUnit.unit π =
      1 - G.unsatFracOn (assignmentOfProof π) := by
  classical
  have hLen : 0 < G.edgeList.length := by
    simpa [edgeList_length] using hE
  let : Nonempty (Fin G.edgeList.length) := ⟨⟨0, hLen⟩⟩
  have hnot :
      Probability.eventProb (fun r : Fin G.edgeList.length =>
          (G.verifier).accepts PUnit.unit π r)
        =
        1 - Probability.eventProb (fun r : Fin G.edgeList.length =>
          ¬ (G.verifier).accepts PUnit.unit π r) := by
    simpa using
      Probability.eventProb_not_eq_one_sub
        (Ω := Fin G.edgeList.length)
        (E := fun r => ¬ (G.verifier).accepts PUnit.unit π r)
  have heq :
      Probability.eventProb (fun r : Fin G.edgeList.length =>
          ¬ (G.verifier).accepts PUnit.unit π r)
        =
        Probability.eventProb (fun r : Fin G.edgeList.length =>
          ¬ SatisfiesEdge (assignmentOfProof π) (G.edgeAt r)) := by
    exact congrArg Probability.eventProb (funext fun r =>
      propext (not_congr (verifier_accepts_iff G π r)))
  unfold PCP.QueryPCPVerifier.acceptanceProb
  rw [hnot]
  congr 1
  rw [heq, eventProb_edgeAt_unsat]

/-- Soundness of the edge-checking verifier: if `G` has at least one edge and
`1 - UNSAT G ≤ ε`, every proof is accepted with probability at most `ε`. -/
theorem verifier_soundness (G : ConstraintGraph V S) {ε : ℝ}
    (hE : 0 < G.numEdges)
    (hgap : 1 - G.UNSAT ≤ ε) :
    (G.verifier).Soundness ε := by
  intro φ hno π
  rw [verifier_acceptanceProb_eq_one_sub_unsatFracOn G hE]
  have hmin : G.UNSAT ≤ G.unsatFracOn (assignmentOfProof π) := G.UNSAT_le _
  linarith

theorem verifier_soundness_half_of_gap (G : ConstraintGraph V S)
    (hE : 0 < G.numEdges)
    (hgap : (1 : ℝ) / 2 ≤ G.UNSAT) :
    (G.verifier).Soundness ((1 : ℝ) / 2) := by
  apply verifier_soundness G hE
  linarith

end

end ConstraintGraph
end
end PCP.Dinur
