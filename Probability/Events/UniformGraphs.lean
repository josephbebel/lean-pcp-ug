import ForMathlib.Combinatorics.SimpleGraph.SpanningSubgraphs
import Probability.Events.Card

/-! # Uniform sampling of the spanning subgraphs of a host graph -/

namespace Probability

open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable [Fintype {H : SimpleGraph V // H ≤ G}]

/-- Uniformly sampled spanning subgraphs satisfy a compatible edge prescription with
probability `(1/2)^k`, where `k` counts the required and forbidden edges in the host.
An incompatible prescription has probability zero. -/
theorem eventProb_spanningSubgraph_constraints (D E : SimpleGraph V) :
    eventProb (fun H : {H : SimpleGraph V // H ≤ G} => Disjoint D H.1 ∧ E ≤ H.1) =
      if E ≤ G ∧ Disjoint D E then (1 / 2 : ℝ) ^ Nat.card (G ⊓ (D ⊔ E)).edgeSet
      else 0 := by
  classical
  by_cases h : E ≤ G ∧ Disjoint D E
  · rw [ite_eq_left h]
    let P := fun H : {H : SimpleGraph V // H ≤ G} => Disjoint D H.1 ∧ E ≤ H.1
    change eventProb P = _
    let := Fintype.ofFinite (Subtype P)
    have hc : Nat.card (Subtype P) =
        Nat.card {H : SimpleGraph V // (Disjoint D H ∧ E ≤ H) ∧ H ≤ G} :=
      Nat.card_congr
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun H : SimpleGraph V => H ≤ G)
          (fun H => Disjoint D H ∧ E ≤ H)).trans
          (Equiv.subtypeEquivRight fun _ => and_comm))
    have hnum := hc.trans (SimpleGraph.card_constrainedSpanningSubgraphs h.1 h.2)
    rw [eventProb_eq_filterCard_div, ← Fintype.card_subtype P,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hnum,
      SimpleGraph.card_spanningSubgraphs G]
    push_cast
    have hsplit : Nat.card (G \ (D ⊔ E)).edgeSet + Nat.card (G ⊓ (D ⊔ E)).edgeSet =
        Nat.card G.edgeSet := by
      simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        SimpleGraph.edgeFinset_sdiff, SimpleGraph.edgeFinset_inf]
      exact Finset.card_sdiff_add_card_inter _ _
    rw [← hsplit, pow_add, div_mul_eq_div_div, div_self (by positivity), one_div_pow]
  · rw [ite_eq_right h]
    have hfalse : ∀ H : {H : SimpleGraph V // H ≤ G}, ¬ (Disjoint D H.1 ∧ E ≤ H.1) :=
      fun H hH => h ⟨hH.2.trans H.2, hH.1.mono_right hH.2⟩
    simpa only [hfalse] using (eventProb_false (Ω := {H : SimpleGraph V // H ≤ G}))

/-- Prescribing disjoint sets of present and absent host edges has the joint
probability of independent fair bits on those edges. -/
theorem eventProb_spanningSubgraph_constraints_of_le {D E : SimpleGraph V}
    (hD : D ≤ G) (hE : E ≤ G) (hDE : Disjoint D E) :
    eventProb (fun H : {H : SimpleGraph V // H ≤ G} => Disjoint D H.1 ∧ E ≤ H.1) =
      (1 / 2 : ℝ) ^ (Nat.card D.edgeSet + Nat.card E.edgeSet) := by
  classical
  rw [eventProb_spanningSubgraph_constraints, ite_eq_left ⟨hE, hDE⟩,
    inf_eq_right.mpr (sup_le hD hE)]
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, SimpleGraph.edgeFinset_sup,
    Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.mpr hDE)]

end Probability
