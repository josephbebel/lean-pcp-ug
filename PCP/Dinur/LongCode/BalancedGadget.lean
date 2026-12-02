import PCP.Dinur.LongCode.AssignmentTester

/-!
# Balanced duplication for Dinur's Section 7 long-code gadget

The gadget `gadgetGraph` of `PCP.Dinur.LongCode.AssignmentTester` has one edge per coin of the
Appendix-B test `T` and one per parity check `(i, f)`. The modified test `T′` of Dinur's
Section 7 runs each branch with probability `1/2`; with one edge per outcome, the gadget's edge
distribution weights the branches by their sizes `D_T` and `D_P` instead.

This file realizes the weights `1/2, 1/2` by duplicating edges:

* every `T`-branch edge is copied `D_P` times;
* every parity-branch edge is copied `D_T` times;
* the satisfiability witness edge is copied `2·D_T·D_P` times.

The two branches then have equal total mass, and the gadget `balancedGadgetGraph` has exactly
`8·D_T·D_P` edges. Its unsatisfied edges number at least
`2·D_T·D_P·modifiedRejectProb` (`balancedGadgetGraph_unsatCount_ge_modified`), with no loss of a
factor `min(D_T, D_P)`. The resulting list-decoder tester is
`balancedLongCodeListDecoderTester`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-! ### Multiset duplication -/

/-- Duplicate every element of `m` exactly `k` times. -/
def replicateMultiset {α : Type*} (k : ℕ) (m : Multiset α) : Multiset α :=
  m.bind (fun a => Multiset.replicate k a)

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Duplicating a multiset multiplies its cardinality by the replication factor. -/
theorem replicateMultiset_card {α : Type*} (k : ℕ) (m : Multiset α) :
    Multiset.card (replicateMultiset k m) = k * Multiset.card m := by
  induction m using Multiset.induction with
  | empty =>
      simp [replicateMultiset]
  | cons a m ih =>
      simp [replicateMultiset, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Filtering after duplication multiplies the filtered cardinality by the same
replication factor. -/
theorem replicateMultiset_filter_card {α : Type*} (k : ℕ) (m : Multiset α)
    (p : α → Prop) [DecidablePred p] :
    Multiset.card ((replicateMultiset k m).filter p) =
      k * Multiset.card (m.filter p) := by
  induction m using Multiset.induction with
  | empty =>
      simp [replicateMultiset]
  | cons a m ih =>
      by_cases ha : p a
      · have htail : Multiset.card
            ((m.bind fun a => Multiset.replicate k a).filter p) =
            k * Multiset.card (m.filter p) := by
          simp [replicateMultiset] at ih
          exact ih
        have hsingle : Multiset.card ((Multiset.replicate k a).filter p) = k := by
          have hfilter : (Multiset.replicate k a).filter p = Multiset.replicate k a := by
            apply Multiset.filter_eq_self.mpr
            intro b hb
            rw [Multiset.eq_of_mem_replicate hb]
            exact ha
          rw [hfilter, Multiset.card_replicate]
        simp [replicateMultiset, ha, htail, hsingle, Nat.mul_add, Nat.add_comm]
      · have htail : Multiset.card
            ((m.bind fun a => Multiset.replicate k a).filter p) =
            k * Multiset.card (m.filter p) := by
          simp [replicateMultiset] at ih
          exact ih
        have hsingle : Multiset.card ((Multiset.replicate k a).filter p) = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro b hb
          rw [Multiset.eq_of_mem_replicate hb]
          exact ha
        simp [replicateMultiset, ha, htail, hsingle]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Membership in a duplicated multiset forgets to membership in the original
multiset. -/
theorem mem_of_mem_replicateMultiset {α : Type*} {k : ℕ} {m : Multiset α} {a : α}
    (ha : a ∈ replicateMultiset k m) : a ∈ m := by
  rw [replicateMultiset, Multiset.mem_bind] at ha
  obtain ⟨b, hb, hab⟩ := ha
  rw [Multiset.eq_of_mem_replicate hab]
  exact hb

/-! ### Balanced branch definitions -/

/-- The `T`-branch size `D_T`: the number of coins of the Appendix-B test. -/
def branchDenT (S : Type v) [Fintype S] : ℕ :=
  Fintype.card (BCoin (sE S))

/-- The parity-branch size `D_P`: the number of parity checks `(i, f)`. -/
def branchDenP (S : Type v) [Fintype S] : ℕ :=
  Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S))

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
theorem branchDenT_pos : 0 < branchDenT S := by
  unfold branchDenT
  exact Fintype.card_pos

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
theorem branchDenP_pos : 0 < branchDenP S := by
  unfold branchDenP
  have hfin : 0 < Fintype.card (Fin (sE S)) := by
    rw [Fintype.card_fin]
    exact sE_pos (S := S)
  exact Nat.mul_pos hfin Fintype.card_pos

/-- Balanced `T`-branch edges: every original `T` edge is duplicated by the
parity denominator. -/
noncomputable def balancedTEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
  replicateMultiset (branchDenP S) (tEdges e)

/-- Balanced parity-branch edges: every original parity edge is duplicated by the
`T` denominator. -/
noncomputable def balancedPEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
  replicateMultiset (branchDenT S) (pEdges e)

/-- Balanced witness edges: `2·D_T·D_P` copies of the satisfiability witness edge. -/
noncomputable def balancedWEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (GVar V S) (Fin 8)) :=
  Multiset.replicate (2 * branchDenT S * branchDenP S) (wEdge e)

/-- The balanced Section 7 gadget: the duplicated `T`-branch, parity-branch and witness
edges. -/
noncomputable def balancedGadgetGraph (e : ConstraintEdge V S) :
    ConstraintGraph (GVar V S) (Fin 8) where
  edges := balancedTEdges e + balancedPEdges e + balancedWEdges e

/-- The edge count `8·D_T·D_P` of the balanced gadget. -/
def balancedGadgetEdgesCount (S : Type v) [Fintype S] : ℕ :=
  8 * branchDenT S * branchDenP S

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
theorem balancedGadgetEdgesCount_pos : 0 < balancedGadgetEdgesCount S := by
  unfold balancedGadgetEdgesCount
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) branchDenT_pos) branchDenP_pos

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
theorem balancedTEdges_card (e : ConstraintEdge V S) :
    Multiset.card (balancedTEdges e) = 3 * branchDenT S * branchDenP S := by
  rw [balancedTEdges, replicateMultiset_card, tEdges_card]
  unfold branchDenT
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] [Nonempty S] in
theorem balancedPEdges_card (e : ConstraintEdge V S) :
    Multiset.card (balancedPEdges e) = 3 * branchDenT S * branchDenP S := by
  rw [balancedPEdges, replicateMultiset_card, pEdges_card]
  unfold branchDenT branchDenP
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
theorem balancedWEdges_card (e : ConstraintEdge V S) :
    Multiset.card (balancedWEdges e) = 2 * branchDenT S * branchDenP S := by
  rw [balancedWEdges, Multiset.card_replicate]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The balanced gadget has exactly `8 * D_T * D_P` edges. -/
theorem balancedGadgetGraph_numEdges (e : ConstraintEdge V S) :
    (balancedGadgetGraph e).numEdges = balancedGadgetEdgesCount S := by
  unfold ConstraintGraph.numEdges balancedGadgetGraph balancedGadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, balancedTEdges_card,
    balancedPEdges_card, balancedWEdges_card]
  ring

/-! ### Balanced unsat-count bounds -/

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- The balanced gadget's unsat-count splits by branch. -/
theorem balancedGadgetGraph_unsatCount_split (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    (balancedGadgetGraph e).unsatCount τ' =
      Multiset.card ((balancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((balancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((balancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges balancedGadgetGraph
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_add, Multiset.card_add]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The duplicated `T`-branch has at least `D_P` times as many unsatisfied edges as the
Appendix-B test has rejecting coins on the gadget's long-code word. -/
theorem balancedTEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    branchDenP S * (ConcreteAppendixBTest (sE S)).rejectCount (Aedge e τ') ≤
      Multiset.card ((balancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  rw [balancedTEdges, replicateMultiset_filter_card]
  exact Nat.mul_le_mul_left (branchDenP S) (tEdges_unsat_ge e τ')

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The duplicated parity branch has at least `D_T` times as many unsatisfied edges as there are
failing parity checks. -/
theorem balancedPEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    branchDenT S *
        (Finset.univ.filter (fun p : Fin (sE S) × LongCodeInput (sE S) =>
          parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)).card ≤
      Multiset.card ((balancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  rw [balancedPEdges, replicateMultiset_filter_card]
  exact Nat.mul_le_mul_left (branchDenT S) (pEdges_unsat_ge e τ')

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- If the source relation is empty, all duplicated witness edges are unsatisfied. -/
theorem balancedWEdges_unsatCount_of_rel_empty (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) (hempty : e.rel = ∅) :
    Multiset.card ((balancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) =
      2 * branchDenT S * branchDenP S := by
  have hwfail : ¬ SatisfiesEdge τ' (wEdge e) := by
    rw [wEdge_sat_iff]
    rw [hempty]
    simp
  unfold balancedWEdges
  have hfilter :
      (Multiset.replicate (2 * branchDenT S * branchDenP S) (wEdge e)).filter
          (fun f => ¬ SatisfiesEdge τ' f) =
        Multiset.replicate (2 * branchDenT S * branchDenP S) (wEdge e) := by
    apply Multiset.filter_eq_self.mpr
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    exact hwfail
  rw [hfilter, Multiset.card_replicate]

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- If the source relation is empty, at least `2·D_T·D_P` edges of the balanced gadget are
unsatisfied. -/
theorem two_mul_branchDen_le_balancedGadgetGraph_unsatCount_of_rel_empty
    (e : ConstraintEdge V S) (τ' : Assignment (GVar V S) (Fin 8))
    (hempty : e.rel = ∅) :
    2 * branchDenT S * branchDenP S ≤ (balancedGadgetGraph e).unsatCount τ' := by
  rw [balancedGadgetGraph_unsatCount_split,
    balancedWEdges_unsatCount_of_rel_empty e τ' hempty]
  omega

omit [Fintype V] [DecidableEq V] in
/-- The balanced gadget has at least `2·D_T·D_P·modifiedRejectProb` unsatisfied edges, where
`modifiedRejectProb` is the rejection probability of the modified test `T′` on the gadget's
long-code word. -/
theorem balancedGadgetGraph_unsatCount_ge_modified (e : ConstraintEdge V S)
    (τ' : Assignment (GVar V S) (Fin 8)) :
    2 * (branchDenT S : ℝ) * (branchDenP S : ℝ) *
      modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ')
      ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := by
  classical
  set D1N : ℕ := branchDenT S with hD1N
  set D2N : ℕ := branchDenP S with hD2N
  set D1 : ℝ := (D1N : ℝ) with hD1
  set D2 : ℝ := (D2N : ℝ) with hD2
  set uT : ℝ := (Multiset.card
    ((balancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huT
  set uP : ℝ := (Multiset.card
    ((balancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huP
  have hTbridge := balancedTEdges_unsat_ge e τ'
  have hPbridge := balancedPEdges_unsat_ge e τ'
  have hcardR : Fintype.card (ConcreteAppendixBTest (sE S)).R =
      Fintype.card (BCoin (sE S)) := rfl
  have hRP : D2 * D1 *
      (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') ≤ uT := by
    have hTcount : ((branchDenP S *
        (ConcreteAppendixBTest (sE S)).rejectCount (Aedge e τ')) : ℝ) ≤ uT := by
      rw [huT]
      exact_mod_cast hTbridge
    have hRP_eq : D2 * D1 *
        (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') =
          ((branchDenP S *
            (ConcreteAppendixBTest (sE S)).rejectCount (Aedge e τ')) : ℝ) := by
      rw [LongCodeTest.rejectProb, hD1, hD2, hD1N, hD2N]
      rw [show (Fintype.card (ConcreteAppendixBTest (sE S)).R : ℝ) =
          (branchDenT S : ℝ) from by
            rw [hcardR]
            rfl]
      have hden : (branchDenT S : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (branchDenT_pos (S := S))
      field_simp [hden]
    rw [hRP_eq]
    exact hTcount
  have hPR : D1 * D2 * parityReject (sigmaE e τ') (Aedge e τ') ≤ uP := by
    have hPcount : ((branchDenT S *
        (Finset.univ.filter (fun p : Fin (sE S) × LongCodeInput (sE S) =>
          parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)).card) : ℝ) ≤ uP := by
      rw [huP]
      exact_mod_cast hPbridge
    have hPR_eq : D1 * D2 * parityReject (sigmaE e τ') (Aedge e τ') =
        ((branchDenT S *
          (Finset.univ.filter (fun p : Fin (sE S) × LongCodeInput (sE S) =>
            parityCheck (sigmaE e τ') (Aedge e τ') p.1 p.2 = false)).card) : ℝ) := by
      rw [parityReject, hD1, hD2, hD1N, hD2N]
      unfold branchDenP
      have hden : ((Fintype.card (Fin (sE S)) : ℝ) *
          (Fintype.card (LongCodeInput (sE S)) : ℝ)) ≠ 0 := by
        have hposN : 0 <
            Fintype.card (Fin (sE S)) * Fintype.card (LongCodeInput (sE S)) :=
          branchDenP_pos (S := S)
        have hposR : (0 : ℝ) <
            (Fintype.card (Fin (sE S)) : ℝ) *
              (Fintype.card (LongCodeInput (sE S)) : ℝ) := by
          exact_mod_cast hposN
        exact ne_of_gt hposR
      field_simp [hden]
      push_cast
      ring
    rw [hPR_eq]
    exact hPcount
  have hsplit := balancedGadgetGraph_unsatCount_split e τ'
  have hge : uT + uP ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := by
    rw [hsplit]
    push_cast
    linarith [Nat.zero_le (Multiset.card
      ((balancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)))]
  have hmod : modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ')
      = (1 / 2) * ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') +
        parityReject (sigmaE e τ') (Aedge e τ')) := by
    rw [modifiedRejectProb]
    ring
  rw [hmod]
  have hscale :
      2 * (branchDenT S : ℝ) * (branchDenP S : ℝ) *
        ((1 / 2) * ((ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') +
          parityReject (sigmaE e τ') (Aedge e τ'))) =
      D1 * D2 * (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') +
        D1 * D2 * parityReject (sigmaE e τ') (Aedge e τ') := by
    rw [hD1, hD2, hD1N, hD2N]
    ring
  rw [hscale]
  calc
    D1 * D2 * (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') +
        D1 * D2 * parityReject (sigmaE e τ') (Aedge e τ')
        ≤ uT + uP := by
          have hRP' : D1 * D2 *
              (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') ≤ uT := by
            calc
              D1 * D2 * (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ')
                  = D2 * D1 *
                    (ConcreteAppendixBTest (sE S)).rejectProb (Aedge e τ') := by ring
              _ ≤ uT := hRP
          linarith [hRP', hPR]
    _ ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := hge

/-! ### The balanced list-decoder tester -/

/-- The soundness factor of the balanced tester, `min (1/4) (min (c/8) (deltaS/4) / 4)`. It
depends on `S` only through the one-hot distance bound `deltaS = 1/(2|S|)`; the Hadamard
source encoding (`PCP.Dinur.LongCode.Hadamard.BalancedGadget`) avoids this dependence. -/
noncomputable def balancedBetaS (c : ℝ) : ℝ :=
  min (1 / 4) (min (c / 8) (deltaS (S := S) / 4) / 4)

omit [DecidableEq V] [DecidableEq S] in
theorem balancedBetaS_pos {c : ℝ} (hc : 0 < c) :
    0 < balancedBetaS (S := S) c := by
  unfold balancedBetaS
  apply lt_min
  · norm_num
  · apply div_pos
    · apply lt_min
      · positivity
      · have := deltaS_pos (S := S)
        positivity
    · norm_num

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Completeness of the balanced gadget: if `σ` satisfies `e`, the lifted assignment satisfies
`balancedGadgetGraph e`, by completeness of the unduplicated gadget. -/
theorem balancedGadgetGraph_sat_lift (σ : Assignment V S) (e : ConstraintEdge V S)
    (hsat : SatisfiesEdge σ e) :
    (balancedGadgetGraph e).Satisfies (liftAssign σ) := by
  intro c hc
  simp only [balancedGadgetGraph, Multiset.mem_add] at hc
  have hbase : c ∈ (gadgetGraph e).edges := by
    change c ∈ tEdges e + pEdges e + ({wEdge e} : Multiset _)
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton]
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (mem_of_mem_replicateMultiset hc))
    · exact Or.inl (Or.inr (mem_of_mem_replicateMultiset hc))
    · have hcw : c = wEdge e := Multiset.eq_of_mem_replicate hc
      exact Or.inr hcw
  exact gadgetGraph_sat_lift σ e hsat c hbase

omit [Fintype V] [DecidableEq V] in
/-- Per-edge rejection bound for the balanced gadget with the one-hot source encoding: given
the Appendix-B soundness bound `hsound` for the modified test, if the decoded assignment
violates `e`, then at least `balancedBetaS c · 8·D_T·D_P` edges of `balancedGadgetGraph e`
are unsatisfied. This is the Lemma 7.2 bound (`gadget_reject_lb`) for the balanced gadget. -/
theorem balancedGadget_reject_lb {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sE S)) (σ : Fin (sE S) → Bool) (A : LongCodeWord (sE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sE S)) σ A)
    (τ' : Assignment (GVar V S) (Fin 8)) (e : ConstraintEdge V S)
    (hfail : ¬ SatisfiesEdge (decodeVal τ') e) :
    balancedBetaS (S := S) c * (balancedGadgetEdgesCount S : ℝ) ≤
      ((balancedGadgetGraph e).unsatCount τ' : ℝ) := by
  classical
  let D : ℝ := ((branchDenT S * branchDenP S : ℕ) : ℝ)
  have hD0 : 0 ≤ D := by
    unfold D
    positivity
  have hEdges : (balancedGadgetEdgesCount S : ℝ) = 8 * D := by
    unfold balancedGadgetEdgesCount D
    norm_num
    ring
  rcases Finset.eq_empty_or_nonempty e.rel with hempty | hne
  · have hw := two_mul_branchDen_le_balancedGadgetGraph_unsatCount_of_rel_empty e τ' hempty
    have hwR : 2 * D ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := by
      have hwR' : ((2 * branchDenT S * branchDenP S : ℕ) : ℝ) ≤
          ((balancedGadgetGraph e).unsatCount τ' : ℝ) := by
        exact_mod_cast hw
      rw [show 2 * D = ((2 * branchDenT S * branchDenP S : ℕ) : ℝ) from by
        unfold D
        norm_num
        ring]
      exact hwR'
    have hb : balancedBetaS (S := S) c ≤ 1 / 4 := by
      unfold balancedBetaS
      exact min_le_left _ _
    calc
      balancedBetaS (S := S) c * (balancedGadgetEdgesCount S : ℝ)
          = balancedBetaS (S := S) c * (8 * D) := by rw [hEdges]
      _ ≤ (1 / 4 : ℝ) * (8 * D) := by
          exact mul_le_mul_of_nonneg_right hb (by nlinarith)
      _ = 2 * D := by ring
      _ ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := hwR
  · have hfold : Folded (psiE e.rel) (Aedge e τ') := Aedge_folded e τ' hne
    have hfar := sigmaE_far_of_decode_fail e τ' hfail
    have hδ0 : 0 ≤ deltaS (S := S) := le_of_lt deltaS_pos
    have hδ1 : deltaS (S := S) ≤ 1 := deltaS_le_one
    have hfar' : ∀ a : Fin (sE S) → Bool, psiE e.rel a = true →
        deltaS (S := S) ≤ rdistBits (sigmaE e τ') a := by
      intro a ha
      unfold deltaS
      exact hfar a ha
    have hmodlb := hsound (psiE e.rel) (sigmaE e τ') (Aedge e τ') hfold
      (deltaS (S := S)) hδ0 hδ1 hfar'
    have hcount := balancedGadgetGraph_unsatCount_ge_modified e τ'
    have hb : balancedBetaS (S := S) c ≤
        modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ') / 4 := by
      have hb0 : balancedBetaS (S := S) c ≤
          min (c / 8) (deltaS (S := S) / 4) / 4 := by
        unfold balancedBetaS
        exact min_le_right _ _
      nlinarith
    calc
      balancedBetaS (S := S) c * (balancedGadgetEdgesCount S : ℝ)
          = balancedBetaS (S := S) c * (8 * D) := by rw [hEdges]
      _ ≤ (modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ') / 4) *
            (8 * D) := by
          exact mul_le_mul_of_nonneg_right hb (by nlinarith)
      _ = 2 * (branchDenT S : ℝ) * (branchDenP S : ℝ) *
            modifiedRejectProb (ConcreteAppendixBTest (sE S)) (sigmaE e τ') (Aedge e τ') := by
          unfold D
          push_cast
          ring
      _ ≤ ((balancedGadgetGraph e).unsatCount τ' : ℝ) := hcount

/-- The balanced long-code list-decoder tester over `Fin 8`, from the FKN hypothesis: the
balanced gadget, the factor `balancedBetaS`, and the one-hot source decoder. The variant with
the Hadamard source encoding is in `PCP.Dinur.LongCode.Hadamard.BalancedGadget`. -/
noncomputable def balancedLongCodeListDecoderTester (hFKN : FKN_FirstTwoLevels) :
    ConstraintGraph.ListDecoderTester V S (GVar V S) (Fin 8) :=
  let c := appendixBStrongSoundnessConstant hFKN
  let hc : 0 < c := appendixBStrongSoundnessConstant_pos hFKN
  let hsound := concrete_modifiedReject_lb_full_explicit (s := sE S) hFKN
  listDecoderTesterOfRejectionBound
    (V := V) (S := S) (V' := GVar V S) (S0 := Fin 8)
    (fun e => balancedGadgetGraph e)
    (balancedGadgetEdgesCount S)
    balancedGadgetEdgesCount_pos
    (fun e => balancedGadgetGraph_numEdges e)
    liftAssign
    balancedGadgetGraph_sat_lift
    decodeVal
    (balancedBetaS (S := S) c)
    (balancedBetaS_pos hc)
    (fun τ' e hfail => balancedGadget_reject_lb hsound τ' e hfail)

end LongCode
end
end PCP.Dinur
