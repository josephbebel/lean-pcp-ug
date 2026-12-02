import PCP.Dinur.LongCode.BalancedGadget
import PCP.Dinur.LongCode.Hadamard.SourceGadget

/-!
# Balanced Hadamard-source §7 long-code gadget

This file combines the Hadamard-source gadget of `PCP.Dinur.LongCode.Hadamard.SourceGadget`
with the balanced duplication scheme of `PCP.Dinur.LongCode.BalancedGadget`, giving an
assignment tester for §7 of Dinur, *The PCP theorem by gap amplification*, whose rejection
factor does not depend on the source alphabet.

The fixed-alphabet balanced tester uses the one-hot source encoding, whose distance floor
shrinks with the source alphabet.  Here the source block is the paired Hadamard code of
`PCP.Dinur.LongCode.Hadamard.Predicate`, so when the nearest-Hadamard decoding of the source
variables violates the source edge, the packed source word is `1/8`-far from every satisfying
source point.  The test-branch edges (`hadTEdges`) are replicated `hadBranchDenP S` times and
the parity-branch edges (`hadPEdges`) `hadBranchDenT S` times, so that both branches carry the
same weight; then the per-edge rejection factor `hadBalancedBeta c` depends only on the
soundness constant `c` of the Appendix-B test, which comes from the Friedgut–Kalai–Naor (FKN)
theorem.

## Main results

* `hadBalancedGadgetGraph_sat_lift`: completeness of the balanced gadget.
* `hadBalancedGadget_reject_lb`: each violated source edge yields a
  `hadBalancedBeta c` fraction of violated gadget edges.
* `hadamardSourceLongCodeListDecoderTester`: the resulting list-decoder tester.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

universe u v

variable {V : Type u} {S : Type v}
variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]

/-! ### The completeness lift -/

/-- The paired-Hadamard source word of edge `e` under source assignment `σ`: the packed
Hadamard encoding of the endpoint values `(σ e.fst, σ e.snd)`. -/
noncomputable def hadSigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S) :
    Fin (sHadE S) → Bool :=
  hadPack (hadPairEnc (σ e.fst, σ e.snd))

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- A satisfying source edge gives a satisfying Hadamard-source predicate point. -/
theorem hadPsiE_hadSigmaHonest (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    hadPsiE e.rel (hadSigmaHonest e σ) = true := by
  exact hadPsiE_hadPack_pair e.rel hsat

/-- The completeness lift for the Hadamard-source gadget: the gadget assignment that encodes
the source assignment `σ` honestly (Hadamard codewords on the `X` variables, long-code
encodings on the `L` variables, and the true answers on the answer variables). -/
noncomputable def hadLiftAssign (σ : Assignment V S) :
    Assignment (HadGVar V S) (Fin 8)
  | HadGVar.X w q => if hadEnc (σ w) q then 7 else 0
  | HadGVar.L e f => if Acode (hadSigmaHonest e σ) f then 7 else 0
  | HadGVar.ZT e r => packTriple (fun k => Acode (hadSigmaHonest e σ) (bLoc r k))
  | HadGVar.ZP e p =>
      packTriple (fun k =>
        if k = 0 then Acode (hadSigmaHonest e σ) p.2
        else if k = 1 then Acode (hadSigmaHonest e σ) (addBasis p.1 p.2)
        else hadSigmaHonest e σ p.1)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The raw word read off the Hadamard-source lift is the honest dictator. -/
theorem hadRawWord_lift (e : ConstraintEdge V S) (σ : Assignment V S) :
    hadRawWord e (hadLiftAssign σ) = Acode (hadSigmaHonest e σ) := by
  funext f
  simp only [hadRawWord, hadLiftAssign, bitOfVal_ite]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- When `σ` satisfies `e`, the tested word of the Hadamard-source lift is the
satisfying dictator. -/
theorem hadAedge_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    hadAedge e (hadLiftAssign σ) = Acode (hadSigmaHonest e σ) := by
  unfold hadAedge
  rw [hadRawWord_lift]
  exact foldedOf_Acode_eq (hadPsiE_hadSigmaHonest e σ hsat)

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Reading an honest Hadamard `X` variable recovers its source code bit. -/
theorem bitOfVal_hadLift_X (w : V) (σ : Assignment V S) (q : HadCoord S) :
    bitOfVal (hadLiftAssign σ (HadGVar.X w q)) = hadEnc (σ w) q := by
  simp only [hadLiftAssign, bitOfVal_ite]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The `X`-coordinate read off the Hadamard lift recovers `hadSigmaHonest`. -/
theorem bitOfVal_hadXVar_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (i : Fin (sHadE S)) :
    bitOfVal (hadLiftAssign σ (hadXVar e i)) = hadSigmaHonest e σ i := by
  unfold hadXVar hadSigmaHonest hadPack
  rcases h : (hadCoordEquiv S).symm i with q | q <;>
    simp [hadPairEnc, bitOfVal_hadLift_X]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- `L`-values produced by the Hadamard-source lift are valid bit encodings. -/
theorem isBit_hadLift_L (e : ConstraintEdge V S) (σ : Assignment V S)
    (g : LongCodeInput (sHadE S)) :
    isBit (hadLiftAssign σ (HadGVar.L e g)) = true := by
  simp only [hadLiftAssign, isBit]
  split <;> decide

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Every Hadamard-source `T`-branch edge is satisfied by the honest lift. -/
theorem hadTEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) (r : BCoin (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (hadLiftAssign σ) (hadTEdge e r j) := by
  simp only [SatisfiesEdge, hadTEdge, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, ?_⟩
  · have hacc := ConcreteAppendixBTest_acceptsOn_Acode (hadSigmaHonest e σ) r
    simp only [LongCodeTest.acceptsOn, ConcreteAppendixBTest_loc,
      ConcreteAppendixBTest_pred] at hacc
    have hz : ∀ k, triple (hadLiftAssign σ (HadGVar.ZT e r)) k =
        Acode (hadSigmaHonest e σ) (bLoc r k) := by
      intro k
      simp only [hadLiftAssign]
      rw [triple_packTriple]
    rw [hz 0, hz 1, hz 2]
    exact hacc
  · show isBit (hadLiftAssign σ (HadGVar.L e (rep (hadPsiE e.rel) (bLoc r j)))) = true
    exact isBit_hadLift_L e σ _
  · have hz : triple (hadLiftAssign σ (HadGVar.ZT e r)) j =
        Acode (hadSigmaHonest e σ) (bLoc r j) := by
      simp only [hadLiftAssign]
      rw [triple_packTriple]
    rw [hz]
    have hap := hadAedge_apply e (hadLiftAssign σ) (bLoc r j)
    show Acode (hadSigmaHonest e σ) (bLoc r j) =
      xor (sgn (hadPsiE e.rel) (bLoc r j))
        (bitOfVal (hadLiftAssign σ (hadLocVar e (bLoc r j))))
    rw [← hap, hadAedge_lift e σ hsat]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Every Hadamard-source parity-branch edge is satisfied by the honest lift. -/
theorem hadPEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) (i : Fin (sHadE S))
    (f : LongCodeInput (sHadE S)) (j : Fin 3) :
    SatisfiesEdge (hadLiftAssign σ) (hadPEdge e i f j) := by
  have hz0 : triple (hadLiftAssign σ (HadGVar.ZP e (i, f))) 0 =
      Acode (hadSigmaHonest e σ) f := by
    simp only [hadLiftAssign]
    rw [triple_packTriple, ite_eq_left rfl]
  have hz1 : triple (hadLiftAssign σ (HadGVar.ZP e (i, f))) 1 =
      Acode (hadSigmaHonest e σ) (addBasis i f) := by
    simp only [hadLiftAssign]
    rw [triple_packTriple, ite_eq_right (by decide), ite_eq_left rfl]
  have hz2 : triple (hadLiftAssign σ (HadGVar.ZP e (i, f))) 2 =
      hadSigmaHonest e σ i := by
    simp only [hadLiftAssign]
    rw [triple_packTriple, ite_eq_right (by decide), ite_eq_right (by decide)]
  simp only [SatisfiesEdge, hadPEdge, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rw [hz0, hz1, hz2, parityPred]
    have := dictator_parity (hadSigmaHonest e σ) i f
    rw [decide_eq_true_eq, this]
  · by_cases h0 : j = 0
    · subst h0
      refine ⟨isBit_hadLift_L e σ _, ?_⟩
      rw [hz0]
      have hap := hadAedge_apply e (hadLiftAssign σ) f
      show Acode (hadSigmaHonest e σ) f =
        xor (sgn (hadPsiE e.rel) f) (bitOfVal (hadLiftAssign σ (hadLocVar e f)))
      rw [← hap, hadAedge_lift e σ hsat]
    · by_cases h1 : j = 1
      · subst h1
        simp only [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)]
        refine ⟨isBit_hadLift_L e σ _, ?_⟩
        rw [hz1]
        have hap := hadAedge_apply e (hadLiftAssign σ) (addBasis i f)
        show Acode (hadSigmaHonest e σ) (addBasis i f) =
          xor (sgn (hadPsiE e.rel) (addBasis i f))
            (bitOfVal (hadLiftAssign σ (hadLocVar e (addBasis i f))))
        rw [← hap, hadAedge_lift e σ hsat]
      · have h2 : j = 2 := by omega
        subst h2
        simp only [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
        rw [hz2, ← bitOfVal_hadXVar_lift e σ i]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The Hadamard-source witness edge is satisfied by the honest lift whenever
the source edge is satisfied. -/
theorem hadWEdge_sat_lift (e : ConstraintEdge V S) (σ : Assignment V S)
    (hsat : SatisfiesEdge σ e) :
    SatisfiesEdge (hadLiftAssign σ) (hadWEdge e) := by
  rw [hadWEdge_sat_iff]
  exact ⟨(σ e.fst, σ e.snd), hsat⟩

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Completeness for the unbalanced Hadamard-source gadget. -/
theorem hadGadgetGraph_sat_lift (σ : Assignment V S) (e : ConstraintEdge V S)
    (hsat : SatisfiesEdge σ e) :
    (hadGadgetGraph e).Satisfies (hadLiftAssign σ) := by
  intro c hc
  simp only [hadGadgetGraph, Multiset.mem_add] at hc
  rcases hc with (hc | hc) | hc
  · rw [hadTEdges, Multiset.mem_map] at hc
    obtain ⟨⟨r, j⟩, _, rfl⟩ := hc
    exact hadTEdge_sat_lift e σ hsat r j
  · rw [hadPEdges, Multiset.mem_map] at hc
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := hc
    exact hadPEdge_sat_lift e σ hsat i f j
  · rw [Multiset.mem_singleton] at hc
    subst hc
    exact hadWEdge_sat_lift e σ hsat

/-! ### Balanced Hadamard-source branch definitions -/

/-- The number `D_T` of coins of the Appendix-B test on the packed Hadamard-source
coordinates; the parity-branch edges are replicated `D_T` times. -/
def hadBranchDenT (S : Type v) [Fintype S] [DecidableEq S] : ℕ :=
  Fintype.card (BCoin (sHadE S))

/-- The number `D_P = sHadE S · |LongCodeInput (sHadE S)|` of parity-branch coin pairs
`(i, f)`; the test-branch edges are replicated `D_P` times. -/
def hadBranchDenP (S : Type v) [Fintype S] [DecidableEq S] : ℕ :=
  Fintype.card (Fin (sHadE S)) * Fintype.card (LongCodeInput (sHadE S))

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem sHadE_pos : 0 < sHadE S := by
  unfold sHadE
  have hne : Nonempty (HadPairCoord S) := ⟨Sum.inl (fun _ => false)⟩
  exact Fintype.card_pos

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBranchDenT_pos : 0 < hadBranchDenT S := by
  unfold hadBranchDenT
  exact Fintype.card_pos

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBranchDenP_pos : 0 < hadBranchDenP S := by
  unfold hadBranchDenP
  have hfin : 0 < Fintype.card (Fin (sHadE S)) := by
    rw [Fintype.card_fin]
    exact sHadE_pos (S := S)
  exact Nat.mul_pos hfin Fintype.card_pos

/-- The test-branch edges `hadTEdges e`, each repeated `hadBranchDenP S` times. -/
noncomputable def hadBalancedTEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
  replicateMultiset (hadBranchDenP S) (hadTEdges e)

/-- The parity-branch edges `hadPEdges e`, each repeated `hadBranchDenT S` times. -/
noncomputable def hadBalancedPEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
  replicateMultiset (hadBranchDenT S) (hadPEdges e)

/-- The source witness edge `hadWEdge e`, repeated `2 · D_T · D_P` times. -/
noncomputable def hadBalancedWEdges (e : ConstraintEdge V S) :
    Multiset (ConstraintEdge (HadGVar V S) (Fin 8)) :=
  Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge e)

/-- The balanced Hadamard-source §7 gadget graph for source edge `e`: the union of the
replicated test-branch, parity-branch and witness edges. -/
noncomputable def hadBalancedGadgetGraph (e : ConstraintEdge V S) :
    ConstraintGraph (HadGVar V S) (Fin 8) where
  edges := hadBalancedTEdges e + hadBalancedPEdges e + hadBalancedWEdges e

/-- The edge count `8 · D_T · D_P` of the balanced Hadamard-source gadget. -/
def hadBalancedGadgetEdgesCount (S : Type v) [Fintype S] [DecidableEq S] : ℕ :=
  8 * hadBranchDenT S * hadBranchDenP S

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBalancedGadgetEdgesCount_pos : 0 < hadBalancedGadgetEdgesCount S := by
  unfold hadBalancedGadgetEdgesCount
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) hadBranchDenT_pos) hadBranchDenP_pos

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBalancedTEdges_card (e : ConstraintEdge V S) :
    Multiset.card (hadBalancedTEdges e) =
      3 * hadBranchDenT S * hadBranchDenP S := by
  rw [hadBalancedTEdges, replicateMultiset_card, hadTEdges_card]
  unfold hadBranchDenT
  ring

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBalancedPEdges_card (e : ConstraintEdge V S) :
    Multiset.card (hadBalancedPEdges e) =
      3 * hadBranchDenT S * hadBranchDenP S := by
  rw [hadBalancedPEdges, replicateMultiset_card, hadPEdges_card]
  unfold hadBranchDenT hadBranchDenP
  ring

omit [Fintype V] [DecidableEq V] [Nonempty S] in
theorem hadBalancedWEdges_card (e : ConstraintEdge V S) :
    Multiset.card (hadBalancedWEdges e) = 2 * hadBranchDenT S * hadBranchDenP S := by
  rw [hadBalancedWEdges, Multiset.card_replicate]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The balanced Hadamard-source gadget has exactly `8 * D_T * D_P` edges. -/
theorem hadBalancedGadgetGraph_numEdges (e : ConstraintEdge V S) :
    (hadBalancedGadgetGraph e).numEdges = hadBalancedGadgetEdgesCount S := by
  unfold ConstraintGraph.numEdges hadBalancedGadgetGraph hadBalancedGadgetEdgesCount
  rw [Multiset.card_add, Multiset.card_add, hadBalancedTEdges_card,
    hadBalancedPEdges_card, hadBalancedWEdges_card]
  ring

/-! ### Balanced Hadamard-source unsat-count bounds -/

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The balanced Hadamard-source gadget's unsat-count splits by branch. -/
theorem hadBalancedGadgetGraph_unsatCount_split (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    (hadBalancedGadgetGraph e).unsatCount τ' =
      Multiset.card ((hadBalancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((hadBalancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) +
      Multiset.card ((hadBalancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges hadBalancedGadgetGraph
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_add, Multiset.card_add]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Balanced `T`-branch count bound: `hadBranchDenP S` times the number of rejecting coins
is at most the number of unsatisfied edges among `hadBalancedTEdges e`. -/
theorem hadBalancedTEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    hadBranchDenP S * (ConcreteAppendixBTest (sHadE S)).rejectCount (hadAedge e τ') ≤
      Multiset.card ((hadBalancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  rw [hadBalancedTEdges, replicateMultiset_filter_card]
  exact Nat.mul_le_mul_left (hadBranchDenP S) (hadTEdges_unsat_ge e τ')

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Balanced parity-branch count bound: `hadBranchDenT S` times the number of failing parity
pairs is at most the number of unsatisfied edges among `hadBalancedPEdges e`. -/
theorem hadBalancedPEdges_unsat_ge (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    hadBranchDenT S *
        (Finset.univ.filter (fun p : Fin (sHadE S) × LongCodeInput (sHadE S) =>
          parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)).card ≤
      Multiset.card ((hadBalancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) := by
  rw [hadBalancedPEdges, replicateMultiset_filter_card]
  exact Nat.mul_le_mul_left (hadBranchDenT S) (hadPEdges_unsat_ge e τ')

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Empty source relations make all duplicated Hadamard-source witness edges
unsatisfied. -/
theorem hadBalancedWEdges_unsatCount_of_rel_empty (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (hempty : e.rel = ∅) :
    Multiset.card ((hadBalancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) =
      2 * hadBranchDenT S * hadBranchDenP S := by
  have hwfail : ¬ SatisfiesEdge τ' (hadWEdge e) := by
    rw [hadWEdge_sat_iff]
    rw [hempty]
    simp
  unfold hadBalancedWEdges
  have hfilter :
      (Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge e)).filter
          (fun f => ¬ SatisfiesEdge τ' f) =
        Multiset.replicate (2 * hadBranchDenT S * hadBranchDenP S) (hadWEdge e) := by
    apply Multiset.filter_eq_self.mpr
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    exact hwfail
  rw [hfilter, Multiset.card_replicate]

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Empty source relations force a constant witness rejection block. -/
theorem two_mul_hadBranchDen_le_hadBalancedGadgetGraph_unsatCount_of_rel_empty
    (e : ConstraintEdge V S) (τ' : Assignment (HadGVar V S) (Fin 8))
    (hempty : e.rel = ∅) :
    2 * hadBranchDenT S * hadBranchDenP S ≤ (hadBalancedGadgetGraph e).unsatCount τ' := by
  rw [hadBalancedGadgetGraph_unsatCount_split,
    hadBalancedWEdges_unsatCount_of_rel_empty e τ' hempty]
  omega

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- The balanced Hadamard-source duplicated branches contribute
`2 * D_T * D_P * modifiedRejectProb`. -/
theorem hadBalancedGadgetGraph_unsatCount_ge_modified (e : ConstraintEdge V S)
    (τ' : Assignment (HadGVar V S) (Fin 8)) :
    2 * (hadBranchDenT S : ℝ) * (hadBranchDenP S : ℝ) *
      modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) (hadSigmaE e τ') (hadAedge e τ')
      ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := by
  classical
  set D1N : ℕ := hadBranchDenT S with hD1N
  set D2N : ℕ := hadBranchDenP S with hD2N
  set D1 : ℝ := (D1N : ℝ) with hD1
  set D2 : ℝ := (D2N : ℝ) with hD2
  set uT : ℝ := (Multiset.card
    ((hadBalancedTEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huT
  set uP : ℝ := (Multiset.card
    ((hadBalancedPEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)) : ℝ) with huP
  have hTbridge := hadBalancedTEdges_unsat_ge e τ'
  have hPbridge := hadBalancedPEdges_unsat_ge e τ'
  have hcardR : Fintype.card (ConcreteAppendixBTest (sHadE S)).R =
      Fintype.card (BCoin (sHadE S)) := rfl
  have hcardRR : (Fintype.card (ConcreteAppendixBTest (sHadE S)).R : ℝ) =
      (hadBranchDenT S : ℝ) := by
    rw [hcardR]
    rfl
  have hcardP : (Fintype.card (Fin (sHadE S)) : ℝ) *
      (Fintype.card (LongCodeInput (sHadE S)) : ℝ) =
      (hadBranchDenP S : ℝ) := by
    unfold hadBranchDenP
    norm_num
  have hRP : D2 * D1 *
      (ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') ≤ uT := by
    have hTcount : ((hadBranchDenP S *
        (ConcreteAppendixBTest (sHadE S)).rejectCount (hadAedge e τ')) : ℝ) ≤ uT := by
      rw [huT]
      exact_mod_cast hTbridge
    have hRP_eq : D2 * D1 *
        (ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') =
          ((hadBranchDenP S *
            (ConcreteAppendixBTest (sHadE S)).rejectCount (hadAedge e τ')) : ℝ) := by
      rw [LongCodeTest.rejectProb, hD1, hD2, hD1N, hD2N]
      rw [hcardRR]
      have hden : (hadBranchDenT S : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (hadBranchDenT_pos (S := S))
      field_simp [hden]
    rw [hRP_eq]
    exact hTcount
  have hPR : D1 * D2 * parityReject (hadSigmaE e τ') (hadAedge e τ') ≤ uP := by
    have hPcount : ((hadBranchDenT S *
        (Finset.univ.filter (fun p : Fin (sHadE S) × LongCodeInput (sHadE S) =>
          parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)).card) : ℝ) ≤ uP := by
      rw [huP]
      exact_mod_cast hPbridge
    have hPR_eq : D1 * D2 * parityReject (hadSigmaE e τ') (hadAedge e τ') =
        ((hadBranchDenT S *
          (Finset.univ.filter (fun p : Fin (sHadE S) × LongCodeInput (sHadE S) =>
            parityCheck (hadSigmaE e τ') (hadAedge e τ') p.1 p.2 = false)).card) : ℝ) := by
      rw [parityReject, hD1, hD2, hD1N, hD2N]
      rw [hcardP]
      have hden : (hadBranchDenP S : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (hadBranchDenP_pos (S := S))
      field_simp [hden]
    rw [hPR_eq]
    exact hPcount
  have hsplit := hadBalancedGadgetGraph_unsatCount_split e τ'
  have hge : uT + uP ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := by
    rw [hsplit]
    push_cast
    linarith [Nat.zero_le (Multiset.card
      ((hadBalancedWEdges e).filter (fun f => ¬ SatisfiesEdge τ' f)))]
  have hmod : modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) (hadSigmaE e τ') (hadAedge e τ')
      = (1 / 2) * ((ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        parityReject (hadSigmaE e τ') (hadAedge e τ')) := by
    rw [modifiedRejectProb]
    ring
  rw [hmod]
  have halg : 2 * D1 * D2 *
      ((1 / 2) * ((ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        parityReject (hadSigmaE e τ') (hadAedge e τ'))) =
      D2 * D1 * (ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        D1 * D2 * parityReject (hadSigmaE e τ') (hadAedge e τ') := by
    ring
  have hmain : 2 * (hadBranchDenT S : ℝ) * (hadBranchDenP S : ℝ) *
      ((1 / 2) * ((ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        parityReject (hadSigmaE e τ') (hadAedge e τ'))) =
      D2 * D1 * (ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        D1 * D2 * parityReject (hadSigmaE e τ') (hadAedge e τ') := by
    rw [hD1, hD2, hD1N, hD2N]
    ring
  rw [hmain]
  calc
    D2 * D1 * (ConcreteAppendixBTest (sHadE S)).rejectProb (hadAedge e τ') +
        D1 * D2 * parityReject (hadSigmaE e τ') (hadAedge e τ')
        ≤ uT + uP := by
          linarith [hRP, hPR]
    _ ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := hge

/-! ### Constant rejection probability -/

/-- The soundness factor `min (1/4) (min (c/8) (1/32) / 4)` of the balanced
Hadamard-source gadget, where `c` is the Appendix-B soundness constant.  It does not depend
on the source alphabet. -/
noncomputable def hadBalancedBeta (c : ℝ) : ℝ :=
  min (1 / 4) (min (c / 8) ((1 / 8 : ℝ) / 4) / 4)

omit [DecidableEq V] [Nonempty S] in
theorem hadBalancedBeta_pos {c : ℝ} (hc : 0 < c) :
    0 < hadBalancedBeta c := by
  unfold hadBalancedBeta
  apply lt_min
  · norm_num
  · apply div_pos
    · apply lt_min
      · positivity
      · norm_num
    · norm_num

omit [Fintype V] [DecidableEq V] [Nonempty S] in
/-- Completeness for the balanced Hadamard-source gadget follows from the
unbalanced completeness theorem. -/
theorem hadBalancedGadgetGraph_sat_lift (σ : Assignment V S) (e : ConstraintEdge V S)
    (hsat : SatisfiesEdge σ e) :
    (hadBalancedGadgetGraph e).Satisfies (hadLiftAssign σ) := by
  intro c hc
  simp only [hadBalancedGadgetGraph, Multiset.mem_add] at hc
  have hbase : c ∈ (hadGadgetGraph e).edges := by
    change c ∈ hadTEdges e + hadPEdges e + ({hadWEdge e} : Multiset _)
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton]
    rcases hc with (hc | hc) | hc
    · exact Or.inl (Or.inl (mem_of_mem_replicateMultiset hc))
    · exact Or.inl (Or.inr (mem_of_mem_replicateMultiset hc))
    · have hcw : c = hadWEdge e := Multiset.eq_of_mem_replicate hc
      exact Or.inr hcw
  exact hadGadgetGraph_sat_lift σ e hsat c hbase

omit [Fintype V] [DecidableEq V] in
/-- Per-edge rejection bound for the balanced Hadamard-source gadget.  Assume the
Appendix-B soundness bound `hsound`: every folded word `A` tested against a source word `σ`
that is `δ`-far from all satisfying points of `ψ` is rejected with probability at least
`min (c/8) (δ/4)`.  If the nearest-Hadamard decoding `hadDecodeVal τ'` violates the source
edge `e`, then at least a `hadBalancedBeta c` fraction of the gadget edges of `e` are violated
by `τ'`.  If `e.rel = ∅` the witness edges alone suffice; otherwise the packed source word is
`1/8`-far from every satisfying point. -/
theorem hadBalancedGadget_reject_lb {c : ℝ}
    (hsound : ∀ (ψ : LongCodeInput (sHadE S)) (σ : Fin (sHadE S) → Bool)
        (A : LongCodeWord (sHadE S)),
      Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ a : Fin (sHadE S) → Bool, ψ a = true → δ ≤ rdistBits σ a) →
        min (c / 8) (δ / 4) ≤ modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) σ A)
    (τ' : Assignment (HadGVar V S) (Fin 8)) (e : ConstraintEdge V S)
    (hfail : ¬ SatisfiesEdge (hadDecodeVal τ') e) :
    hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ) ≤
      ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := by
  classical
  let D : ℝ := ((hadBranchDenT S * hadBranchDenP S : ℕ) : ℝ)
  have hD0 : 0 ≤ D := by
    unfold D
    positivity
  have hEdges : (hadBalancedGadgetEdgesCount S : ℝ) = 8 * D := by
    unfold hadBalancedGadgetEdgesCount D
    norm_num
    ring
  rcases Finset.eq_empty_or_nonempty e.rel with hempty | hne
  · have hw := two_mul_hadBranchDen_le_hadBalancedGadgetGraph_unsatCount_of_rel_empty
      e τ' hempty
    have hwR : 2 * D ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := by
      have hwR' : ((2 * hadBranchDenT S * hadBranchDenP S : ℕ) : ℝ) ≤
          ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := by
        exact_mod_cast hw
      rw [show 2 * D = ((2 * hadBranchDenT S * hadBranchDenP S : ℕ) : ℝ) from by
        unfold D
        norm_num
        ring]
      exact hwR'
    have hb : hadBalancedBeta c ≤ 1 / 4 := by
      unfold hadBalancedBeta
      exact min_le_left _ _
    calc
      hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ)
          = hadBalancedBeta c * (8 * D) := by rw [hEdges]
      _ ≤ (1 / 4 : ℝ) * (8 * D) := by
          exact mul_le_mul_of_nonneg_right hb (by nlinarith)
      _ = 2 * D := by ring
      _ ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := hwR
  · have hfold : Folded (hadPsiE e.rel) (hadAedge e τ') := hadAedge_folded e τ' hne
    have hfar := hadSigmaE_far_of_decode_fail e τ' hfail
    have hδ0 : 0 ≤ (1 / 8 : ℝ) := by norm_num
    have hδ1 : (1 / 8 : ℝ) ≤ 1 := by norm_num
    have hmodlb := hsound (hadPsiE e.rel) (hadSigmaE e τ') (hadAedge e τ') hfold
      (1 / 8) hδ0 hδ1 hfar
    have hcount := hadBalancedGadgetGraph_unsatCount_ge_modified e τ'
    have hb : hadBalancedBeta c ≤
        modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) (hadSigmaE e τ') (hadAedge e τ') /
          4 := by
      have hb0 : hadBalancedBeta c ≤ min (c / 8) ((1 / 8 : ℝ) / 4) / 4 := by
        unfold hadBalancedBeta
        exact min_le_right _ _
      nlinarith
    calc
      hadBalancedBeta c * (hadBalancedGadgetEdgesCount S : ℝ)
          = hadBalancedBeta c * (8 * D) := by rw [hEdges]
      _ ≤ (modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) (hadSigmaE e τ')
            (hadAedge e τ') / 4) * (8 * D) := by
          exact mul_le_mul_of_nonneg_right hb (by nlinarith)
      _ = 2 * (hadBranchDenT S : ℝ) * (hadBranchDenP S : ℝ) *
            modifiedRejectProb (ConcreteAppendixBTest (sHadE S)) (hadSigmaE e τ')
              (hadAedge e τ') := by
          unfold D
          push_cast
          ring
      _ ≤ ((hadBalancedGadgetGraph e).unsatCount τ' : ℝ) := hcount

/-- The balanced Hadamard-source §7 long-code list-decoder tester, with rejection factor
`hadBalancedBeta c` for the FKN-derived Appendix-B soundness constant `c`, independent of the
source alphabet. -/
noncomputable def hadamardSourceLongCodeListDecoderTester (hFKN : FKN_FirstTwoLevels) :
    ConstraintGraph.ListDecoderTester V S (HadGVar V S) (Fin 8) :=
  let c := appendixBStrongSoundnessConstant hFKN
  let hc : 0 < c := appendixBStrongSoundnessConstant_pos hFKN
  let hsound := concrete_modifiedReject_lb_full_explicit (s := sHadE S) hFKN
  listDecoderTesterOfRejectionBound
    (V := V) (S := S) (V' := HadGVar V S) (S0 := Fin 8)
    (fun e => hadBalancedGadgetGraph e)
    (hadBalancedGadgetEdgesCount S)
    hadBalancedGadgetEdgesCount_pos
    (fun e => hadBalancedGadgetGraph_numEdges e)
    hadLiftAssign
    hadBalancedGadgetGraph_sat_lift
    hadDecodeVal
    (hadBalancedBeta c)
    (hadBalancedBeta_pos hc)
    (fun τ' e hfail => hadBalancedGadget_reject_lb hsound τ' e hfail)

end LongCode
end
end PCP.Dinur
