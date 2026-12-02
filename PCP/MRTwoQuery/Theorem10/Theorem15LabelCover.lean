import PCP.MRTwoQuery.LDRC
import PCP.Verifier.Query
import PCP.EncodedLabelCover.Projection
import Probability.Events.Averaging
import Probability.Events.ProductConditioning

/-!
# Filtering an LDRC Label-Cover instance by a base verifier (Theorem 15 of Moshkovitz–Raz)

This file composes a binary bipartite LDRC (locally decode/reject code) with a base PCP verifier,
as in the proof of Theorem 10 via Theorem 15 of Moshkovitz and Raz, "Two Query PCP with
Sub-Constant Error".

The projection `BinaryBipartiteLDRC.toProjectionLabelCoverMultigraph` of `PCP.MRTwoQuery.LDRC`
does not refer to the base verifier: every assignment of messages satisfies it, whether or not the
3SAT instance is satisfiable. Given a `Section15QueryAlignment` identifying LDRC tuples with the
verifier's random strings, `filteredMultigraph` additionally requires on each edge that the base
verifier accept the local view read off the LDRC label at the aligned random string.

## Main results

* `filteredMultigraph_leftRegular`, `filteredMultigraph_rightRegular`: the filtered instance is
  biregular with the LDRC's degrees.
* `filteredMultigraph_completelySatisfiable`: if the verifier accepts a fixed proof on every
  random string, the filtered instance is completely satisfiable.
* `filteredMultigraph_valueAtMost`: if `φ` has no valid proof, the filtered instance has value at
  most `C.soundnessConstant * δ + C.quality.listMax.bound δ * ε`. A labeling satisfying a filtered
  edge either decodes to a verifier-accepted proof from the LDRC's short candidate list, or lies in
  the LDRC's rare event of matching while disagreeing with every candidate. The first event is
  bounded by the verifier's soundness on each random string, transported along the regular fibers
  of `edgeRand`, and a union bound over the candidates; the second by the LDRC's `soundness`
  field.
-/

namespace PCP.MRTwoQuery
section



noncomputable section

/-- The Label-Cover multigraph's `satFrac` agrees with `Probability.eventProb`: both are the same
filtered-cardinality ratio, up to the proof-irrelevant choice of `Decidable` instance. -/
theorem satFrac_eq_eventProb {A B Edge LabelA LabelB : Type*} [Fintype Edge] [DecidableEq LabelB]
    (I : PCP.ProjectionLabelCoverMultigraph A B Edge LabelA LabelB)
    (L : PCP.ProjectionLabelCoverMultigraph.Labeling A B LabelA LabelB) :
    I.satFrac L = Probability.eventProb (I.SatisfiesEdge L) := by
  classical
  unfold PCP.ProjectionLabelCoverMultigraph.satFrac
  rw [Probability.eventProb_eq_filter_card_div,
    Finset.filter_congr_decidable (Finset.univ : Finset Edge) (I.SatisfiesEdge L)
      (Classical.decPred (I.SatisfiesEdge L))]

variable {Stmt : Type*} {proofSize answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  [DecidableEq Rand]
variable (V : PCP.QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) (φ : Stmt)
variable {n k N : ℕ} {tuple : Fin N → Fin k → Fin n}
variable (C : BinaryBipartiteLDRC n k N tuple)

/--
The alignment between a `BinaryBipartiteLDRC` and a base verifier `V` with `queryCount` queries at
a fixed statement `φ`: an equivalence `tupleRand` between the LDRC's `N` tuples and the verifier's
random strings, and equivalences grouping the `k = queryCount * answerBits` tuple positions into
`queryCount` blocks of `answerBits` bits, such that (`tuple_eq`) the tuple aligned with a random
string reads exactly the proof positions the verifier queries on that random string.
-/
structure Section15QueryAlignment (C : BinaryBipartiteLDRC n k N tuple) where
  /-- Each of the `N` LDRC tuples is aligned with exactly one verifier random string. -/
  tupleRand : Fin N ≃ Rand
  /-- Group the `k` LDRC output positions into `queryCount` query blocks of `answerBits` bits. -/
  groupEquiv : Fin k ≃ Fin queryCount × Fin answerBits
  /-- Flatten a `(proof position, bit)` pair into the LDRC's flat `n`-bit index. -/
  posEquiv : Fin proofSize × Fin answerBits ≃ Fin n
  /-- The LDRC tuple, regrouped by query block, reads exactly the proof position the base
  verifier queries for the aligned random string. -/
  tuple_eq :
    ∀ (i : Fin N) (q : Fin queryCount) (β : Fin answerBits),
      tuple i (groupEquiv.symm (q, β)) = posEquiv (V.query φ (tupleRand i) q, β)

variable {V φ C}

/-- The equivalence between `answerBits`-bit boolean strings and the verifier's answer
alphabet `Fin (2 ^ answerBits)`. -/
def boolFunEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

namespace Section15QueryAlignment

variable (align : Section15QueryAlignment V φ C)

/-- The verifier random string aligned with a given LDRC edge. -/
def edgeRand (e : C.Edge) : Rand :=
  align.tupleRand (C.tupleIndex e)

/-- The candidate local view the base verifier would see, read directly off an LDRC label's
`eval` bits (independent of any particular assignment). -/
def localViewFromEval (sigmaA : C.SigmaA) (e : C.Edge) : Fin queryCount → Fin (2 ^ answerBits) :=
  fun q => boolFunEquivFin answerBits (fun β => C.eval e sigmaA (align.groupEquiv.symm (q, β)))

/-- Bit-blast a candidate `n`-bit message into a candidate proof table for the base verifier. -/
def bitBlast (x : Fin n → Bool) : PCP.QueryProof proofSize answerBits :=
  fun p => boolFunEquivFin answerBits (fun β => x (align.posEquiv (p, β)))

/-- Inverse of `bitBlast`: read a candidate `n`-bit message off a proof table. -/
def unblast (π : PCP.QueryProof proofSize answerBits) : Fin n → Bool :=
  fun j => (boolFunEquivFin answerBits).symm (π (align.posEquiv.symm j).1) (align.posEquiv.symm j).2

omit [DecidableEq Rand] in
@[simp] theorem bitBlast_unblast (π : PCP.QueryProof proofSize answerBits) :
    align.bitBlast (align.unblast π) = π := by
  funext p
  unfold bitBlast unblast
  have hfun : (fun β : Fin answerBits => (boolFunEquivFin answerBits).symm (π p) β) =
      (boolFunEquivFin answerBits).symm (π p) := rfl
  calc
    boolFunEquivFin answerBits
        (fun β => (boolFunEquivFin answerBits).symm
          (π (align.posEquiv.symm (align.posEquiv (p, β))).1)
          (align.posEquiv.symm (align.posEquiv (p, β))).2)
        = boolFunEquivFin answerBits
            (fun β => (boolFunEquivFin answerBits).symm (π p) β) := by
          simp [align.posEquiv.symm_apply_apply]
    _ = boolFunEquivFin answerBits ((boolFunEquivFin answerBits).symm (π p)) := by
          rw [hfun]
    _ = π p := (boolFunEquivFin answerBits).apply_symm_apply (π p)

omit [DecidableEq Rand] in
/-- If a message `x` agrees with the LDRC label on all `k` tuple positions of edge `e`, then the
local view read off the label equals the base verifier's local view of the proof `bitBlast x` at
the random string aligned with `e`. -/
theorem acceptLocal_localViewFromEval_eq
    (e : C.Edge) (sigmaA : C.SigmaA) (x : Fin n → Bool)
    (hagree : ∀ j : Fin k, C.eval e sigmaA j = x (tuple (C.tupleIndex e) j)) :
    align.localViewFromEval sigmaA e =
      V.localView φ (align.bitBlast x) (align.edgeRand e) := by
  funext q
  unfold localViewFromEval bitBlast edgeRand PCP.QueryPCPVerifier.localView
  congr 1
  funext β
  rw [hagree (align.groupEquiv.symm (q, β)), align.tuple_eq (C.tupleIndex e) q β]

omit [DecidableEq Rand] in
/-- Each fiber of `edgeRand` has `C.tupleMultiplicity` edges. The statement uses `Nat.card`, which
takes no `Fintype` instance, because the instance on the fiber subtype differs from the one in
`C.tupleIndex_regular`; convert with `Nat.card_eq_fintype_card`. -/
theorem edgeRand_regular (R : Rand) :
    Nat.card {e : C.Edge // align.edgeRand e = R} = C.tupleMultiplicity := by
  classical
  let := C.fintypeEdge
  have hequiv :
      {e : C.Edge // align.edgeRand e = R} ≃
        {e : C.Edge // C.tupleIndex e = align.tupleRand.symm R} := by
    refine Equiv.subtypeEquivRight fun e => ?_
    unfold edgeRand
    constructor
    · intro h; rw [← h, Equiv.symm_apply_apply]
    · intro h; rw [h, Equiv.apply_symm_apply]
  rw [Nat.card_congr hequiv,
    Nat.card_eq_fintype_card (α := {e : C.Edge // C.tupleIndex e = align.tupleRand.symm R})]
  exact C.tupleIndex_regular _

end Section15QueryAlignment

open Section15QueryAlignment

open Classical in
/-- The base-verifier-filtered Label-Cover projection: an edge's LDRC projection is exposed
only when the base verifier would also locally accept the LDRC-eval local view at the edge's
aligned random string. -/
def filteredMultigraph (align : Section15QueryAlignment V φ C) (hN : 0 < N) :
    PCP.ProjectionLabelCoverMultigraph C.A C.B C.Edge C.SigmaA C.SigmaB where
  left := C.left
  right := C.right
  project := fun e sigmaA =>
    if V.acceptLocal φ (align.edgeRand e) (align.localViewFromEval sigmaA e)
    then C.project e sigmaA
    else none
  edge_nonempty := C.edge_nonempty_of_tupleCount_pos hN

omit [DecidableEq Rand] in
/-- The filtered multigraph is left-regular with the LDRC's own left degree: filtering only
changes `project`, not `left`. -/
theorem filteredMultigraph_leftRegular
    (align : Section15QueryAlignment V φ C) (hN : 0 < N) :
    @PCP.ProjectionLabelCoverMultigraph.LeftRegular
      C.A C.B C.Edge C.SigmaA C.SigmaB C.fintypeEdge C.decEqA
      (filteredMultigraph align hN) C.leftDegree :=
  C.leftDegree_eq

omit [DecidableEq Rand] in
/-- The filtered multigraph is right-regular with the LDRC's own right degree. -/
theorem filteredMultigraph_rightRegular
    (align : Section15QueryAlignment V φ C) (hN : 0 < N) :
    @PCP.ProjectionLabelCoverMultigraph.RightRegular
      C.A C.B C.Edge C.SigmaA C.SigmaB C.fintypeEdge C.decEqB
      (filteredMultigraph align hN) C.rightDegree :=
  C.rightDegree_eq

omit [DecidableEq Rand] in
/-- Completeness: if the base verifier accepts a fixed proof `π` on every random string (for
instance when `φ` has a valid proof and `V` has perfect completeness), the filtered multigraph is
completely satisfiable. The labeling comes from the LDRC's completeness at the message
`align.unblast π`, and `acceptLocal_localViewFromEval_eq` shows it passes the verifier filter. -/
theorem filteredMultigraph_completelySatisfiable
    (align : Section15QueryAlignment V φ C) (hN : 0 < N)
    (hcomp : ∃ π : PCP.QueryProof proofSize answerBits, ∀ R : Rand, V.accepts φ π R) :
    (filteredMultigraph align hN).CompletelySatisfiable := by
  classical
  obtain ⟨π, hπ⟩ := hcomp
  obtain ⟨CA, CB, hC⟩ := C.completeness (align.unblast π)
  refine ⟨(CA, CB), fun e => ?_⟩
  have hproj := (hC e).1
  have hagree := (hC e).2
  have hacc : V.acceptLocal φ (align.edgeRand e) (align.localViewFromEval (CA (C.left e)) e) := by
    rw [align.acceptLocal_localViewFromEval_eq e (CA (C.left e)) (align.unblast π) hagree,
      align.bitBlast_unblast π]
    exact hπ (align.edgeRand e)
  show (filteredMultigraph align hN).project e (CA (C.left e)) = some (CB (C.right e))
  simp only [filteredMultigraph, hacc, ite_true, hproj]

/-- Soundness: if `φ` has no valid proof, `V` has soundness error `ε ≥ 0`, and
`C.quality.deltaMin ≤ δ < 1`, then the filtered multigraph has value at most
`C.soundnessConstant * δ + C.quality.listMax.bound δ * ε`. A filtered-satisfied edge either
decodes to a verifier-accepted candidate from the LDRC's candidate list (`Decoded`), or lies in
the LDRC's event of matching while disagreeing with every candidate (`BadLDRC`). `Decoded` is
bounded by the verifier's soundness on each random string along the regular fibers of
`align.edgeRand` and a union bound over the at most `listMax.bound δ` candidates; `BadLDRC` is
bounded by the LDRC's `soundness` field. -/
theorem filteredMultigraph_valueAtMost
    (align : Section15QueryAlignment V φ C) (hN : 0 < N)
    (hunsat : ¬ V.HasValidProof φ) {ε : ℝ} (hε : 0 ≤ ε) (hVsound : V.Soundness ε)
    {δ : ℝ} (hδ : C.quality.deltaMin ≤ δ) (hδlt : δ < 1) :
    @PCP.ProjectionLabelCoverMultigraph.ValueAtMost
      C.A C.B C.Edge C.SigmaA C.SigmaB C.fintypeEdge (Classical.typeDecidableEq C.SigmaB)
      (filteredMultigraph align hN)
      (C.soundnessConstant * δ + C.quality.listMax.bound δ * ε) := by
  classical
  let := C.fintypeEdge
  intro L
  obtain ⟨CA, CB⟩ := L
  rw [satFrac_eq_eventProb]
  obtain ⟨messages, hlen, hLDRC⟩ := C.soundness CB hδ hδlt
  set BadLDRC : C.Edge → Prop := fun e =>
    C.project e (CA (C.left e)) = some (CB (C.right e)) ∧
      ∀ x, x ∈ messages → ∃ j : Fin k, C.eval e (CA (C.left e)) j ≠ x (tuple (C.tupleIndex e) j)
    with hBadLDRC_def
  set Decoded : C.Edge → Prop := fun e =>
    ∃ x ∈ messages, V.accepts φ (align.bitBlast x) (align.edgeRand e)
    with hDecoded_def
  have hcover : ∀ e, (filteredMultigraph align hN).SatisfiesEdge (CA, CB) e →
      BadLDRC e ∨ Decoded e := by
    intro e he
    have he' : (filteredMultigraph align hN).project e (CA (C.left e)) = some (CB (C.right e)) :=
      he
    by_cases hacc :
        V.acceptLocal φ (align.edgeRand e) (align.localViewFromEval (CA (C.left e)) e)
    · simp only [filteredMultigraph, hacc, ite_true] at he'
      by_cases hdec :
          ∃ x ∈ messages, ∀ j : Fin k,
            C.eval e (CA (C.left e)) j = x (tuple (C.tupleIndex e) j)
      · obtain ⟨x, hxmem, hxagree⟩ := hdec
        refine Or.inr ⟨x, hxmem, ?_⟩
        rw [PCP.QueryPCPVerifier.accepts,
          ← align.acceptLocal_localViewFromEval_eq e (CA (C.left e)) x hxagree]
        exact hacc
      · refine Or.inl ⟨he', fun x hxmem => ?_⟩
        by_contra hcon
        push Not at hcon
        exact hdec ⟨x, hxmem, hcon⟩
    · simp only [filteredMultigraph, hacc, ite_false] at he'
      exact absurd he' (by simp)
  have hBadLDRC_le : Probability.eventProb BadLDRC ≤ C.soundnessConstant * δ := hLDRC CA
  have hreg : ∀ R : Rand,
      Fintype.card {e : C.Edge // align.edgeRand e = R} = C.tupleMultiplicity := by
    intro R
    rw [← Nat.card_eq_fintype_card]
    exact align.edgeRand_regular R
  have hDecoded_le : Probability.eventProb Decoded ≤ C.quality.listMax.bound δ * ε := by
    have hDecoded_eq : Decoded = fun e : C.Edge => ∃ i : Fin messages.length,
        V.accepts φ (align.bitBlast (messages.get i)) (align.edgeRand e) := by
      funext e
      exact propext List.exists_mem_iff_get
    rw [hDecoded_eq]
    calc
      Probability.eventProb (fun e : C.Edge => ∃ i : Fin messages.length,
            V.accepts φ (align.bitBlast (messages.get i)) (align.edgeRand e))
          ≤ ∑ i : Fin messages.length,
              Probability.eventProb (fun e : C.Edge =>
                V.accepts φ (align.bitBlast (messages.get i)) (align.edgeRand e)) :=
            Probability.eventProb_exists_le_sum _
      _ ≤ ∑ _i : Fin messages.length, ε := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              Probability.eventProb (fun e : C.Edge =>
                    V.accepts φ (align.bitBlast (messages.get i)) (align.edgeRand e))
                  ≤ Probability.eventProb (fun R : Rand =>
                      V.accepts φ (align.bitBlast (messages.get i)) R) :=
                    Probability.eventProb_comp_le_of_fiber_card_const align.edgeRand _ hreg
              _ = V.acceptanceProb φ (align.bitBlast (messages.get i)) := rfl
              _ ≤ ε := hVsound φ hunsat (align.bitBlast (messages.get i))
      _ = (messages.length : ℝ) * ε := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ C.quality.listMax.bound δ * ε := mul_le_mul_of_nonneg_right hlen hε
  have hUnion :
      Probability.eventProb ((filteredMultigraph align hN).SatisfiesEdge (CA, CB)) ≤
        C.soundnessConstant * δ + C.quality.listMax.bound δ * ε +
          Probability.eventProb (fun _ : C.Edge => False) :=
    Probability.eventProb_union3_le_of_bounds
      (A := BadLDRC) (B := Decoded) (C := fun _ : C.Edge => False)
      (fun e he => (hcover e he).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
      hBadLDRC_le hDecoded_le (le_refl _)
  simpa using hUnion

end

end
end PCP.MRTwoQuery
