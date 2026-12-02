import PCP.Verifier.Basic
import PCP.Composition.Soundness

/-!
# Query reduction from a bipartite LDRC

This module formalizes the finite soundness argument of the query-reduction theorem of
Moshkovitz–Raz (*Two Query PCP with Sub-Constant Error*, Theorem 15): a low-error PCP composed
with a bipartite LDRC (locally decode/reject code) yields a two-query projection verifier whose
soundness is at most the LDRC error plus a union bound over the short decoded list.

The LDRC is taken here as an abstract structure `BipartiteLDRC` with soundness and completeness
properties; constructing one (the paper's Theorem 14, from Reed–Muller and Hadamard readers) is
not part of this file. The theorems below show that such an LDRC suffices.
-/

namespace PCP
section

noncomputable section

open scoped BigOperators

namespace QueryReduction

variable {Stmt Proof NewProof BaseRand CheckRand Candidate : Type*}
variable [Fintype BaseRand] [Fintype CheckRand] [Fintype Candidate]

/--
An abstract bipartite LDRC for query reduction.

`BaseRand` is the randomness of the original PCP and `CheckRand` the extra randomness of the
LDRC.  The structure records the LDRC's acceptance predicate `accepts`, its reader-error event
`readerError`, and the map `candidateProof` sending an encoded proof and a list index to a proof
of the original PCP (the decoded list).  The soundness property `SoundnessAgainst` says that on
acceptance either a reader error occurred or one member of the decoded list is accepted by the
original PCP on the same base random string.
-/
structure BipartiteLDRC
    (Stmt Proof NewProof BaseRand CheckRand Candidate : Type*)
    [Fintype BaseRand] [Fintype CheckRand] where
  accepts : Stmt → NewProof → BaseRand × CheckRand → Prop
  readerError : Stmt → NewProof → BaseRand × CheckRand → Prop
  candidateProof : Stmt → NewProof → Candidate → Proof

namespace BipartiteLDRC
open Probability

variable (C : BipartiteLDRC Stmt Proof NewProof BaseRand CheckRand Candidate)

/-- The reduced verifier, with randomness `BaseRand × CheckRand`: it accepts exactly when the
LDRC accepts, and every proof of `φ` counts as valid exactly when the base verifier `V` has a
valid proof of `φ`. -/
def toPCP (V : PCPVerifier Stmt Proof BaseRand) :
    PCPVerifier Stmt NewProof (BaseRand × CheckRand) where
  accepts := C.accepts
  validProof := fun φ _π => V.HasValidProof φ

/--
Soundness of the LDRC relative to a base verifier.

The first conjunct is the list-decoding implication of Moshkovitz–Raz: on acceptance, either
a reader error occurs or a decoded candidate is accepted by the base verifier. The second is the
bound `εLDRC` on the reader-error probability.
-/
def SoundnessAgainst (V : PCPVerifier Stmt Proof BaseRand) (εLDRC : ℝ) : Prop :=
  (∀ (φ : Stmt) (encoded : NewProof) (ω : BaseRand × CheckRand),
      C.accepts φ encoded ω →
        C.readerError φ encoded ω ∨
          ∃ i : Candidate, V.accepts φ (C.candidateProof φ encoded i) ω.1) ∧
    ∀ (φ : Stmt) (encoded : NewProof),
      eventProb (fun ω : BaseRand × CheckRand => C.readerError φ encoded ω) ≤ εLDRC

/--
Perfect completeness of the LDRC relative to a base verifier.

If the original verifier has an always-accepting proof for `φ`, then the LDRC
has an encoded proof accepted for every base/check random string.
-/
def CompletenessOneAgainst (V : PCPVerifier Stmt Proof BaseRand) : Prop :=
  (∀ φ : Stmt,
    (∃ π : Proof, ∀ R : BaseRand, V.accepts φ π R) →
      ∃ encoded : NewProof, ∀ ω : BaseRand × CheckRand, C.accepts φ encoded ω)

/-- Adding an independent dummy coordinate preserves a first-coordinate event. -/
theorem eventProb_prod_fst_eq [Nonempty CheckRand] (E : BaseRand → Prop) :
    eventProb (fun ω : BaseRand × CheckRand => E ω.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro R
  by_cases hR : E R
  · unfold Probability.avg
    have hcard : (Fintype.card CheckRand : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hR, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hR, Probability.avg]

/--
The decoded-list event has probability at most list-size times the base PCP
soundness. This is the finite union bound over the short list in the proof of Moshkovitz–Raz
Theorem 15.
-/
theorem decodedList_accept_prob_le_card_mul
    [Nonempty CheckRand]
    (V : PCPVerifier Stmt Proof BaseRand)
    (C : BipartiteLDRC Stmt Proof NewProof BaseRand CheckRand Candidate)
    {εBase : ℝ}
    (hV : V.Soundness εBase)
    {φ : Stmt} (hno : ¬ V.HasValidProof φ) (encoded : NewProof) :
    eventProb
        (fun ω : BaseRand × CheckRand =>
          ∃ i : Candidate, V.accepts φ (C.candidateProof φ encoded i) ω.1)
      ≤ (Fintype.card Candidate : ℝ) * εBase := by
  classical
  have hUnion :=
    eventProb_exists_le_sum
      (Ω := BaseRand × CheckRand) (ι := Candidate)
      (fun i ω => V.accepts φ (C.candidateProof φ encoded i) ω.1)
  have hEach :
      ∀ i : Candidate,
        eventProb
            (fun ω : BaseRand × CheckRand =>
              V.accepts φ (C.candidateProof φ encoded i) ω.1) ≤ εBase := by
    intro i
    have hprod :
        eventProb
            (fun ω : BaseRand × CheckRand =>
              V.accepts φ (C.candidateProof φ encoded i) ω.1) =
          eventProb
            (fun R : BaseRand => V.accepts φ (C.candidateProof φ encoded i) R) :=
      eventProb_prod_fst_eq (CheckRand := CheckRand)
        (fun R : BaseRand => V.accepts φ (C.candidateProof φ encoded i) R)
    rw [hprod]
    simpa [PCPVerifier.acceptanceProb] using
      hV φ hno (C.candidateProof φ encoded i)
  have hsum :
      (∑ i : Candidate,
        eventProb
          (fun ω : BaseRand × CheckRand =>
            V.accepts φ (C.candidateProof φ encoded i) ω.1))
        ≤ ∑ _i : Candidate, εBase :=
    Finset.sum_le_sum fun i _hi => hEach i
  calc
    eventProb
        (fun ω : BaseRand × CheckRand =>
          ∃ i : Candidate, V.accepts φ (C.candidateProof φ encoded i) ω.1)
        ≤
      ∑ i : Candidate,
        eventProb
          (fun ω : BaseRand × CheckRand =>
            V.accepts φ (C.candidateProof φ encoded i) ω.1) := hUnion
    _ ≤ ∑ _i : Candidate, εBase := hsum
    _ = (Fintype.card Candidate : ℝ) * εBase := by
      simp [Finset.sum_const, nsmul_eq_mul]

/--
Soundness of the reduced verifier from LDRC soundness and base PCP soundness.

This is the query-reduction inequality of Moshkovitz–Raz Theorem 15:

`Pr[reduced accepts] ≤ εLDRC + |list| * εBase`.
-/
theorem soundness_of_LDRC
    [Nonempty NewProof] [Nonempty CheckRand]
    (V : PCPVerifier Stmt Proof BaseRand)
    (C : BipartiteLDRC Stmt Proof NewProof BaseRand CheckRand Candidate)
    {εBase εLDRC εFinal : ℝ}
    (hV : V.Soundness εBase)
    (hC : SoundnessAgainst C V εLDRC)
    (hbudget : εLDRC + (Fintype.card Candidate : ℝ) * εBase ≤ εFinal) :
    (C.toPCP V).Soundness εFinal := by
  classical
  intro φ hnoReduced encoded
  have hnoBase : ¬ V.HasValidProof φ := by
    intro hbase
    exact hnoReduced ⟨Classical.ofNonempty, hbase⟩
  let Decoded : BaseRand × CheckRand → Prop :=
    fun ω => ∃ i : Candidate, V.accepts φ (C.candidateProof φ encoded i) ω.1
  have hcover :
      ∀ ω : BaseRand × CheckRand,
        C.accepts φ encoded ω → C.readerError φ encoded ω ∨ Decoded ω := by
    intro ω hacc
    exact (hC.1 φ encoded ω hacc)
  have hsubset :
      eventProb (fun ω : BaseRand × CheckRand => C.accepts φ encoded ω) ≤
        eventProb (fun ω : BaseRand × CheckRand =>
          C.readerError φ encoded ω ∨ Decoded ω) :=
    eventProb_mono hcover
  have hor :
      eventProb (fun ω : BaseRand × CheckRand =>
          C.readerError φ encoded ω ∨ Decoded ω) ≤
        eventProb (fun ω : BaseRand × CheckRand => C.readerError φ encoded ω) +
          eventProb Decoded :=
    by
      have h :=
        eventProb_union3_le
          (Ω := BaseRand × CheckRand)
          (Bad := fun ω : BaseRand × CheckRand =>
            C.readerError φ encoded ω ∨ Decoded ω)
          (A := fun ω : BaseRand × CheckRand => C.readerError φ encoded ω)
          (B := Decoded)
          (C := fun _ω : BaseRand × CheckRand => False)
          (by
            intro ω hω
            rcases hω with hreader | hdecoded
            · exact Or.inl hreader
            · exact Or.inr (Or.inl hdecoded))
      simpa using h
  have hreader :
      eventProb (fun ω : BaseRand × CheckRand => C.readerError φ encoded ω) ≤ εLDRC :=
    hC.2 φ encoded
  have hdecoded :
      eventProb Decoded ≤ (Fintype.card Candidate : ℝ) * εBase :=
    decodedList_accept_prob_le_card_mul V C hV hnoBase encoded
  calc
    (C.toPCP V).acceptanceProb φ encoded
        =
      eventProb (fun ω : BaseRand × CheckRand => C.accepts φ encoded ω) := rfl
    _ ≤ eventProb (fun ω : BaseRand × CheckRand =>
          C.readerError φ encoded ω ∨ Decoded ω) := hsubset
    _ ≤ eventProb (fun ω : BaseRand × CheckRand => C.readerError φ encoded ω) +
          eventProb Decoded := hor
    _ ≤ εLDRC + (Fintype.card Candidate : ℝ) * εBase :=
      add_le_add hreader hdecoded
    _ ≤ εFinal := hbudget

set_option linter.unusedSectionVars false

/--
Completeness of the reduced verifier from base perfect completeness and the
LDRC completeness property.
-/
theorem completenessOne_of_LDRC
    (V : PCPVerifier Stmt Proof BaseRand)
    (C : BipartiteLDRC Stmt Proof NewProof BaseRand CheckRand Candidate)
    (hV : V.CompletenessOne)
    (hC : CompletenessOneAgainst C V) :
    (C.toPCP V).CompletenessOne := by
  intro φ hvalidReduced
  rcases hvalidReduced with ⟨_encoded0, hbaseValid⟩
  rcases hV φ hbaseValid with ⟨π, hπ⟩
  exact hC φ ⟨π, hπ⟩

set_option linter.unusedSectionVars true

/--
Query reduction (finite form of Moshkovitz–Raz Theorem 15).

Given a complete/sound base PCP and an LDRC with complete encoding and
list-decoding soundness, the reduced verifier is complete and has soundness
bounded by `εLDRC + |Candidate| * εBase`.
-/
theorem queryReduction_from_LDRC
    [Nonempty NewProof] [Nonempty CheckRand]
    (V : PCPVerifier Stmt Proof BaseRand)
    (C : BipartiteLDRC Stmt Proof NewProof BaseRand CheckRand Candidate)
    {εBase εLDRC εFinal : ℝ}
    (hVcomplete : V.CompletenessOne)
    (hVsound : V.Soundness εBase)
    (hCcomplete : CompletenessOneAgainst C V)
    (hCsound : SoundnessAgainst C V εLDRC)
    (hbudget : εLDRC + (Fintype.card Candidate : ℝ) * εBase ≤ εFinal) :
    (C.toPCP V).CompletenessOne ∧ (C.toPCP V).Soundness εFinal :=
  ⟨completenessOne_of_LDRC V C hVcomplete hCcomplete,
    soundness_of_LDRC V C hVsound hCsound hbudget⟩

end BipartiteLDRC

end QueryReduction

end

end
end PCP
