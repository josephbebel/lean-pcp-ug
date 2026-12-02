import PCP.Composition.DistributionalSoundness
import Codes.ListDecoding.DistributionalSoundness

/-!
# List-decoder certificates as explanations for decodable PCPs

This file proves the common final step of the soundness proofs for the Hadamard and the sumcheck
decodable PCPs (dPCPs), Lemmas 6.10 and 6.15 of Dinur–Harsha–Kindler (DHK), *Polynomially low error
PCPs with polyloglog n queries via modular composition*: a list decoder for the prover's answers
yields distributional soundness in the sense of DHK Definition 3.6
(`PCP.ProjectionDPCP.DistributionalSoundness`).

The list-decoder bounds of `Codes.ListDecoding.DistributionalSoundness` control three bad events:

* `E1`: the verifier accepts while the prover value misses the selected good sublist;
* `E2`: two selected good candidates match the prover value;
* local disagreement after a unique good candidate has been selected.

From a selected good list and a valid proof attached to each good candidate, we build the
idealized random proof `fakePi(R)`. It is `⊥` on the bottom event `E1 ∪ E2` and otherwise uses a
matching good candidate. The remaining hypotheses are the paper's facts that good candidates
give valid proofs and that a disagreement of local views with the selected candidate is one of
the local-bad events.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace ExternalIngredients
namespace ListDecoderCertificate
open PCP

variable {Stmt Proof Rand Index LocalView Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
DHK's fake-proof selector for a fixed good list.

It returns `none` on the bottom event (`E1` or `E2`).  Away from that
event, if the observed prover value matches some good candidate, it chooses one
such candidate.  In accepting outcomes outside the bottom event such a candidate exists,
because otherwise the observed value misses the good list and `E1` holds.
-/
def selectedGoodCandidate (Good : Finset Candidate) (R : Rand) : Option Candidate :=
  by
    classical
    exact
      if C.bottomCandidateEvent Good R then
        none
      else if h : ∃ i : Candidate, i ∈ Good ∧ C.observed R = C.candidateValue i R then
        some (Classical.choose h)
      else
        none

omit [DecidableEq Candidate] in
theorem selectedGoodCandidate_some_spec
    {Good : Finset Candidate} {R : Rand} {i : Candidate}
    (hsel : selectedGoodCandidate C Good R = some i) :
    i ∈ Good ∧ C.observed R = C.candidateValue i R := by
  classical
  unfold selectedGoodCandidate at hsel
  split at hsel
  · contradiction
  next hbot =>
    split at hsel
    next hmatch =>
      injection hsel with hi
      simpa [hi] using (Classical.choose_spec hmatch)
    next hnomatch =>
      contradiction

omit [DecidableEq Candidate] in
theorem exists_selectedGoodCandidate_of_accepts_not_bottom
    {Good : Finset Candidate} {R : Rand}
    (haccept : C.accepts R)
    (hnot_bottom : ¬ C.bottomCandidateEvent Good R) :
    ∃ i : Candidate,
      selectedGoodCandidate C Good R = some i ∧
        i ∈ Good ∧ C.observed R = C.candidateValue i R := by
  classical
  by_cases hmatch : ∃ i : Candidate, i ∈ Good ∧ C.observed R = C.candidateValue i R
  · refine ⟨Classical.choose hmatch, ?_, Classical.choose_spec hmatch⟩
    simp [selectedGoodCandidate, hnot_bottom, hmatch]
  · have hmiss : ListSoundness.missesGood Good C.observed C.candidateValue R := by
      intro i hi hvalue
      exact hmatch ⟨i, hi, hvalue⟩
    exact False.elim (hnot_bottom (Or.inl ⟨haccept, hmiss⟩))

variable {C}
variable (D : ProjectionDPCP Stmt Proof Rand Index LocalView)
variable {φ : Stmt} {π : Proof}

/--
The idealized proof selected by a list-decoder certificate (DHK's fake proof `fakePi`):
`⊥` on the bottom event, and otherwise the proof attached to the selected good candidate.
-/
def dpcpExplanationFromGoodList
    (C : ListDecoderCertificate Rand Candidate Symbol)
    (D : ProjectionDPCP Stmt Proof Rand Index LocalView)
    (Good : Finset Candidate)
    (candidateProof : Candidate → Proof)
    (hGoodValid : ∀ i : Candidate, i ∈ Good → D.validProof φ (candidateProof i)) :
    D.DistributionalExplanation φ π where
  ideal := fun R =>
    match selectedGoodCandidate C Good R with
    | some i => some (candidateProof i)
    | none => none
  ideal_valid := by
    intro R πIdeal hideal
    cases hsel : selectedGoodCandidate C Good R with
    | none =>
        simp [hsel] at hideal
    | some i =>
        have hiGood : i ∈ Good :=
          (selectedGoodCandidate_some_spec (C := C) hsel).1
        simp [hsel] at hideal
        rw [← hideal]
        exact hGoodValid i hiGood

namespace ProjectionDPCP
open Probability

variable {D}

omit [DecidableEq Candidate] in
/--
Containment of the unexplained event for a fixed decoding index: if the dPCP accepts but the
fake proof does not explain the local view, then either the bottom event `E1 ∪ E2` occurred,
or a good candidate's local-disagreement event occurred.
-/
theorem unexplained_subset_bottom_or_goodIndexed_localBad
    (Good : Finset Candidate)
    (candidateProof : Candidate → Proof)
    (hGoodValid : ∀ i : Candidate, i ∈ Good → D.validProof φ (candidateProof i))
    (LocalBad : Index → Candidate → Rand → Prop)
    (hAccept :
      ∀ R : Rand, ∀ j : Index,
        D.acceptanceEvent φ π R j → C.accepts R)
    (hViewDiff :
      ∀ (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good →
          C.observed R = C.candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof i) R j →
                LocalBad j i R)
    (j : Index) :
    ∀ R : Rand,
      ¬ (dpcpExplanationFromGoodList (φ := φ) (π := π) C D
          Good candidateProof hGoodValid).explainsOrRejects R j →
        C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good (LocalBad j) R := by
  classical
  intro R hunexplained
  by_cases hbottom : C.bottomCandidateEvent Good R
  · exact Or.inl hbottom
  · have hacceptD : D.acceptanceEvent φ π R j := by
      by_contra hreject
      exact hunexplained (Or.inl hreject)
    have hacceptC : C.accepts R := hAccept R j hacceptD
    rcases exists_selectedGoodCandidate_of_accepts_not_bottom (C := C)
        (Good := Good) hacceptC hbottom with
      ⟨i, hsel, hiGood, hmatch⟩
    have hideal :
        (dpcpExplanationFromGoodList (φ := φ) (π := π) C D
          Good candidateProof hGoodValid).ideal R = some (candidateProof i) := by
      simp [dpcpExplanationFromGoodList, hsel]
    have hview_ne :
        D.localView φ π R j ≠ D.localView φ (candidateProof i) R j := by
      intro hview
      exact hunexplained (Or.inr ⟨candidateProof i, hideal, hview⟩)
    exact Or.inr
      ⟨i, hiGood, hViewDiff i R j hiGood hmatch hacceptD hview_ne⟩

/--
From a list decoder to distributional soundness, with exact counts.

For a fixed statement and proof, a list-decoder certificate together with the semantic
hypotheses (`hAccept`, `hViewDiff`, and the bounds `hBad`, `hAgree`, `hLocal`) yields an
explanation whose unexplained probability at every decoding index is at most
`listError + #bad · δBad + #(ordered good pairs) · μ + #good · δLocal`.
-/
theorem exists_dpcpExplanation_unexplained_prob_le_of_listDecoder
    (Good : Finset Candidate)
    (candidateProof : Candidate → Proof)
    (hGoodValid : ∀ i : Candidate, i ∈ Good → D.validProof φ (candidateProof i))
    (LocalBad : Index → Candidate → Rand → Prop)
    {δBad μ δLocal : ℝ}
    (hAccept :
      ∀ R : Rand, ∀ j : Index,
        D.acceptanceEvent φ π R j → C.accepts R)
    (hViewDiff :
      ∀ (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good →
          C.observed R = C.candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof i) R j →
                LocalBad j i R)
    (hBad :
      ∀ i : Candidate, i ∉ Good →
        eventProb (fun R : Rand =>
          C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
    (hAgree :
      ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
        eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal :
      ∀ j : Index, ∀ i : Candidate, i ∈ Good →
        eventProb (LocalBad j i) ≤ δLocal) :
    ∃ E : D.DistributionalExplanation φ π,
      ∀ j : Index,
        eventProb (fun R : Rand => ¬ E.explainsOrRejects R j) ≤
          C.listError +
            (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
              (Good.offDiag.card : ℝ) * μ +
                (Good.card : ℝ) * δLocal := by
  classical
  let E :=
    dpcpExplanationFromGoodList (φ := φ) (π := π) C D
      Good candidateProof hGoodValid
  refine ⟨E, ?_⟩
  intro j
  have hsubset :
      ∀ R : Rand, ¬ E.explainsOrRejects R j →
        C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good (LocalBad j) R := by
    simpa [E] using
      unexplained_subset_bottom_or_goodIndexed_localBad
        (C := C) (D := D) (φ := φ) (π := π)
        Good candidateProof hGoodValid LocalBad hAccept hViewDiff j
  have hmono := eventProb_mono hsubset
  have hbound :=
    C.listDecoderError_bound Good (LocalBad j) hBad hAgree (hLocal j)
  exact hmono.trans hbound

/--
`exists_dpcpExplanation_unexplained_prob_le_of_listDecoder` with the candidate counts replaced
by a uniform bound `L`: the unexplained probability is at most
`listError + L δBad + L² μ + L δLocal`.
-/
theorem exists_dpcpExplanation_unexplained_prob_le_of_listDecoder_budget
    (Good : Finset Candidate)
    (candidateProof : Candidate → Proof)
    (hGoodValid : ∀ i : Candidate, i ∈ Good → D.validProof φ (candidateProof i))
    (LocalBad : Index → Candidate → Rand → Prop)
    {δBad μ δLocal L : ℝ}
    (hAccept :
      ∀ R : Rand, ∀ j : Index,
        D.acceptanceEvent φ π R j → C.accepts R)
    (hViewDiff :
      ∀ (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good →
          C.observed R = C.candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof i) R j →
                LocalBad j i R)
    (hBad :
      ∀ i : Candidate, i ∉ Good →
        eventProb (fun R : Rand =>
          C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
    (hAgree :
      ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
        eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal :
      ∀ j : Index, ∀ i : Candidate, i ∈ Good →
        eventProb (LocalBad j i) ≤ δLocal)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hμ_nonneg : 0 ≤ μ)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    ∃ E : D.DistributionalExplanation φ π,
      ∀ j : Index,
        eventProb (fun R : Rand => ¬ E.explainsOrRejects R j) ≤
          C.listError + L * δBad + L ^ 2 * μ + L * δLocal := by
  classical
  let E :=
    dpcpExplanationFromGoodList (φ := φ) (π := π) C D
      Good candidateProof hGoodValid
  refine ⟨E, ?_⟩
  intro j
  have hsubset :
      ∀ R : Rand, ¬ E.explainsOrRejects R j →
        C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good (LocalBad j) R := by
    simpa [E] using
      unexplained_subset_bottom_or_goodIndexed_localBad
        (C := C) (D := D) (φ := φ) (π := π)
        Good candidateProof hGoodValid LocalBad hAccept hViewDiff j
  have hmono := eventProb_mono hsubset
  have hbound :=
    C.listDecoderError_bound_of_budget Good (LocalBad j) hBad hAgree (hLocal j)
      hBadCard hGoodCard hPairCard hδBad_nonneg hμ_nonneg hδLocal_nonneg
  exact hmono.trans hbound

/--
Distributional soundness in the sense of DHK Definition 3.6 from a family of list-decoder
certificates.

This is the common final step of the soundness proofs for the Hadamard and sumcheck dPCPs: for
every purported proof, the hypotheses provide the candidate list, the good sublist, the valid
proofs of good candidates, and the local-disagreement events. If the error
`listError + #bad · δBad + #(ordered good pairs) · μ + #good · δLocal` is at most `δ` for every
proof, the dPCP is distributionally sound with error `δ`.
-/
theorem distributionalSoundness_of_listDecoderCertificate_family
    (C : Stmt → Proof → ListDecoderCertificate Rand Candidate Symbol)
    (Good : Stmt → Proof → Finset Candidate)
    (candidateProof : Stmt → Proof → Candidate → Proof)
    (LocalBad : Stmt → Proof → Index → Candidate → Rand → Prop)
    {δ δBad μ δLocal : ℝ}
    (hGoodValid :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → D.validProof φ (candidateProof φ π i))
    (hAccept :
      ∀ (φ : Stmt) (π : Proof) (R : Rand) (j : Index),
        D.acceptanceEvent φ π R j → (C φ π).accepts R)
    (hViewDiff :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good φ π →
          (C φ π).observed R = (C φ π).candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof φ π i) R j →
                LocalBad φ π j i R)
    (hBad :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (fun R : Rand =>
          (C φ π).accepts R ∧
            (C φ π).observed R = (C φ π).candidateValue i R) ≤ δBad)
    (hAgree :
      ∀ (φ : Stmt) (π : Proof) (i j : Candidate),
        i ∈ Good φ π → j ∈ Good φ π → i ≠ j →
          eventProb (fun R : Rand =>
            (C φ π).candidateValue i R = (C φ π).candidateValue j R) ≤ μ)
    (hLocal :
      ∀ (φ : Stmt) (π : Proof) (j : Index) (i : Candidate),
        i ∈ Good φ π → eventProb (LocalBad φ π j i) ≤ δLocal)
    (hBudget :
      ∀ (φ : Stmt) (π : Proof),
        (C φ π).listError +
            (Fintype.card {i : Candidate // i ∉ Good φ π} : ℝ) * δBad +
              ((Good φ π).offDiag.card : ℝ) * μ +
                ((Good φ π).card : ℝ) * δLocal ≤ δ) :
    D.DistributionalSoundness δ := by
  intro φ π
  rcases exists_dpcpExplanation_unexplained_prob_le_of_listDecoder
      (C := C φ π) (D := D) (φ := φ) (π := π)
      (Good := Good φ π)
      (candidateProof := candidateProof φ π)
      (hGoodValid := hGoodValid φ π)
      (LocalBad := LocalBad φ π)
      (hAccept := hAccept φ π)
      (hViewDiff := hViewDiff φ π)
      (hBad := hBad φ π)
      (hAgree := hAgree φ π)
      (hLocal := hLocal φ π) with
    ⟨E, hE⟩
  exact ⟨E, fun j => (hE j).trans (hBudget φ π)⟩

/--
`distributionalSoundness_of_listDecoderCertificate_family` with the candidate counts replaced by
a uniform list-size bound `L`: if `listError + L δBad + L² μ + L δLocal ≤ δ`, the dPCP is
distributionally sound with error `δ`.
-/
theorem distributionalSoundness_of_listDecoderCertificate_family_budget
    (C : Stmt → Proof → ListDecoderCertificate Rand Candidate Symbol)
    (Good : Stmt → Proof → Finset Candidate)
    (candidateProof : Stmt → Proof → Candidate → Proof)
    (LocalBad : Stmt → Proof → Index → Candidate → Rand → Prop)
    {δ δBad μ δLocal L : ℝ}
    (hGoodValid :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate),
        i ∈ Good φ π → D.validProof φ (candidateProof φ π i))
    (hAccept :
      ∀ (φ : Stmt) (π : Proof) (R : Rand) (j : Index),
        D.acceptanceEvent φ π R j → (C φ π).accepts R)
    (hViewDiff :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate) (R : Rand) (j : Index),
        i ∈ Good φ π →
          (C φ π).observed R = (C φ π).candidateValue i R →
            D.acceptanceEvent φ π R j →
              D.localView φ π R j ≠ D.localView φ (candidateProof φ π i) R j →
                LocalBad φ π j i R)
    (hBad :
      ∀ (φ : Stmt) (π : Proof) (i : Candidate), i ∉ Good φ π →
        eventProb (fun R : Rand =>
          (C φ π).accepts R ∧
            (C φ π).observed R = (C φ π).candidateValue i R) ≤ δBad)
    (hAgree :
      ∀ (φ : Stmt) (π : Proof) (i j : Candidate),
        i ∈ Good φ π → j ∈ Good φ π → i ≠ j →
          eventProb (fun R : Rand =>
            (C φ π).candidateValue i R = (C φ π).candidateValue j R) ≤ μ)
    (hLocal :
      ∀ (φ : Stmt) (π : Proof) (j : Index) (i : Candidate),
        i ∈ Good φ π → eventProb (LocalBad φ π j i) ≤ δLocal)
    (hBadCard :
      ∀ (φ : Stmt) (π : Proof),
        (Fintype.card {i : Candidate // i ∉ Good φ π} : ℝ) ≤ L)
    (hGoodCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).card : ℝ) ≤ L)
    (hPairCard :
      ∀ (φ : Stmt) (π : Proof), ((Good φ π).offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hμ_nonneg : 0 ≤ μ)
    (hδLocal_nonneg : 0 ≤ δLocal)
    (hBudget :
      ∀ (φ : Stmt) (π : Proof),
        (C φ π).listError + L * δBad + L ^ 2 * μ + L * δLocal ≤ δ) :
    D.DistributionalSoundness δ := by
  intro φ π
  rcases exists_dpcpExplanation_unexplained_prob_le_of_listDecoder_budget
      (C := C φ π) (D := D) (φ := φ) (π := π)
      (Good := Good φ π)
      (candidateProof := candidateProof φ π)
      (hGoodValid := hGoodValid φ π)
      (LocalBad := LocalBad φ π)
      (hAccept := hAccept φ π)
      (hViewDiff := hViewDiff φ π)
      (hBad := hBad φ π)
      (hAgree := hAgree φ π)
      (hLocal := hLocal φ π)
      (hBadCard := hBadCard φ π)
      (hGoodCard := hGoodCard φ π)
      (hPairCard := hPairCard φ π)
      (hδBad_nonneg := hδBad_nonneg)
      (hμ_nonneg := hμ_nonneg)
      (hδLocal_nonneg := hδLocal_nonneg) with
    ⟨E, hE⟩
  exact ⟨E, fun j => (hE j).trans (hBudget φ π)⟩

end ProjectionDPCP

end ListDecoderCertificate
end ExternalIngredients

end

end Codes
