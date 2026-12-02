import PCP.DHK.ExternalIngredients

/-!
# Union bound for the distributional soundness of the Hadamard verifier

The finite union-bound step in the proof of DHK Lemma 6.10 (Dinur–Harsha–Kindler, distributional
soundness of the Hadamard decoder). The substantive ingredients are hypotheses:

* a parametric list certificate for the linearity test
  (`ParametricHadamardLinearityListCertificate`);
* a bound `δBad` on accepting while matching a candidate outside the good sublist;
* a bound `μ` on the agreement of two distinct good candidates;
* a bound `δLocal` on the local-view disagreement event of each good candidate.

From them the file proves the error bound

`listError + badCandidates * δBad + goodPairs * μ + goodCandidates * δLocal`

(`hadamardError_bound`) and its form with a common bound `L` on the list sizes.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace ExternalIngredients
namespace ParametricHadamardLinearityListCertificate
open Codes Probability

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ParametricHadamardLinearityListCertificate Rand Candidate Symbol)

/-- The event in which the decoder outputs `⊥`: the verifier accepts and the observed symbol
matches no good candidate, or it matches two distinct good candidates. -/
def bottomCandidateEvent (Good : Finset Candidate) (R : Rand) : Prop :=
  (C.accepts R ∧ ListSoundness.missesGood Good C.observed C.candidateValue R) ∨
    ListSoundness.multipleGoodMatch Good C.observed C.candidateValue R

/--
The union bound of DHK Lemma 6.10: the probability of the `⊥` event or of a local-bad event for
some good candidate is at most
`C δ + #bad · δBad + #(ordered good pairs) · μ + #good · δLocal`.

`LocalBad i R` is the event that the good candidate `i` explains the point query but the local
view disagrees with that candidate.
-/
theorem hadamardError_bound
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun R : Rand =>
        bottomCandidateEvent C Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ C.constant * C.delta +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * μ +
            (Good.card : ℝ) * δLocal := by
  have hbot :
      eventProb (fun R : Rand => bottomCandidateEvent C Good R) ≤
        C.constant * C.delta +
          (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
            (Good.offDiag.card : ℝ) * μ := by
    simpa [bottomCandidateEvent] using C.botEvent_bound Good hBad hAgree
  have hlocal := ListSoundness.goodIndexedEvent_prob_le_card_mul Good LocalBad hLocal
  have hor := eventProb_or_le
    (fun R : Rand => bottomCandidateEvent C Good R)
    (fun R : Rand => ListSoundness.goodIndexedEvent Good LocalBad R)
  nlinarith

/--
The bound of `hadamardError_bound` when `L` bounds the number of bad candidates and of good
candidates and `L²` bounds the number of ordered good pairs:

`C δ + L δBad + L² μ + L δLocal`.
-/
theorem hadamardError_bound_of_budget
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal L : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hμ_nonneg : 0 ≤ μ)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : Rand =>
        bottomCandidateEvent C Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ C.constant * C.delta + L * δBad + L ^ 2 * μ + L * δLocal := by
  have hmain := C.hadamardError_bound Good LocalBad hBad hAgree hLocal
  have hbad :
      (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad ≤ L * δBad :=
    mul_le_mul_of_nonneg_right hBadCard hδBad_nonneg
  have hpair : (Good.offDiag.card : ℝ) * μ ≤ L ^ 2 * μ :=
    mul_le_mul_of_nonneg_right hPairCard hμ_nonneg
  have hlocal : (Good.card : ℝ) * δLocal ≤ L * δLocal :=
    mul_le_mul_of_nonneg_right hGoodCard hδLocal_nonneg
  nlinarith

end ParametricHadamardLinearityListCertificate
end ExternalIngredients

end

end PCP.DHK
