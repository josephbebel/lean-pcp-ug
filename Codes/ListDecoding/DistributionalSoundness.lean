import Codes.ListDecoding.DecoderCertificate

/-!
# The list-decoder error bound

This file proves the union bound shared by the list-decoding soundness arguments of
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via modular
composition*: the probability that a list decoder cannot select a unique good candidate, or that
the selected good candidate's local-disagreement event occurs, is at most
`listError + #bad · δBad + #(ordered good pairs) · μ + #good · δLocal`.
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace ExternalIngredients
namespace ListDecoderCertificate
open Probability

variable {Rand Candidate Symbol : Type*}
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ListDecoderCertificate Rand Candidate Symbol)

/-- The bottom event: the test accepts while the prover value misses every good candidate
(`E1`), or two distinct good candidates match the prover value (`E2`). -/
def bottomCandidateEvent (Good : Finset Candidate) (R : Rand) : Prop :=
  (C.accepts R ∧ ListSoundness.missesGood Good C.observed C.candidateValue R) ∨
    ListSoundness.multipleGoodMatch Good C.observed C.candidateValue R

/--
List-decoder union bound: the bottom event or a good candidate's local-bad event has probability
at most `listError + #bad · δBad + #(ordered good pairs) · μ + #good · δLocal`.

In the Reed–Muller application, `Candidate` indexes global low-degree polynomials, `hAgree`
comes from the Reed–Muller distance, `hBad` from the low-degree soundness check, and `hLocal` from
local consistency.
-/
theorem listDecoderError_bound
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
    (hAgree : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j →
      eventProb (fun R : Rand => C.candidateValue i R = C.candidateValue j R) ≤ μ)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun R : Rand =>
        bottomCandidateEvent C Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ C.listError +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * μ +
            (Good.card : ℝ) * δLocal := by
  have hbot :
      eventProb (fun R : Rand => bottomCandidateEvent C Good R) ≤
        C.listError +
          (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
            (Good.offDiag.card : ℝ) * μ := by
    simpa [bottomCandidateEvent] using
      ListSoundness.accepting_missesGood_or_multipleGoodMatch_prob_le
        C.accepts Good C.observed C.candidateValue C.outsideListBound hBad hAgree
  have hlocal := ListSoundness.goodIndexedEvent_prob_le_card_mul Good LocalBad hLocal
  have hor := eventProb_or_le
    (fun R : Rand => bottomCandidateEvent C Good R)
    (fun R : Rand => ListSoundness.goodIndexedEvent Good LocalBad R)
  nlinarith

/--
List-decoder union bound with a uniform count bound: if `L` bounds both the bad and the good
candidate counts and `L²` bounds the ordered good pairs, and `δBad, μ, δLocal ≥ 0`, then the
error is at most

`listError + L δBad + L² μ + L δLocal`.
-/
theorem listDecoderError_bound_of_budget
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad μ δLocal L : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤ δBad)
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
      ≤ C.listError + L * δBad + L ^ 2 * μ + L * δLocal := by
  have hmain := C.listDecoderError_bound Good LocalBad hBad hAgree hLocal
  have hbad :
      (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad ≤ L * δBad :=
    mul_le_mul_of_nonneg_right hBadCard hδBad_nonneg
  have hpair : (Good.offDiag.card : ℝ) * μ ≤ L ^ 2 * μ :=
    mul_le_mul_of_nonneg_right hPairCard hμ_nonneg
  have hlocal : (Good.card : ℝ) * δLocal ≤ L * δLocal :=
    mul_le_mul_of_nonneg_right hGoodCard hδLocal_nonneg
  nlinarith

end ListDecoderCertificate
end ExternalIngredients

end

end Codes
