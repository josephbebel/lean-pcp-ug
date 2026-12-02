import Codes.ListDecoding.Soundness

/-!
# Finite list-decoder certificates

This file defines `ListDecoderCertificate`, the finite candidate list that the Hadamard
linearity test and the low-degree test of Dinur–Harsha–Kindler (DHK), *Polynomially low error
PCPs with polyloglog n queries via modular composition*, supply to their soundness proofs, and
proves the bound on the event `E1` (the verifier accepts while the prover value misses the good
sublist).
-/

namespace Codes

open scoped BigOperators

noncomputable section

namespace ExternalIngredients
open Probability

variable {Rand Candidate Symbol : Type*}

/--
The output of a list-decoding test (DHK Lemma 6.11, the Hadamard linearity test, and Lemma 6.7,
the low-degree test): a finite list of candidates indexed by `Candidate`, with value
`candidateValue i R` at random string `R`, such that the test accepts while the observed prover
value `observed R` misses every candidate with probability at most `listError`
(`outsideListBound`), and the list has at most `listSizeBudget` elements.
-/
structure ListDecoderCertificate
    (Rand Candidate Symbol : Type*) [Fintype Rand] [Fintype Candidate] where
  accepts : Rand → Prop
  observed : Rand → Symbol
  candidateValue : Candidate → Rand → Symbol
  listError : ℝ
  listSizeBudget : ℝ
  outsideListBound :
    eventProb (fun R : Rand =>
      accepts R ∧ ListSoundness.missesAll observed candidateValue R) ≤ listError
  card_bound : (Fintype.card Candidate : ℝ) ≤ listSizeBudget

namespace ListDecoderCertificate

variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

variable (C : ListDecoderCertificate Rand Candidate Symbol)

/--
The `E1` bound for a list-decoder certificate and a good sublist: the probability of accepting
while the prover value misses every good candidate is at most
`listError + #bad · δBad`, where `δBad` bounds the probability of accepting and matching a
single bad candidate.
-/
theorem missesGood_bound (Good : Finset Candidate) {δBad : ℝ}
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad) :
    eventProb (fun R : Rand =>
        C.accepts R ∧ ListSoundness.missesGood Good C.observed C.candidateValue R) ≤
      C.listError + (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad := by
  exact ListSoundness.accepting_missesGood_prob_le_listError_add_badSum
    C.accepts Good C.observed C.candidateValue C.outsideListBound hBad

end ListDecoderCertificate

end ExternalIngredients

end

end Codes
