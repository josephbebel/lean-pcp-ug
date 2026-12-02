import Codes.ReedMuller.DistributionalSoundness

/-!
# Reed–Muller list-decoder error bound for sampled points

`Codes.ReedMuller.DistributionalSoundness` proves the Reed–Muller list-decoder union bound when the
random string is the queried point `x : K^n`. Low-degree tests usually have a larger random string
`R` with a queried point `point R`. This file proves the same bound assuming that the
distribution of `point R` gives every event at most its uniform probability on `K^n`
(`hPointMarginal`), which is what the Reed–Muller distance bound needs.
-/

namespace Codes
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

variable {K Rand Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand] [Fintype Candidate] [DecidableEq Candidate]

/--
Reed–Muller list-decoder union bound for a finite sampler `R ↦ point R` whose point distribution
gives every event at most its uniform probability: the error is at most
`listError + #bad · δBad + #(ordered good pairs) · d / |K| + #good · δLocal`.
-/
theorem sampledListDecoderError_bound
    {n d : ℕ}
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate K)
    (point : Rand → Fin n → K)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad δLocal : ℝ}
    (hValue :
      ∀ i R, C.candidateValue i R = MvPolynomial.eval (point R) (poly i))
    (hPointMarginal :
      ∀ E : (Fin n → K) → Prop,
        eventProb (fun R : Rand => E (point R)) ≤ eventProb E)
    (hDegree : ∀ i : Candidate, i ∈ Good → (poly i).totalDegree ≤ d)
    (hPoly_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j → poly i ≠ poly j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ C.listError +
        (Fintype.card {i : Candidate // i ∉ Good} : ℝ) * δBad +
          (Good.offDiag.card : ℝ) * ((d : ℝ) / (Fintype.card K : ℝ)) +
            (Good.card : ℝ) * δLocal := by
  refine C.listDecoderError_bound Good LocalBad hBad ?_ hLocal
  intro i j hi hj hij
  have hdist := distance_eventProb_le
    (K := K) (n := n) (d := d)
    (P := poly i) (Q := poly j)
    (hPoly_ne i j hi hj hij) (hDegree i hi) (hDegree j hj)
  have hevent :
      (fun R : Rand => C.candidateValue i R = C.candidateValue j R) =
        (fun R : Rand =>
          MvPolynomial.eval (point R) (poly i) =
            MvPolynomial.eval (point R) (poly j)) := by
    funext R
    rw [hValue i R, hValue j R]
  rw [hevent]
  exact (hPointMarginal
    (fun x : Fin n → K => MvPolynomial.eval x (poly i) = MvPolynomial.eval x (poly j))).trans
      hdist

/--
`sampledListDecoderError_bound` with a uniform count bound `L`: the error is at most
`listError + L δBad + L² (d / |K|) + L δLocal`.
-/
theorem sampledListDecoderError_bound_of_budget
    {n d : ℕ}
    (C : ExternalIngredients.ListDecoderCertificate Rand Candidate K)
    (point : Rand → Fin n → K)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Good : Finset Candidate) (LocalBad : Candidate → Rand → Prop)
    {δBad δLocal L : ℝ}
    (hValue :
      ∀ i R, C.candidateValue i R = MvPolynomial.eval (point R) (poly i))
    (hPointMarginal :
      ∀ E : (Fin n → K) → Prop,
        eventProb (fun R : Rand => E (point R)) ≤ eventProb E)
    (hDegree : ∀ i : Candidate, i ∈ Good → (poly i).totalDegree ≤ d)
    (hPoly_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j → poly i ≠ poly j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun R : Rand => C.accepts R ∧ C.observed R = C.candidateValue i R) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : Rand =>
        C.bottomCandidateEvent Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ C.listError + L * δBad +
        L ^ 2 * ((d : ℝ) / (Fintype.card K : ℝ)) + L * δLocal := by
  refine C.listDecoderError_bound_of_budget Good LocalBad hBad ?_ hLocal
    hBadCard hGoodCard hPairCard hδBad_nonneg ?_ hδLocal_nonneg
  · intro i j hi hj hij
    have hdist := distance_eventProb_le
      (K := K) (n := n) (d := d)
      (P := poly i) (Q := poly j)
      (hPoly_ne i j hi hj hij) (hDegree i hi) (hDegree j hj)
    have hevent :
        (fun R : Rand => C.candidateValue i R = C.candidateValue j R) =
          (fun R : Rand =>
            MvPolynomial.eval (point R) (poly i) =
              MvPolynomial.eval (point R) (poly j)) := by
      funext R
      rw [hValue i R, hValue j R]
    rw [hevent]
    exact (hPointMarginal
      (fun x : Fin n → K => MvPolynomial.eval x (poly i) = MvPolynomial.eval x (poly j))).trans
        hdist
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end

end ReedMuller
end Codes
