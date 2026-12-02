import Codes.ListDecoding.DistributionalSoundness
import Codes.ReedMuller.Distance

/-!
# Reed–Muller list-decoder error bound

This file specializes the list-decoder union bound of
`Codes.ListDecoding.DistributionalSoundness` (from the soundness arguments of Dinur–Harsha–Kindler
(DHK), *Polynomially low error PCPs with polyloglog n queries via modular composition*) to
candidates that are evaluations of polynomials of total degree at most `d` at a uniform point of
`K^n`. The pair-collision term is bounded by the Reed–Muller distance theorem
`distance_eventProb_le`.
-/

namespace Codes
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

variable {K Candidate : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Candidate] [DecidableEq Candidate]

/--
Reed–Muller list-decoder union bound.

The random string is a uniform point of `K^n`, and the good candidates are evaluations of
distinct polynomials of total degree at most `d`. The bottom event or a good candidate's local-bad
event then has probability at most
`listError + #bad · δBad + #(ordered good pairs) · d / |K| + #good · δLocal`.
-/
theorem listDecoderError_bound
    {n d : ℕ}
    (C : ExternalIngredients.ListDecoderCertificate (Fin n → K) Candidate K)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Good : Finset Candidate) (LocalBad : Candidate → (Fin n → K) → Prop)
    {δBad δLocal : ℝ}
    (hValue : ∀ i x, C.candidateValue i x = MvPolynomial.eval x (poly i))
    (hDegree : ∀ i : Candidate, i ∈ Good → (poly i).totalDegree ≤ d)
    (hPoly_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j → poly i ≠ poly j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun x : Fin n → K => C.accepts x ∧ C.observed x = C.candidateValue i x) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal) :
    eventProb (fun x : Fin n → K =>
        C.bottomCandidateEvent Good x ∨
          ListSoundness.goodIndexedEvent Good LocalBad x)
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
      (fun x : Fin n → K => C.candidateValue i x = C.candidateValue j x) =
        (fun x : Fin n → K =>
          MvPolynomial.eval x (poly i) = MvPolynomial.eval x (poly j)) := by
    funext x
    rw [hValue i x, hValue j x]
  rw [hevent]
  exact hdist

/--
Reed–Muller list-decoder union bound with a uniform count bound `L` (on the bad and good
candidate counts, with `L²` bounding the ordered good pairs):

`listError + L δBad + L² (d / |K|) + L δLocal`.
-/
theorem listDecoderError_bound_of_budget
    {n d : ℕ}
    (C : ExternalIngredients.ListDecoderCertificate (Fin n → K) Candidate K)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Good : Finset Candidate) (LocalBad : Candidate → (Fin n → K) → Prop)
    {δBad δLocal L : ℝ}
    (hValue : ∀ i x, C.candidateValue i x = MvPolynomial.eval x (poly i))
    (hDegree : ∀ i : Candidate, i ∈ Good → (poly i).totalDegree ≤ d)
    (hPoly_ne : ∀ i j : Candidate, i ∈ Good → j ∈ Good → i ≠ j → poly i ≠ poly j)
    (hBad : ∀ i : Candidate, i ∉ Good →
      eventProb (fun x : Fin n → K => C.accepts x ∧ C.observed x = C.candidateValue i x) ≤
        δBad)
    (hLocal : ∀ i : Candidate, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hBadCard : (Fintype.card {i : Candidate // i ∉ Good} : ℝ) ≤ L)
    (hGoodCard : (Good.card : ℝ) ≤ L)
    (hPairCard : (Good.offDiag.card : ℝ) ≤ L ^ 2)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun x : Fin n → K =>
        C.bottomCandidateEvent Good x ∨
          ListSoundness.goodIndexedEvent Good LocalBad x)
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
        (fun x : Fin n → K => C.candidateValue i x = C.candidateValue j x) =
          (fun x : Fin n → K =>
            MvPolynomial.eval x (poly i) = MvPolynomial.eval x (poly j)) := by
      funext x
      rw [hValue i x, hValue j x]
    rw [hevent]
    exact hdist
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end

end ReedMuller
end Codes
