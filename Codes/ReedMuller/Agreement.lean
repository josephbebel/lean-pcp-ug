import Codes.ReedMuller.Distance

/-!
# Reed–Muller agreement threshold

This file proves the low-degree equality step of the Reed–Muller argument in
Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs with polyloglog n queries via modular
composition*: two polynomials of total degree at most `d` over a finite field `K` that agree on
more than a `d / |K|` fraction of points are equal.
-/

namespace Codes
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

/--
Two polynomials of total degree at most `d` that agree on more than a `d / |K|` fraction of
points are equal.
-/
theorem polynomial_eq_of_degree_le_of_agreement_gt
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) K}
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d)
    (hgt :
      (d : ℝ) / (Fintype.card K : ℝ) <
        eventProb (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q)) :
    P = Q := by
  by_contra hne
  have hdist := distance_eventProb_le (K := K) (n := n) (d := d)
    (P := P) (Q := Q) hne hPdeg hQdeg
  exact not_lt_of_ge hdist hgt

/--
For polynomials of total degree at most `d`, either they agree on at most a `d / |K|` fraction
of points or they are equal.
-/
theorem agreement_eventProb_le_or_polynomial_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) K}
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) :
    eventProb (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
        (d : ℝ) / (Fintype.card K : ℝ) ∨
      P = Q := by
  by_cases hle :
      eventProb (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) ≤
        (d : ℝ) / (Fintype.card K : ℝ)
  · exact Or.inl hle
  · exact Or.inr
      (polynomial_eq_of_degree_le_of_agreement_gt hPdeg hQdeg (not_le.mp hle))

end

end ReedMuller
end Codes
