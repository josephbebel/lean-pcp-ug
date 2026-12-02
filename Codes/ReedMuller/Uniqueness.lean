import Codes.ReedMuller.Distance

/-!
# Reed–Muller uniqueness

The low-degree-test proof of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, uses the contrapositive of Schwartz–Zippel repeatedly: two Reed–Muller
candidates of total degree at most `d` that agree on more than a `d / |K|` fraction of the domain
are the same polynomial.

`Codes.ReedMuller.Distance` proves the distance bound; this file states the uniqueness form.
-/

namespace Codes
namespace ReedMuller
open Probability

noncomputable section

/--
Low-degree uniqueness from Schwartz–Zippel: if two polynomials of total degree at most `d`
agree with probability strictly larger than `d / |K|`, then they are equal.

This is the equality step used in the Moshkovitz–Raz and Raz–Safra large-clique and
agreement-stitching arguments.
-/
theorem lowDegree_eq_of_agreement_eventProb_gt
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) K}
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d)
    (hagrees :
      (d : ℝ) / (Fintype.card K : ℝ) <
        eventProb (fun x : Fin n → K =>
          MvPolynomial.eval x P = MvPolynomial.eval x Q)) :
    P = Q := by
  by_contra hne
  have hdist := distance_eventProb_le
    (P := P) (Q := Q) hne hPdeg hQdeg
  linarith

end

end ReedMuller
end Codes
