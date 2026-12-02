import Codes.ListDecoding.Code
import Codes.ReedMuller.Distance

/-!
# Reed–Muller instances of finite code list decoding

This file applies the list-size and local-decoding bounds of `Codes.ListDecoding.Code`
(Proposition 5.4 of Moshkovitz–Raz, *Two query PCP with sub-constant error*) to finite sets of
polynomials of total degree at most `d` over a finite field `K`. The only code-distance input is
the Schwartz–Zippel bound
`distance_eventProb_le`: distinct such polynomials agree on at most a `d / |K|` fraction of points.
-/

namespace Codes

noncomputable section

namespace ReedMuller
open Probability

open scoped BigOperators

/--
Any finite set of degree-`≤ d` Reed-Muller polynomials is a code with pairwise
agreement at most `d / |K|`.
-/
theorem codeAgreementAtMost_on_degreeBounded_finset
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (S : Finset (MvPolynomial (Fin n) K))
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ S → P.totalDegree ≤ d) :
    Agreement.CodeAgreementAtMost
      (fun P : {P : MvPolynomial (Fin n) K // P ∈ S} =>
        fun x : Fin n → K => MvPolynomial.eval x P.1)
      ((d : ℝ) / (Fintype.card K : ℝ)) := by
  intro P Q hne
  have hne_poly : P.1 ≠ Q.1 := by
    intro hpq
    exact hne (Subtype.ext hpq)
  exact
    distance_eventProb_le
      (K := K) (n := n) (d := d) (P := P.1) (Q := Q.1)
      hne_poly (hdeg P.1 P.2) (hdeg Q.1 Q.2)

/--
Reed–Muller list decoding for a finite set `S` of polynomials of total degree at most `d`: if
`0 < δ ≤ 1` and `2 √(d / |K|) ≤ δ`, then `CodeListDecodingConclusion` holds for every received
word `w`.
-/
theorem codeListDecodingConclusion_on_degreeBounded_finset_of_two_sqrt
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (S : Finset (MvPolynomial (Fin n) K))
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ S → P.totalDegree ≤ d)
    (w : (Fin n → K) → K) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hδ_sqrt :
      2 * Real.sqrt ((d : ℝ) / (Fintype.card K : ℝ)) ≤ δ) :
    Agreement.CodeListDecodingConclusion
      (fun P : {P : MvPolynomial (Fin n) K // P ∈ S} =>
        fun x : Fin n → K => MvPolynomial.eval x P.1)
      w δ ((d : ℝ) / (Fintype.card K : ℝ)) :=
  Agreement.codeListDecodingConclusion_of_two_sqrt
    (fun P : {P : MvPolynomial (Fin n) K // P ∈ S} =>
      fun x : Fin n → K => MvPolynomial.eval x P.1)
    w hδ_pos hδ_le_one (by positivity) hδ_sqrt
    (codeAgreementAtMost_on_degreeBounded_finset (K := K) (n := n) (d := d) S hdeg)

/--
Reed–Muller local-decoding failure bound for a finite set of polynomials of total degree at most
`d`: with the parameter choice `δ³ = 4 d / |K|` and `0 < δ ≤ 1`, local decoding fails against any
candidate with probability at most `2δ`.
-/
theorem decodeFailure_prob_le_two_delta_on_degreeBounded_finset_of_cube
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (S : Finset (MvPolynomial (Fin n) K))
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ S → P.totalDegree ≤ d)
    (w : (Fin n → K) → K) {δ : ℝ}
    (y : {P : MvPolynomial (Fin n) K // P ∈ S})
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hcube : δ ^ (3 : ℕ) = 4 * ((d : ℝ) / (Fintype.card K : ℝ))) :
    eventProb
        (fun x : Fin n → K =>
          Agreement.DecodeFailureAgainst
            (fun P : {P : MvPolynomial (Fin n) K // P ∈ S} =>
              fun x : Fin n → K => MvPolynomial.eval x P.1)
            w δ y x)
      ≤ 2 * δ :=
  Agreement.codeListDecoding_decodeFailure_prob_le_two_delta_of_cube
    (fun P : {P : MvPolynomial (Fin n) K // P ∈ S} =>
      fun x : Fin n → K => MvPolynomial.eval x P.1)
    w y hδ_pos hδ_le_one hcube
    (codeAgreementAtMost_on_degreeBounded_finset (K := K) (n := n) (d := d) S hdeg)

end ReedMuller

end

end Codes
