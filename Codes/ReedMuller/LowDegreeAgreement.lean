import Codes.ListDecoding.DecoderCertificate
import Codes.ReedMuller.Distance

/-!
# Low-degree list decoders from heavy lists

This file builds a list-decoder certificate (`ListDecoderCertificate`) for a low-degree test from
a complete finite list of heavy polynomials. The low-degree theorem of Raz–Safra, *A sub-constant
error-probability low-degree test, and a sub-constant error-probability PCP characterization of
NP*, and of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
enters as a
hypothesis, the structure `LowDegreeExtraction`: if the low-degree test accepts outside a finite
candidate list with probability above `ε > 0`, then there is a global polynomial of total degree
at most `d` outside the list with agreement at least `τ`.

The results are:

* complete heavy Reed–Muller lists have size at most `2 / τ²` (`card_le_two_div_tau_sq`);
* extraction contradicts completeness of a heavy list, so the probability of accepting outside
  the list is bounded (`outside_heavyList_prob_le`);
* the resulting list is a `ListDecoderCertificate` (`listDecoderCertificateOfHeavyList`), the
  form used in the soundness proofs of Dinur–Harsha–Kindler (DHK), *Polynomially low error PCPs
  with polyloglog n queries via modular composition*.

`Codes.ReedMuller.LowDegreeExtractionAt` has the thresholded variant of the extraction hypothesis.
-/

namespace Codes
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n d : ℕ}

/-- Agreement probability between a point prover and a global low-degree polynomial. -/
def lowDegreeAgreementProb
    (B : (Fin n → K) → K) (P : MvPolynomial (Fin n) K) : ℝ :=
  eventProb fun x : Fin n → K => B x = MvPolynomial.eval x P

/-- Outside-list event at the sampled point for a finite low-degree candidate list. -/
def outsideLowDegreeList
    (point : Rand → Fin n → K) (B : (Fin n → K) → K)
    (candidates : Finset (MvPolynomial (Fin n) K)) (R : Rand) : Prop :=
  ∀ P : MvPolynomial (Fin n) K, P ∈ candidates →
    B (point R) ≠ MvPolynomial.eval (point R) P

/--
A finite list of global Reed–Muller candidates at threshold `τ`: polynomials of total degree at
most `d`, each agreeing with `B` on at least a `τ` fraction of points, and complete: every
polynomial of total degree at most `d` with agreement at least `τ` is in the list.
-/
structure LowDegreeHeavyList
    (B : (Fin n → K) → K) (d : ℕ) (τ : ℝ) where
  candidates : Finset (MvPolynomial (Fin n) K)
  degree_mem :
    ∀ P : MvPolynomial (Fin n) K, P ∈ candidates → P.totalDegree ≤ d
  heavy_mem :
    ∀ P : MvPolynomial (Fin n) K, P ∈ candidates →
      τ ≤ lowDegreeAgreementProb B P
  complete :
    ∀ P : MvPolynomial (Fin n) K,
      P.totalDegree ≤ d → τ ≤ lowDegreeAgreementProb B P → P ∈ candidates

namespace LowDegreeHeavyList

/-- The second-moment bound `2 / τ²` on the size of a complete finite heavy list, for `τ > 0`
and `d / |K| ≤ τ² / 2`. -/
theorem card_le_two_div_tau_sq
    {B : (Fin n → K) → K} {τ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2) :
    (H.candidates.card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  exact heavy_lowDegree_candidate_finset_card_le_two_div_tau_sq
    (K := K) (n := n) (d := d) (B := B) (s := H.candidates)
    hτ_pos hfield H.degree_mem H.heavy_mem

/--
A finite heavy list with a bound `listError` on the probability of accepting outside it, and a
size bound `listSizeBudget`, as a `ListDecoderCertificate` whose observed value is `B (point R)`
and whose candidate values are the polynomial evaluations at `point R`.
-/
def toListDecoderCertificate
    {B : (Fin n → K) → K} {τ listError listSizeBudget : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (point : Rand → Fin n → K) (accepts : Rand → Prop)
    (houtside :
      eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B H.candidates R) ≤ listError)
    (hcard : (H.candidates.card : ℝ) ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K where
  accepts := accepts
  observed := fun R => B (point R)
  candidateValue := fun P R => MvPolynomial.eval (point R) P.1
  listError := listError
  listSizeBudget := listSizeBudget
  outsideListBound := by
    have hsubset :
        ∀ R : Rand,
          accepts R ∧
              ListSoundness.missesAll
                (fun R => B (point R))
                (fun P : {P : MvPolynomial (Fin n) K // P ∈ H.candidates} =>
                  fun R => MvPolynomial.eval (point R) P.1)
                R →
            accepts R ∧ outsideLowDegreeList point B H.candidates R := by
      intro R hR
      refine ⟨hR.1, ?_⟩
      intro P hP
      exact hR.2 ⟨P, hP⟩
    exact (eventProb_mono hsubset).trans houtside
  card_bound := by
    classical
    simpa using hcard

end LowDegreeHeavyList

/--
Low-degree extraction at threshold `τ`, the form in which the Raz–Safra/MR low-degree theorem is
assumed: for every finite candidate list and every `ε > 0`, if the test accepts outside the list
with probability greater than `ε`, then some polynomial of total degree at most `d` outside the
list agrees with `B` on at least a `τ` fraction of points.

Since `ε > 0` is arbitrary, this is a strong hypothesis: together with a complete heavy list it
forces the probability of accepting outside that list to be zero. The thresholded version
`LowDegreeExtractionAt` matches the shape of MR Theorem 21.
-/
structure LowDegreeExtraction
    (B : (Fin n → K) → K) (point : Rand → Fin n → K) (accepts : Rand → Prop)
    (d : ℕ) (τ : ℝ) where
  extracts :
    ∀ (candidates : Finset (MvPolynomial (Fin n) K)) {ε : ℝ},
      0 < ε →
      ε < eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B candidates R) →
      ∃ P : MvPolynomial (Fin n) K,
        P.totalDegree ≤ d ∧ τ ≤ lowDegreeAgreementProb B P ∧ P ∉ candidates

namespace LowDegreeExtraction

omit [DecidableEq K] in
/--
If extraction holds at threshold `τ`, then for every `ε > 0` the probability of accepting
outside a complete heavy list at that threshold is at most `ε`.
-/
theorem outside_heavyList_prob_le
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {τ ε : ℝ}
    (E : LowDegreeExtraction (K := K) (Rand := Rand) (n := n)
      B point accepts d τ)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hε_pos : 0 < ε) :
    eventProb (fun R : Rand =>
      accepts R ∧ outsideLowDegreeList point B H.candidates R) ≤ ε := by
  by_contra hle
  have hgt :
      ε < eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B H.candidates R) :=
    not_le.mp hle
  rcases E.extracts H.candidates hε_pos hgt with ⟨P, hdeg, hheavy, hnot⟩
  exact hnot (H.complete P hdeg hheavy)

/--
The low-degree-test list-decoder certificate built from a complete heavy list and the extraction
hypothesis, with list error `C δ` and list-size bound `C / δ³` (via the second-moment bound
`2 / τ²`).
-/
def listDecoderCertificateOfHeavyList
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := K) (Rand := Rand) (n := n)
      B point accepts d τ)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2)
    (hcard_budget : 2 / τ ^ (2 : ℕ) ≤ C / δ ^ 3) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K :=
  H.toListDecoderCertificate point accepts
    ((E.outside_heavyList_prob_le H hε_pos).trans hε_budget)
    ((H.card_le_two_div_tau_sq hτ_pos hfield).trans hcard_budget)

end LowDegreeExtraction

end

end ReedMuller
end Codes
