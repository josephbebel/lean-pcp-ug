import Codes.ReedMuller.PlotkinListBound

/-!
# Thresholded low-degree extraction

The structure `LowDegreeExtraction` of `Codes.ReedMuller.LowDegreeAgreement` requires extraction
from every positive probability of accepting outside the list. The low-degree theorem of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, Theorem 21, is
thresholded: accepting mass outside the list above the theorem's error produces an omitted heavy
global polynomial. This file defines the thresholded hypothesis `LowDegreeExtractionAt`, derives
it from a bound on the accepting mass outside a complete heavy list, and builds the list-decoder
certificates from it.
-/

namespace Codes
namespace ReedMuller
open Probability

noncomputable section

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n d : ℕ}

/--
Thresholded low-degree extraction: for every finite candidate list, if the test accepts outside
the list with probability greater than `error`, then some polynomial of total degree at most `d`
outside the list agrees with `B` on at least a `τ` fraction of points.
-/
structure LowDegreeExtractionAt
    (B : (Fin n → K) → K) (point : Rand → Fin n → K) (accepts : Rand → Prop)
    (d : ℕ) (τ error : ℝ) where
  extracts :
    ∀ candidates : Finset (MvPolynomial (Fin n) K),
      error <
        eventProb (fun R : Rand =>
          accepts R ∧ outsideLowDegreeList point B candidates R) →
        ∃ P : MvPolynomial (Fin n) K,
          P.totalDegree ≤ d ∧ τ ≤ lowDegreeAgreementProb B P ∧ P ∉ candidates

namespace LowDegreeExtractionAt

omit [DecidableEq K] in
/--
Under thresholded extraction, the probability of accepting outside a complete heavy list is at
most `error`.
-/
theorem outside_heavyList_prob_le
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {τ error : ℝ}
    (E : LowDegreeExtractionAt (K := K) (Rand := Rand) (n := n)
      B point accepts d τ error)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ) :
    eventProb (fun R : Rand =>
      accepts R ∧ outsideLowDegreeList point B H.candidates R) ≤ error := by
  by_contra hle
  have hgt :
      error < eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B H.candidates R) :=
    not_le.mp hle
  rcases E.extracts H.candidates hgt with ⟨P, hdeg, hheavy, hnot⟩
  exact hnot (H.complete P hdeg hheavy)

/--
Thresholded extraction from a bound on accepting outside a complete heavy list.

This is the finite contrapositive used by MR Theorem 21: if a candidate list
omits no heavy polynomial of total degree at most `d`, then being outside that candidate list
implies being outside the complete heavy list.
-/
theorem ofOutsideHeavyListBound
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {τ error : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hheavy :
      eventProb (fun R : Rand =>
        accepts R ∧ outsideLowDegreeList point B H.candidates R) ≤ error) :
    LowDegreeExtractionAt (K := K) (Rand := Rand) (n := n)
      B point accepts d τ error where
  extracts := by
    intro candidates hgt
    by_contra hnone
    have hCand : ∀ P : MvPolynomial (Fin n) K,
        P ∈ H.candidates → P ∈ candidates := by
      intro P hP
      by_contra hnot
      exact hnone ⟨P, H.degree_mem P hP, H.heavy_mem P hP, hnot⟩
    have hsubset :
        ∀ R : Rand,
          accepts R ∧ outsideLowDegreeList point B candidates R →
            accepts R ∧ outsideLowDegreeList point B H.candidates R := by
      intro R hR
      refine ⟨hR.1, ?_⟩
      intro P hP
      exact hR.2 P (hCand P hP)
    have hle :
        eventProb (fun R : Rand =>
          accepts R ∧ outsideLowDegreeList point B candidates R) ≤ error :=
      (eventProb_mono hsubset).trans hheavy
    exact not_lt_of_ge hle hgt

/--
The list-decoder certificate built from thresholded extraction and a complete heavy list, with
list error `C δ` and list-size bound `C / δ³` (via the second-moment bound `2 / τ²`).
-/
def listDecoderCertificateOfHeavyList
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {δ C error τ : ℝ}
    (E : LowDegreeExtractionAt (K := K) (Rand := Rand) (n := n)
      B point accepts d τ error)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (herror_budget : error ≤ C * δ)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 2)
    (hcard_budget : 2 / τ ^ (2 : ℕ) ≤ C / δ ^ 3) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K :=
  H.toListDecoderCertificate point accepts
    ((E.outside_heavyList_prob_le H).trans herror_budget)
    ((H.card_le_two_div_tau_sq hτ_pos hfield).trans hcard_budget)

/--
The list-decoder certificate built from thresholded extraction and a complete heavy list at the
paper's parameter `δ ≤ τ`: list error `C δ` and list size `2 / δ` (via the Plotkin bound, with the
field-size condition `d / |K| ≤ δ² / 4`).
-/
def listDecoderCertificateOfHeavyListPlotkinDelta
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {δ C error τ : ℝ}
    (E : LowDegreeExtractionAt (K := K) (Rand := Rand) (n := n)
      B point accepts d τ error)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hδ_pos : 0 < δ)
    (herror_budget : error ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K :=
  H.toListDecoderCertificate point accepts
    ((E.outside_heavyList_prob_le H).trans herror_budget)
    ((H.card_le_two_div_tau (hδ_pos.trans_le hδ_le_tau) field_tau).trans card_budget)
where
  field_tau :
      (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4 := by
    have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
    have hδsq_le_tausq : δ ^ (2 : ℕ) ≤ τ ^ (2 : ℕ) :=
      pow_le_pow_left₀ hδ_nonneg hδ_le_tau 2
    have hdiv : δ ^ (2 : ℕ) / 4 ≤ τ ^ (2 : ℕ) / 4 :=
      div_le_div_of_nonneg_right hδsq_le_tausq (by norm_num)
    exact hfield_delta.trans hdiv
  card_budget : 2 / τ ≤ 2 / δ := by
    exact div_le_div_of_nonneg_left (by norm_num) hδ_pos hδ_le_tau

end LowDegreeExtractionAt

end

end ReedMuller
end Codes
