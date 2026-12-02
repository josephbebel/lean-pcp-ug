import Codes.ReedMuller.LowDegreeAgreement
import PCP.DHK.PlotkinListBound

/-!
# Plotkin list bound for Reed–Muller candidates

This file improves the Reed–Muller heavy-list bound from the second-moment estimate `2 / τ²`
(`card_le_two_div_tau_sq`) to the Plotkin estimate `2 / τ` under the stronger condition
`d / |K| ≤ τ² / 4`, and builds the corresponding low-degree list-decoder certificates.
-/

namespace Codes
namespace ReedMuller
open Probability

open scoped BigOperators

noncomputable section

/--
Plotkin heavy-list bound: if `τ > 0` and `d / |K| ≤ τ² / 4`, any finite set of polynomials of
total degree at most `d` which each agree with the received word with probability at least `τ`
has at most `2 / τ` elements.
-/
theorem heavy_lowDegree_candidate_finset_card_le_two_div_tau
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} (B : (Fin n → K) → K) (s : Finset (MvPolynomial (Fin n) K))
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4)
    (hdeg : ∀ P : MvPolynomial (Fin n) K, P ∈ s → P.totalDegree ≤ d)
    (hheavy : ∀ P : MvPolynomial (Fin n) K, P ∈ s →
      τ ≤ eventProb (fun x : Fin n → K => B x = MvPolynomial.eval x P)) :
    (s.card : ℝ) ≤ 2 / τ := by
  classical
  refine HadLintest.heavy_event_list_card_le_two_div_tau_of_pairwise
    (Ω := Fin n → K) (ι := MvPolynomial (Fin n) K)
    (s := s) (P := fun P x => B x = MvPolynomial.eval x P)
    hτ_pos hfield ?_ ?_
  · intro P hP
    exact hheavy P hP
  · intro P Q hP hQ hne
    have hsubset :
        ∀ x : Fin n → K,
          B x = MvPolynomial.eval x P ∧ B x = MvPolynomial.eval x Q →
            MvPolynomial.eval x P = MvPolynomial.eval x Q := by
      intro x hx
      exact hx.1.symm.trans hx.2
    exact (eventProb_mono hsubset).trans
      (distance_eventProb_le (P := P) (Q := Q) hne (hdeg P hP) (hdeg Q hQ))

namespace LowDegreeHeavyList

/-- The Plotkin bound `2 / τ` on the size of a complete finite heavy list, for `τ > 0` and
`d / |K| ≤ τ² / 4`. -/
theorem card_le_two_div_tau
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n d : ℕ} {B : (Fin n → K) → K} {τ : ℝ}
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4) :
    (H.candidates.card : ℝ) ≤ 2 / τ := by
  exact heavy_lowDegree_candidate_finset_card_le_two_div_tau
    (K := K) (n := n) (d := d) (B := B) (s := H.candidates)
    hτ_pos hfield H.degree_mem H.heavy_mem

end LowDegreeHeavyList

namespace LowDegreeExtraction

variable {K Rand : Type*}
variable [Field K] [Fintype K] [DecidableEq K]
variable [Fintype Rand]
variable {n d : ℕ}

/--
The low-degree list-decoder certificate built from an extraction hypothesis and a complete heavy
list, with list error `listError ≥ ε` and list-size bound `listSizeBudget ≥ 2 / τ` from the
Plotkin bound.
-/
def listDecoderCertificateOfHeavyListPlotkin
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {ε τ listError listSizeBudget : ℝ}
    (E : LowDegreeExtraction (K := K) (Rand := Rand) (n := n)
      B point accepts d τ)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ listError)
    (hτ_pos : 0 < τ)
    (hfield : (d : ℝ) / (Fintype.card K : ℝ) ≤ τ ^ (2 : ℕ) / 4)
    (hcard_budget : 2 / τ ≤ listSizeBudget) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K :=
  H.toListDecoderCertificate point accepts
    ((E.outside_heavyList_prob_le H hε_pos).trans hε_budget)
    ((H.card_le_two_div_tau hτ_pos hfield).trans hcard_budget)

/--
The low-degree list-decoder certificate at the paper's parameter `δ`: list error `C δ` and list
size `2 / δ`.

The heavy threshold `τ` may exceed `δ`; the field-size condition `d / |K| ≤ δ² / 4` is assumed at
`δ` and implies the same condition at `τ`.
-/
def listDecoderCertificateOfHeavyListPlotkinDelta
    {B : (Fin n → K) → K} {point : Rand → Fin n → K} {accepts : Rand → Prop}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := K) (Rand := Rand) (n := n)
      B point accepts d τ)
    (H : LowDegreeHeavyList (K := K) (n := n) B d τ)
    (hδ_pos : 0 < δ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card K : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      Rand {P : MvPolynomial (Fin n) K // P ∈ H.candidates} K :=
  listDecoderCertificateOfHeavyListPlotkin
    (E := E) (H := H) hε_pos hε_budget
    (hδ_pos.trans_le hδ_le_tau) field_tau card_budget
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

end LowDegreeExtraction

end

end ReedMuller
end Codes
