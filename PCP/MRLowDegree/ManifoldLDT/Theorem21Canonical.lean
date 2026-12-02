import PCP.MRLowDegree.ManifoldLDT.Theorem21
import Codes.ReedMuller.HeavyListExistence

/-!
# Theorem 21 for the manifold sampler with the canonical heavy list

`PCP.MRLowDegree.ManifoldLDT.Theorem21` and `PCP.MRLowDegree.ManifoldLDT.Plotkin` build
list-decoder certificates for the manifold low-degree test of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*, from a given complete heavy list.  This file supplies the
list: when `0 < δ < 2` and `d / |F| ≤ δ² / 4`, it is the set of all polynomials of degree at most
`d` that agree with the received word on at least a `τ` fraction of the points
(`lowDegreeHeavyListOfDegreeLtCard`).
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Codes.ReedMuller Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

omit [Field F] in
/--
If `0 < δ < 2` and `d / |F| ≤ δ² / 4`, then `d / |F| < 1`.
-/
theorem degree_div_card_lt_one_of_le_delta_sq_div_four
    [Fintype F] {d : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield_delta : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    (d : ℝ) / (Fintype.card F : ℝ) < 1 := by
  have hδsq_lt_four : δ ^ (2 : ℕ) < 4 := by
    nlinarith [hδ_pos, hδ_lt_two]
  have hdelta_budget : δ ^ (2 : ℕ) / 4 < 1 := by
    nlinarith
  exact hfield_delta.trans_lt hdelta_budget

/--
The certificate of `manifoldLDTListDecoderCertificateOfExtractionPlotkinDelta` with the heavy list
taken to be the set of all polynomials of degree at most `d` with agreement at least `τ`; this
additionally assumes `δ < 2`.
-/
def manifoldLDTListDecoderCertificateOfExtractionCanonicalPlotkinDelta
    [Fintype F] [Fintype K] [DecidableEq F]
    {d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (manifoldLDTAccepts B A) d τ)
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (lowDegreeHeavyListOfDegreeLtCard
          (K := F) (n := m) (d := d) B τ
          (degree_div_card_lt_one_of_le_delta_sq_div_four
            (F := F) (d := d) hδ_pos hδ_lt_two hfield_delta)).candidates} F :=
  manifoldLDTListDecoderCertificateOfExtractionPlotkinDelta
    (E := E)
    (H := lowDegreeHeavyListOfDegreeLtCard
      (K := F) (n := m) (d := d) B τ
      (degree_div_card_lt_one_of_le_delta_sq_div_four
        (F := F) (d := d) hδ_pos hδ_lt_two hfield_delta))
    hδ_pos hε_pos hε_budget hδ_le_tau hfield_delta

/--
The certificate of `manifoldLDTTheorem21CertificateOfNonzeroExtractionPlotkinDelta` (Theorem 21
with the `t₀ = 0` slice absorbed) with the heavy list taken to be the set of all polynomials of
degree at most `d` with agreement at least `τ`; this additionally assumes `δ < 2`.
-/
def manifoldLDTTheorem21CertificateOfNonzeroExtractionCanonicalPlotkinDelta
    [Fintype F] [Fintype K] [DecidableEq F]
    {d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (fun R => manifoldLDTAccepts B A R ∧ R.1 ≠ 0) d τ)
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4)
    (hzero : 1 / (Fintype.card F : ℝ) ≤ δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (lowDegreeHeavyListOfDegreeLtCard
          (K := F) (n := m) (d := d) B τ
          (degree_div_card_lt_one_of_le_delta_sq_div_four
            (F := F) (d := d) hδ_pos hδ_lt_two hfield_delta)).candidates} F :=
  manifoldLDTTheorem21CertificateOfNonzeroExtractionPlotkinDelta
    (E := E)
    (H := lowDegreeHeavyListOfDegreeLtCard
      (K := F) (n := m) (d := d) B τ
      (degree_div_card_lt_one_of_le_delta_sq_div_four
        (F := F) (d := d) hδ_pos hδ_lt_two hfield_delta))
    hδ_pos hε_pos hε_budget hδ_le_tau hfield_delta hzero

end

end ReedMuller
end PCP.MRLowDegree
