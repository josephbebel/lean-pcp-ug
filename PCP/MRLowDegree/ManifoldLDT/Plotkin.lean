import PCP.MRLowDegree.ManifoldLDT.Sampler
import Codes.ReedMuller.PlotkinListBound

/-!
# Plotkin list bound for the manifold low-degree test

This file specializes the Reed–Muller Plotkin list bound (`Codes.ReedMuller.PlotkinListBound`) to
the manifold-vs-point sampler of `PCP.MRLowDegree.ManifoldLDT.Sampler` (Figure 8 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*).  Given a low-degree
extraction hypothesis for the test and a complete heavy list, it produces a list-decoder
certificate with list size at most `2 / δ` when `d / |F| ≤ δ² / 4`.  The extraction hypothesis
is the geometric step of the analysis (the Raz–Safra-type argument of Moshkovitz–Raz); this file
adds only the count of the list.
-/

namespace PCP.MRLowDegree
namespace ReedMuller
open Codes.ReedMuller Codes

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}

/--
A list-decoder certificate for the manifold low-degree test of Figure 8 with list size at most
`2 / δ`.  The hypotheses are an extraction statement `E` for the test at heavy threshold `τ`, a
heavy list `H`, `0 < δ ≤ τ`, `0 < ε ≤ C δ` and `d / |F| ≤ δ² / 4`; the accepting mass outside the
list is then at most `ε`.
-/
def manifoldLDTListDecoderCertificateOfExtractionPlotkinDelta
    [Fintype F] [Fintype K] [DecidableEq F]
    {d : ℕ} {B : ManifoldAmbient F m → F} {A : ManifoldLDTOracle K F m}
    {δ C ε τ : ℝ}
    (E : LowDegreeExtraction (K := F) (Rand := ManifoldLDTSample K F m) (n := m)
      B manifoldQuery (manifoldLDTAccepts B A) d τ)
    (H : LowDegreeHeavyList (K := F) (n := m) B d τ)
    (hδ_pos : 0 < δ)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hδ_le_tau : δ ≤ τ)
    (hfield_delta : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTSample K F m)
      {P : MvPolynomial (Fin m) F // P ∈ H.candidates} F :=
  E.listDecoderCertificateOfHeavyListPlotkinDelta
    H hδ_pos hε_pos hε_budget hδ_le_tau hfield_delta

end

end ReedMuller
end PCP.MRLowDegree
