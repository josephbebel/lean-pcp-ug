import PCP.MRLowDegree.Degree.ManifoldReduction
import PCP.MRLowDegree.ManifoldLDT.Nonzero

/-!
# Degree reduction for the manifold low-degree-test oracle

`exists_lowDegree_heavy_candidate_of_additive_sampler_and_manifoldLocalPolynomial` proves
candidate selection with degree reduction for general local trivariate polynomials.  This file
specializes it to a `LowDegreeManifoldLDTOracle` `A`: the local polynomial at a view is the
oracle answer `A view`, and the candidates are the global polynomials themselves.

This is the degree-reduction step of Section 10 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*: given a short list of candidate global polynomials, enough
sampled agreement between their manifold restrictions and the oracle, and the sampler bounds,
some candidate with global agreement at least `τ` has degree at most the local degree `d₀`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {m d₀ D : ℕ}

/--
Candidate selection for the manifold oracle. Agreement at a view means that the restriction of
the candidate `P` to the view equals the oracle polynomial `A view` (of degree at most `d₀` by
`LowDegreeManifoldLDTOracle.degree_le`). Under the sampler hypotheses (`hCard`, `hMass`,
`hBudget`, `hvar`), the degree bound `D` on `Good`, and agreement probability above `D / |F|`
for each `P ∈ Good`, there is `P ∈ Good` of total degree at most `d₀` with
`τ ≤ lowDegreeAgreementProb B P`.
-/
theorem exists_lowDegree_heavy_candidate_of_manifoldLDTOracle_explainerList
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (Good : Finset (MvPolynomial (Fin m) F))
    (density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ)
    {level τ ε γ δ H Fbudget : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hF_pos : 0 < Fbudget)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun view : ManifoldLDTView K F m =>
        ListSoundness.goodIndexedEvent Good
          (fun P view => level ≤ density P view) view))
    (hBudget : (4 / δ) * ((1 / H + 1 / Fbudget) / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
        Probability.avg (fun view : ManifoldLDTView K F m =>
          (density P view - lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
            1 / H + 1 / Fbudget)
    (hdegree_bound :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ D)
    (hagreement_gt :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
        (D : ℝ) / (Fintype.card F : ℝ) <
          eventProb (fun view : ManifoldLDTView K F m =>
            manifoldRestrictionPolynomial (F := F)
              view.1 view.2.1 view.2.2 P = A view)) :
    ∃ P : MvPolynomial (Fin m) F,
      P ∈ Good ∧ P.totalDegree ≤ d₀ ∧ τ ≤ lowDegreeAgreementProb B P := by
  simpa using
    exists_lowDegree_heavy_candidate_of_additive_sampler_and_manifoldLocalPolynomial
      (K := K) (F := F) (Sample := ManifoldLDTView K F m)
      (Candidate := MvPolynomial (Fin m) F)
      (m := m) (d := d₀) (D := D)
      (z := fun view : ManifoldLDTView K F m => view.1)
      (y₁ := fun view : ManifoldLDTView K F m => view.2.1)
      (y₂ := fun view : ManifoldLDTView K F m => view.2.2)
      pointMarginalDomination_manifoldViewBase
      Good density
      (fun P : MvPolynomial (Fin m) F => lowDegreeAgreementProb B P)
      (fun P : MvPolynomial (Fin m) F => P)
      (fun _P view => A view)
      (fun P view =>
        manifoldRestrictionPolynomial (F := F)
          view.1 view.2.1 view.2.2 P = A view)
      hε_pos hH_pos hF_pos hε_le hCard hMass hBudget hvar
      hdegree_bound
      (fun _P _hP view => A.degree_le view)
      (fun _P _hP view hview => hview)
      hagreement_gt

end

end
end PCP.MRLowDegree
