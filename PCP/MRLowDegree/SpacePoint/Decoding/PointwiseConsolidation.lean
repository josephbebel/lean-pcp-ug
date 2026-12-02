import PCP.MRLowDegree.Section6.Consolidation.PointwisePrunedSampler
import PCP.MRLowDegree.SpacePoint.Decoding.ConsolidationPrereqs

/-!
# Pointwise SpacePoint degree consolidation

This module proves the finite consolidation step of Lemma 10.2 of Moshkovitz--Raz (MR),
"Sub-Constant Error Low Degree Test of Almost Linear Size", in the paper's pointwise form.  Its
input is the pointwise expectation supplied by the MR list decoder,

`E_view Pr_a[reject(view,a) or some candidate explains view]`,

rather than a separate view-level consistency predicate.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Probability Codes

noncomputable section

variable {K F Candidate : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {m d0 : ℕ}

/--
Pointwise finite consolidation step of MR Lemma 10.2.  The list decoder supplies a short
high-degree candidate list explaining the pointwise local acceptance mass.
After pruning low-use candidates, the sampler selects one globally heavy
candidate; the top-homogeneous spotting threshold then collapses its degree
from `≤ m*d0` to `≤ d0`.
-/
theorem spacePoint_pointwise_pruned_degreeConsolidation_selects_lowDegree_candidate
    [DecidableEq Candidate]
    (Good : Finset Candidate)
    (Accept : ManifoldLDTView K F m → (Fin 3 → F) → Prop)
    (Explains : Candidate → ManifoldLDTView K F m → Prop)
    (density : Candidate → ManifoldLDTView K F m → ℝ)
    (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    {δPrune ε level τ rad γ δList H Fbudget μ : ℝ}
    (hdegree_bound :
      ∀ c : Candidate, c ∈ Good → (poly c).totalDegree ≤ m * d0)
    (hexplains_low :
      ∀ c : Candidate, c ∈ Good →
        ∀ view : ManifoldLDTView K F m, Explains c view →
          spacePointRestrictionDegreeLE (K := K) (F := F) (poly c) view d0)
    (hPruneBudget :
      (Good.card : ℝ) *
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) ≤
        ε)
    (hFullPointwise :
      1 - δPrune ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F =>
            ¬ Accept view a ∨ ListSoundness.goodIndexedEvent Good Explains view)))
    (hAcceptAvg :
      μ ≤ Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (Accept view)))
    (hγ : γ ≤ μ - δPrune - ε - level)
    (hlevel_nonneg : 0 ≤ level)
    (hExplains_density :
      ∀ c : Candidate, ∀ view : ManifoldLDTView K F m,
        c ∈ usefulSublist Good Explains
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
        Explains c view → eventProb (Accept view) ≤ density c view)
    (hrad_pos : 0 < rad) (hH_pos : 0 < H) (hFbudget_pos : 0 < Fbudget)
    (hrad_le : rad ≤ level - τ)
    (hCard :
      ((usefulSublist Good Explains
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ))).card : ℝ)
        ≤ 4 / δList)
    (hBudget : (4 / δList) * ((1 / H + 1 / Fbudget) / rad ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ c : Candidate,
        c ∈ usefulSublist Good Explains
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
        Probability.avg (fun view : ManifoldLDTView K F m =>
          (density c view - global c) ^ (2 : ℕ)) ≤ 1 / H + 1 / Fbudget) :
    ∃ c : Candidate,
      c ∈ usefulSublist Good Explains
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) ∧
        c ∈ Good ∧ (poly c).totalDegree ≤ d0 ∧ τ ≤ global c := by
  classical
  let θ : ℝ :=
    (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)
  have hθ_nonneg : 0 ≤ θ := by
    positivity
  have hselected :
      ∃ c : Candidate, c ∈ usefulSublist Good Explains θ ∧ τ ≤ global c := by
    exact exists_heavy_candidate_of_pointwise_pruned_sampler_consolidation
      (Ω := ManifoldLDTView K F m) (X := Fin 3 → F) (ι := Candidate)
      Good Accept Explains density global
      (θ := θ) (δ := δPrune) (ε := ε)
      (level := level) (τ := τ) (rad := rad)
      (κ := 1 / H + 1 / Fbudget) (γ := γ) (μ := μ)
      (L := 4 / δList)
      hθ_nonneg
      (by simpa [θ] using hPruneBudget)
      hFullPointwise hAcceptAvg hγ hlevel_nonneg
      (by
        intro c view hc hExp
        exact hExplains_density c view (by simpa [θ] using hc) hExp)
      hrad_pos hrad_le
      (by positivity)
      (by simpa [θ] using hCard)
      hBudget
      (by
        intro c hc
        exact hvar c (by simpa [θ] using hc))
  rcases hselected with ⟨c, hcUseful, hheavy⟩
  have hcGood :
      c ∈ Good ∧ θ < eventProb (Explains c) :=
    mem_usefulSublist_iff.1 hcUseful
  have hlow : (poly c).totalDegree ≤ d0 :=
    highDegreeCandidate_degree_le_of_many_lowDegree_restrictions
      (K := K) (F := F) (Candidate := Candidate) (m := m) (d0 := d0)
      poly Explains c (hdegree_bound c hcGood.1) (hexplains_low c hcGood.1)
      (by simpa [θ] using hcGood.2)
  exact ⟨c, by simpa [θ] using hcUseful, hcGood.1, hlow, hheavy⟩

/--
Paper-form SpacePoint specialization of MR Lemma 6.3 plus Lemma 6.4.  Starting
from a high-use list that pointwise-explains the local acceptance mass, the
sampler deviation bound selects one globally heavy candidate; the high-use
restriction-degree hypothesis then forces that candidate to have degree `≤ d0`.

This is the consolidation form used in MR Lemma 10.2 before the Chebyshev bound is applied:
the sampler input is the per-candidate deviation probability
`Pr_s[global c + eps ≤ localDensity_c(s)] ≤ η`.
-/
theorem spacePoint_pointwise_deviation_degreeConsolidation_selects_lowDegree_candidate
    [DecidableEq Candidate]
    (Good : Finset Candidate)
    (Accept : ManifoldLDTView K F m → (Fin 3 → F) → Prop)
    (Explains : Candidate → ManifoldLDTView K F m → Prop)
    (density : Candidate → ManifoldLDTView K F m → ℝ)
    (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    {δ eps η L μ : ℝ}
    (hdegree_bound :
      ∀ c : Candidate, c ∈ Good → (poly c).totalDegree ≤ m * d0)
    (hexplains_low :
      ∀ c : Candidate, c ∈ Good →
        ∀ view : ManifoldLDTView K F m, Explains c view →
          spacePointRestrictionDegreeLE (K := K) (F := F) (poly c) view d0)
    (hUse : ∀ c : Candidate, c ∈ Good →
      (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
        eventProb (Explains c))
    (hFullPointwise :
      1 - δ ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F =>
            ¬ Accept view a ∨ ListSoundness.goodIndexedEvent Good Explains view)))
    (hAcceptAvg :
      μ ≤ Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (Accept view)))
    (hlevel_nonneg : 0 ≤ μ - δ - eps)
    (hExplains_density :
      ∀ c : Candidate, ∀ view : ManifoldLDTView K F m,
        c ∈ Good → Explains c view → eventProb (Accept view) ≤ density c view)
    (hη_nonneg : 0 ≤ η)
    (hCard : (Good.card : ℝ) ≤ L)
    (hBudget : L * η < eps)
    (hDeviation :
      ∀ c : Candidate, c ∈ Good →
        eventProb (fun view : ManifoldLDTView K F m =>
          global c + eps ≤ density c view) ≤ η) :
    ∃ c : Candidate,
      c ∈ Good ∧ (poly c).totalDegree ≤ d0 ∧ μ - δ - 2 * eps ≤ global c := by
  classical
  have hselected :
      ∃ c : Candidate, c ∈ Good ∧ μ - δ - 2 * eps ≤ global c := by
    exact exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation
      (Ω := ManifoldLDTView K F m) (X := Fin 3 → F) (ι := Candidate)
      Good Accept Explains density global
      (μ := μ) (δ := δ) (eps := eps) (η := η) (L := L)
      hlevel_nonneg hFullPointwise hAcceptAvg hExplains_density
      hη_nonneg hCard hBudget hDeviation
  rcases hselected with ⟨c, hcGood, hheavy⟩
  have hlow : (poly c).totalDegree ≤ d0 :=
    highDegreeCandidate_degree_le_of_many_lowDegree_restrictions
      (K := K) (F := F) (Candidate := Candidate) (m := m) (d0 := d0)
      poly Explains c (hdegree_bound c hcGood) (hexplains_low c hcGood)
      (hUse c hcGood)
  exact ⟨c, hcGood, hlow, hheavy⟩

end

end
end PCP.MRLowDegree
