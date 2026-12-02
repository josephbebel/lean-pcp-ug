import PCP.MRLowDegree.Degree.ReductionTopHomogeneous
import PCP.MRLowDegree.Sampling.ProductPointMarginal
import PCP.MRLowDegree.ManifoldLDT.RadialSpecialization

/-!
# Degree reduction from Moshkovitz–Raz manifold restrictions

This file discharges the covering hypothesis of the top-homogeneous degree reduction
(`totalDegree_le_of_sampledAgreement_gt_topHomogeneous_spotting_bound`) for the manifold
restrictions of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*.
If the sampled trivariate manifold restriction of a global polynomial has degree at most `d`,
then the radial specialization argument
(`topHomogeneous_eval_eq_zero_of_manifoldRestriction_totalDegree_le`) forces the top
homogeneous part to vanish at the sampled base point.  The resulting degree-reduction and
candidate-selection statements are given for general samplers and for uniformly sampled
manifold views.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Probability Codes


noncomputable section

variable {K F Sample Candidate : Type*}
variable [Field K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F]
variable [Fintype Sample]
variable {m d D : ℕ}

/--
Degree reduction for one candidate via manifold restrictions. If every agreeing sample gives a
trivariate manifold restriction of degree `≤ d`, the candidate has degree at most `D`, the base
point's marginal is dominated by the uniform distribution, and agreement has probability more
than `D / |F|`, then the candidate has total degree at most `d`.
-/
theorem totalDegree_le_of_sampledAgreement_gt_manifoldRestriction_bound
    {z : Sample → ManifoldAmbient F m}
    {y₁ y₂ : Sample → ManifoldDirection K m}
    (hpoint : PointMarginalDomination z)
    (poly : Candidate → MvPolynomial (Fin m) F)
    (Agrees : Candidate → Sample → Prop)
    (c : Candidate)
    (hdegree_bound : (poly c).totalDegree ≤ D)
    (hagree_low :
      ∀ sample : Sample, Agrees c sample →
        (manifoldRestrictionPolynomial (F := F)
          (z sample) (y₁ sample) (y₂ sample) (poly c)).totalDegree ≤ d)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card F : ℝ) < eventProb (Agrees c)) :
    (poly c).totalDegree ≤ d := by
  refine totalDegree_le_of_sampledAgreement_gt_topHomogeneous_spotting_bound
    (K := F) (Sample := Sample) (Candidate := Candidate)
    (n := m) (d := d) (D := D) (point := z)
    hpoint poly Agrees
    (fun c sample =>
      (manifoldRestrictionPolynomial (F := F)
        (z sample) (y₁ sample) (y₂ sample) (poly c)).totalDegree ≤ d)
    (fun _c _sample => False)
    c (β := 0) hdegree_bound ?_ ?_ ?_ ?_
  · intro sample hagree
    exact hagree_low sample hagree
  · intro htop sample hlow
    left
    exact topHomogeneous_eval_eq_zero_of_manifoldRestriction_totalDegree_le
      (K := K) (F := F) (z sample) (y₁ sample) (y₂ sample) (poly c) hlow htop
  · intro _htop
    rw [eventProb_false]
  · simpa using hagreement_gt

/--
The same degree reduction when agreeing samples identify the candidate's manifold restriction
with a local trivariate polynomial `localPoly c sample` of degree at most `d`.
-/
theorem totalDegree_le_of_sampledAgreement_gt_manifoldLocalPolynomial_bound
    {z : Sample → ManifoldAmbient F m}
    {y₁ y₂ : Sample → ManifoldDirection K m}
    (hpoint : PointMarginalDomination z)
    (poly : Candidate → MvPolynomial (Fin m) F)
    (localPoly : Candidate → Sample → MvPolynomial (Fin 3) F)
    (Agrees : Candidate → Sample → Prop)
    (c : Candidate)
    (hdegree_bound : (poly c).totalDegree ≤ D)
    (hlocal_degree :
      ∀ sample : Sample, (localPoly c sample).totalDegree ≤ d)
    (hagree_eq :
      ∀ sample : Sample, Agrees c sample →
        manifoldRestrictionPolynomial (F := F)
          (z sample) (y₁ sample) (y₂ sample) (poly c) =
            localPoly c sample)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card F : ℝ) < eventProb (Agrees c)) :
    (poly c).totalDegree ≤ d := by
  apply totalDegree_le_of_sampledAgreement_gt_manifoldRestriction_bound
    (K := K) (F := F) (Sample := Sample) (Candidate := Candidate)
    (m := m) (d := d) (D := D) (z := z) (y₁ := y₁) (y₂ := y₂)
    hpoint poly Agrees c hdegree_bound
  · intro sample hagree
    rw [hagree_eq sample hagree]
    exact hlocal_degree sample
  · exact hagreement_gt

/--
The preceding theorem for uniformly sampled manifold views `(z, y₁, y₂)`, whose base point
marginal is uniform (`pointMarginalDomination_manifoldViewBase`).
-/
theorem totalDegree_le_of_manifoldViewAgreement_gt_manifoldLocalPolynomial_bound
    [Fintype K]
    (poly : Candidate → MvPolynomial (Fin m) F)
    (localPoly : Candidate → ManifoldLDTView K F m → MvPolynomial (Fin 3) F)
    (Agrees : Candidate → ManifoldLDTView K F m → Prop)
    (c : Candidate)
    (hdegree_bound : (poly c).totalDegree ≤ D)
    (hlocal_degree :
      ∀ view : ManifoldLDTView K F m, (localPoly c view).totalDegree ≤ d)
    (hagree_eq :
      ∀ view : ManifoldLDTView K F m, Agrees c view →
        manifoldRestrictionPolynomial (F := F)
          view.1 view.2.1 view.2.2 (poly c) =
            localPoly c view)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card F : ℝ) < eventProb (Agrees c)) :
    (poly c).totalDegree ≤ d :=
  totalDegree_le_of_sampledAgreement_gt_manifoldLocalPolynomial_bound
    (K := K) (F := F) (Sample := ManifoldLDTView K F m)
    (Candidate := Candidate) (m := m) (d := d) (D := D)
    (z := fun view : ManifoldLDTView K F m => view.1)
    (y₁ := fun view : ManifoldLDTView K F m => view.2.1)
    (y₂ := fun view : ManifoldLDTView K F m => view.2.2)
    pointMarginalDomination_manifoldViewBase
    poly localPoly Agrees c hdegree_bound hlocal_degree hagree_eq hagreement_gt

/--
Candidate selection with manifold restrictions: the sampler step
`exists_heavy_candidate_of_mr_additive_sampler_budget` selects `c ∈ Good` with
`τ ≤ global c`, and `totalDegree_le_of_sampledAgreement_gt_manifoldRestriction_bound` shows that
`poly c` has total degree at most `d`.
-/
theorem exists_lowDegree_heavy_candidate_of_additive_sampler_and_manifoldRestriction
    {z : Sample → ManifoldAmbient F m}
    {y₁ y₂ : Sample → ManifoldDirection K m}
    [DecidableEq Candidate]
    (hpoint : PointMarginalDomination z)
    (Good : Finset Candidate)
    (density : Candidate → Sample → ℝ) (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    (Agrees : Candidate → Sample → Prop)
    {level τ ε γ δ H Fbudget : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hF_pos : 0 < Fbudget)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : Sample =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample => level ≤ density c sample) sample))
    (hBudget : (4 / δ) * ((1 / H + 1 / Fbudget) / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ c : Candidate, c ∈ Good →
        Probability.avg (fun sample : Sample =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H + 1 / Fbudget)
    (hdegree_bound :
      ∀ c : Candidate, c ∈ Good → (poly c).totalDegree ≤ D)
    (hagree_low :
      ∀ c : Candidate, c ∈ Good →
        ∀ sample : Sample, Agrees c sample →
          (manifoldRestrictionPolynomial (F := F)
            (z sample) (y₁ sample) (y₂ sample) (poly c)).totalDegree ≤ d)
    (hagreement_gt :
      ∀ c : Candidate, c ∈ Good →
        (D : ℝ) / (Fintype.card F : ℝ) < eventProb (Agrees c)) :
    ∃ c : Candidate, c ∈ Good ∧ (poly c).totalDegree ≤ d ∧ τ ≤ global c := by
  rcases exists_heavy_candidate_of_mr_additive_sampler_budget
      (Ω := Sample) (ι := Candidate)
      Good density global
      (level := level) (τ := τ) (ε := ε) (γ := γ)
      (δ := δ) (H := H) (F := Fbudget)
      hε_pos hH_pos hF_pos hε_le hCard hMass hBudget hvar with
    ⟨c, hc, hheavy⟩
  have hdegree : (poly c).totalDegree ≤ d :=
    totalDegree_le_of_sampledAgreement_gt_manifoldRestriction_bound
      (K := K) (F := F) (Sample := Sample) (Candidate := Candidate)
      (m := m) (d := d) (D := D) (z := z) (y₁ := y₁) (y₂ := y₂)
      hpoint poly Agrees c
      (hdegree_bound c hc)
      (hagree_low c hc)
      (hagreement_gt c hc)
  exact ⟨c, hc, hdegree, hheavy⟩

/--
Candidate selection with local trivariate polynomials: if, for every `c ∈ Good`, agreeing
samples identify the manifold restriction of `poly c` with a local polynomial of degree at most
`d`, and the sampler hypotheses hold, then some `c ∈ Good` has total degree at most `d` and
`τ ≤ global c`.
-/
theorem exists_lowDegree_heavy_candidate_of_additive_sampler_and_manifoldLocalPolynomial
    {z : Sample → ManifoldAmbient F m}
    {y₁ y₂ : Sample → ManifoldDirection K m}
    [DecidableEq Candidate]
    (hpoint : PointMarginalDomination z)
    (Good : Finset Candidate)
    (density : Candidate → Sample → ℝ) (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    (localPoly : Candidate → Sample → MvPolynomial (Fin 3) F)
    (Agrees : Candidate → Sample → Prop)
    {level τ ε γ δ H Fbudget : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hF_pos : 0 < Fbudget)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : Sample =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample => level ≤ density c sample) sample))
    (hBudget : (4 / δ) * ((1 / H + 1 / Fbudget) / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ c : Candidate, c ∈ Good →
        Probability.avg (fun sample : Sample =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H + 1 / Fbudget)
    (hdegree_bound :
      ∀ c : Candidate, c ∈ Good → (poly c).totalDegree ≤ D)
    (hlocal_degree :
      ∀ c : Candidate, c ∈ Good →
        ∀ sample : Sample, (localPoly c sample).totalDegree ≤ d)
    (hagree_eq :
      ∀ c : Candidate, c ∈ Good →
        ∀ sample : Sample, Agrees c sample →
          manifoldRestrictionPolynomial (F := F)
            (z sample) (y₁ sample) (y₂ sample) (poly c) =
              localPoly c sample)
    (hagreement_gt :
      ∀ c : Candidate, c ∈ Good →
        (D : ℝ) / (Fintype.card F : ℝ) < eventProb (Agrees c)) :
    ∃ c : Candidate, c ∈ Good ∧ (poly c).totalDegree ≤ d ∧ τ ≤ global c := by
  apply exists_lowDegree_heavy_candidate_of_additive_sampler_and_manifoldRestriction
    (K := K) (F := F) (Sample := Sample) (Candidate := Candidate)
    (m := m) (d := d) (D := D) (z := z) (y₁ := y₁) (y₂ := y₂)
    hpoint Good density global poly Agrees
    hε_pos hH_pos hF_pos hε_le hCard hMass hBudget hvar
    hdegree_bound
  · intro c hc sample hagree
    rw [hagree_eq c hc sample hagree]
    exact hlocal_degree c hc sample
  · exact hagreement_gt

end

end
end PCP.MRLowDegree
