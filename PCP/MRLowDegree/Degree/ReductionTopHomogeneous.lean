import PCP.MRLowDegree.Degree.TopHomogeneousPart
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Degree reduction using the top homogeneous part

`PCP.MRLowDegree.globalLowDegree_of_sampledAgreement_gt_topCoeff_spotting_bound` proves the
degree-reduction step of Lemma 10.2 of Moshkovitz–Raz (MR), *Sub-constant error low degree test
of almost-linear size*, for an abstract `topCoeff` polynomial.  This file takes `topCoeff` to be
the top homogeneous part of the candidate polynomial.  The remaining geometric hypothesis
(`hcover`) is: if a polynomial of degree `> d` restricts to degree `≤ d` on a nondegenerate
sampled subspace, then its top homogeneous part vanishes at the sampled base point.

The second theorem combines this with the sampler step
`exists_heavy_candidate_of_mr_additive_sampler_budget`, which selects a candidate with global
agreement at least `τ` from a short list `Good`.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Sample Candidate : Type*}

/--
Degree reduction for Lemma 10.2 with the top homogeneous part. Suppose the candidate `poly c`
has total degree at most `D`, and, if its degree exceeds `d`, every low-degree restriction is
covered by the vanishing of its top homogeneous part at the base point or by a degenerate sample
of probability at most `β`. Then sampled agreement with probability more than `D / |K| + β`
forces `(poly c).totalDegree ≤ d`.
-/
theorem totalDegree_le_of_sampledAgreement_gt_topHomogeneous_spotting_bound
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Sample] {n d D : ℕ}
    {point : Sample → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Agrees RestrictionLowDegree Degenerate : Candidate → Sample → Prop)
    (c : Candidate) {β : ℝ}
    (hdegree_bound : (poly c).totalDegree ≤ D)
    (hagree_low :
      ∀ sample : Sample, Agrees c sample → RestrictionLowDegree c sample)
    (hcover :
      d < (poly c).totalDegree →
        ∀ sample : Sample, RestrictionLowDegree c sample →
          MvPolynomial.eval (point sample)
              (homogeneousDegreePart (poly c).totalDegree (poly c)) = 0 ∨
            Degenerate c sample)
    (hdegenerate :
      d < (poly c).totalDegree → eventProb (Degenerate c) ≤ β)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card K : ℝ) + β < eventProb (Agrees c)) :
    (poly c).totalDegree ≤ d := by
  let GlobalLowDegree : Candidate → Prop :=
    fun c => (poly c).totalDegree ≤ d
  let topCoeff : Candidate → MvPolynomial (Fin n) K :=
    fun c => homogeneousDegreePart (poly c).totalDegree (poly c)
  have hglobal : GlobalLowDegree c :=
    globalLowDegree_of_sampledAgreement_gt_topCoeff_spotting_bound
      (K := K) (Sample := Sample) (Candidate := Candidate)
      (n := n) (D := D) (point := point)
      hpoint Agrees RestrictionLowDegree Degenerate GlobalLowDegree topCoeff c
      (β := β)
      hagree_low
      (by
        intro hnot
        apply topHomogeneousPart_ne_zero
        intro hpoly_zero
        apply hnot
        simp [hpoly_zero, GlobalLowDegree])
      (by
        intro _hnot
        exact (topHomogeneousPart_totalDegree_le (poly c)).trans hdegree_bound)
      (by
        intro hnot
        exact hcover (Nat.lt_of_not_ge hnot))
      (by
        intro hnot
        exact hdegenerate (Nat.lt_of_not_ge hnot))
      hagreement_gt
  exact hglobal

/--
Candidate selection for Lemma 10.2 with the top homogeneous part. Under the hypotheses of the
sampler step `exists_heavy_candidate_of_mr_additive_sampler_budget` and those of
`totalDegree_le_of_sampledAgreement_gt_topHomogeneous_spotting_bound` for every `c ∈ Good`,
there is a candidate `c ∈ Good` of total degree at most `d` with global agreement
`τ ≤ global c`.
-/
theorem exists_lowDegree_heavy_candidate_of_additive_sampler_and_topHomogeneous_spotting
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Sample] [DecidableEq Candidate] {n d D : ℕ}
    {point : Sample → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (Good : Finset Candidate)
    (density : Candidate → Sample → ℝ) (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin n) K)
    (Agrees RestrictionLowDegree Degenerate : Candidate → Sample → Prop)
    {level τ ε γ δ H F β : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hF_pos : 0 < F)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun sample : Sample =>
        ListSoundness.goodIndexedEvent Good
          (fun c sample => level ≤ density c sample) sample))
    (hBudget : (4 / δ) * ((1 / H + 1 / F) / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ c : Candidate, c ∈ Good →
        Probability.avg (fun sample : Sample =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H + 1 / F)
    (hdegree_bound :
      ∀ c : Candidate, c ∈ Good → (poly c).totalDegree ≤ D)
    (hagree_low :
      ∀ c : Candidate, c ∈ Good →
        ∀ sample : Sample, Agrees c sample → RestrictionLowDegree c sample)
    (hcover :
      ∀ c : Candidate, c ∈ Good →
        d < (poly c).totalDegree →
          ∀ sample : Sample, RestrictionLowDegree c sample →
            MvPolynomial.eval (point sample)
                (homogeneousDegreePart (poly c).totalDegree (poly c)) = 0 ∨
              Degenerate c sample)
    (hdegenerate :
      ∀ c : Candidate, c ∈ Good →
        d < (poly c).totalDegree → eventProb (Degenerate c) ≤ β)
    (hagreement_gt :
      ∀ c : Candidate, c ∈ Good →
        (D : ℝ) / (Fintype.card K : ℝ) + β < eventProb (Agrees c)) :
    ∃ c : Candidate, c ∈ Good ∧ (poly c).totalDegree ≤ d ∧ τ ≤ global c := by
  rcases exists_heavy_candidate_of_mr_additive_sampler_budget
      (Ω := Sample) (ι := Candidate)
      Good density global
      (level := level) (τ := τ) (ε := ε) (γ := γ)
      (δ := δ) (H := H) (F := F)
      hε_pos hH_pos hF_pos hε_le hCard hMass hBudget hvar with
    ⟨c, hc, hheavy⟩
  have hdegree : (poly c).totalDegree ≤ d :=
    totalDegree_le_of_sampledAgreement_gt_topHomogeneous_spotting_bound
      (K := K) (Sample := Sample) (Candidate := Candidate)
      (n := n) (d := d) (D := D) (point := point)
      hpoint poly Agrees RestrictionLowDegree Degenerate c
      (β := β)
      (hdegree_bound c hc)
      (hagree_low c hc)
      (hcover c hc)
      (hdegenerate c hc)
      (hagreement_gt c hc)
  exact ⟨c, hc, hdegree, hheavy⟩

end

end
end PCP.MRLowDegree
