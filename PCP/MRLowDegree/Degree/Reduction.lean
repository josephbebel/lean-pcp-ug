import PCP.Composition.Soundness
import PCP.MRLowDegree.Section8.Spotting.Polynomial

/-!
# Degree reduction from sampled agreement (Lemma 10.2)

Lemma 10.2 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
uses a degree-preservation fact: if a global polynomial has degree `> d`, then only a small
fraction of sampled subspaces see a restriction of degree `≤ d`.  Consequently any candidate
whose restriction agrees with the local degree-`≤ d` oracle on more than that fraction has
global degree `≤ d`.

This file proves that implication for abstract predicates
(`globalLowDegree_of_sampledAgreement_gt_restrictionLowDegree_bound`), and the bound on the
low-degree-restriction event when it is covered by the vanishing of a nonzero top coefficient
polynomial `topCoeff` at the sampled base point (Schwartz–Zippel) or by a degenerate sample
(`globalLowDegree_of_sampledAgreement_gt_topCoeff_spotting_bound`).
-/

namespace PCP.MRLowDegree
section
open Probability

noncomputable section

variable {Sample Candidate : Type*}

/--
Degree reduction from sampled agreement.  If agreement implies that the sampled restriction is
low degree (`hagree_low`), and a candidate that is not globally low degree has low-degree
restrictions with probability at most `bad`, then agreement with probability more than `bad`
forces the candidate to be globally low degree.
-/
theorem globalLowDegree_of_sampledAgreement_gt_restrictionLowDegree_bound
    [Fintype Sample]
    (Agrees RestrictionLowDegree : Candidate → Sample → Prop)
    (GlobalLowDegree : Candidate → Prop) (c : Candidate) {bad : ℝ}
    (hagree_low :
      ∀ s : Sample, Agrees c s → RestrictionLowDegree c s)
    (hrestriction_bound_of_not_global :
      ¬ GlobalLowDegree c → eventProb (RestrictionLowDegree c) ≤ bad)
    (hagreement_gt : bad < eventProb (Agrees c)) :
    GlobalLowDegree c := by
  by_contra hnot_global
  have hagree_le_low :
      eventProb (Agrees c) ≤ eventProb (RestrictionLowDegree c) :=
    eventProb_mono hagree_low
  have hlow_le_bad := hrestriction_bound_of_not_global hnot_global
  linarith

/--
The same implication for every candidate of a finite list: if each listed candidate has sampled
agreement above the bound `bad` for high-degree candidates, each is globally low degree.
-/
theorem globalLowDegree_on_finset_of_sampledAgreement_gt_restrictionLowDegree_bound
    [Fintype Sample]
    (Good : Finset Candidate)
    (Agrees RestrictionLowDegree : Candidate → Sample → Prop)
    (GlobalLowDegree : Candidate → Prop) {bad : ℝ}
    (hagree_low :
      ∀ c : Candidate, c ∈ Good →
        ∀ s : Sample, Agrees c s → RestrictionLowDegree c s)
    (hrestriction_bound_of_not_global :
      ∀ c : Candidate, c ∈ Good →
        ¬ GlobalLowDegree c → eventProb (RestrictionLowDegree c) ≤ bad)
    (hagreement_gt :
      ∀ c : Candidate, c ∈ Good → bad < eventProb (Agrees c)) :
    ∀ c : Candidate, c ∈ Good → GlobalLowDegree c := by
  intro c hc
  exact globalLowDegree_of_sampledAgreement_gt_restrictionLowDegree_bound
    Agrees RestrictionLowDegree GlobalLowDegree c
    (hagree_low c hc)
    (hrestriction_bound_of_not_global c hc)
    (hagreement_gt c hc)

section TopCoefficientSpotting

/--
The union bound of the degree-preservation step in Lemma 10.2.  Suppose every sample with a
low-degree restriction either has the nonzero polynomial `topCoeff` (of degree at most `D`)
vanishing at its base point, or is degenerate. If the base point's marginal is dominated by the
uniform distribution, then the low-degree-restriction event has probability at most
`D / |K| + Pr[Degenerate]`, by Schwartz–Zippel for the first event.
-/
theorem eventProb_restrictionLowDegree_le_degree_div_card_add_degenerate
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Sample] {n D : ℕ}
    {point : Sample → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (RestrictionLowDegree Degenerate : Sample → Prop)
    (topCoeff : MvPolynomial (Fin n) K)
    (htop_ne : topCoeff ≠ 0) (htop_deg : topCoeff.totalDegree ≤ D)
    (hcover :
      ∀ s : Sample, RestrictionLowDegree s →
        MvPolynomial.eval (point s) topCoeff = 0 ∨ Degenerate s) :
    eventProb RestrictionLowDegree ≤
      (D : ℝ) / (Fintype.card K : ℝ) + eventProb Degenerate := by
  let TopZero : Sample → Prop :=
    fun s => MvPolynomial.eval (point s) topCoeff = 0
  have hunion :
      eventProb RestrictionLowDegree ≤
        eventProb TopZero + eventProb Degenerate + eventProb (fun _s : Sample => False) :=
    eventProb_union3_le
      (Ω := Sample)
      (Bad := RestrictionLowDegree) (A := TopZero)
      (B := Degenerate) (C := fun _s : Sample => False)
      (by
        intro s hs
        rcases hcover s hs with hzero | hdeg
        · exact Or.inl hzero
        · exact Or.inr (Or.inl hdeg))
  have htop :
      eventProb TopZero ≤ (D : ℝ) / (Fintype.card K : ℝ) :=
    eventProb_polynomial_spotting_failure_le_degree_div_card
      (Ω := Sample) (K := K) (n := n) (d := D)
      hpoint TopZero topCoeff htop_ne htop_deg (by
        intro s hs
        exact hs)
  rw [eventProb_false] at hunion
  linarith

/--
The preceding union bound with the degeneracy probability bounded by `β`:
`Pr[RestrictionLowDegree] ≤ D / |K| + β`.
-/
theorem eventProb_restrictionLowDegree_le_degree_div_card_add_degenerate_bound
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Sample] {n D : ℕ}
    {point : Sample → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (RestrictionLowDegree Degenerate : Sample → Prop)
    (topCoeff : MvPolynomial (Fin n) K)
    {β : ℝ}
    (htop_ne : topCoeff ≠ 0) (htop_deg : topCoeff.totalDegree ≤ D)
    (hcover :
      ∀ s : Sample, RestrictionLowDegree s →
        MvPolynomial.eval (point s) topCoeff = 0 ∨ Degenerate s)
    (hdegenerate : eventProb Degenerate ≤ β) :
    eventProb RestrictionLowDegree ≤
      (D : ℝ) / (Fintype.card K : ℝ) + β := by
  have h := eventProb_restrictionLowDegree_le_degree_div_card_add_degenerate
    (K := K) (Sample := Sample) (n := n) (D := D)
    (point := point) hpoint RestrictionLowDegree Degenerate topCoeff
    htop_ne htop_deg hcover
  linarith

/--
Degree reduction for Lemma 10.2 via a top-coefficient polynomial. If a candidate that is not
globally low degree has a nonzero top-coefficient polynomial `topCoeff c` of degree at most `D`
whose vanishing or a degenerate sample (of probability at most `β`) covers every low-degree
restriction, then sampled agreement with probability more than `D / |K| + β` forces the
candidate to be globally low degree.
-/
theorem globalLowDegree_of_sampledAgreement_gt_topCoeff_spotting_bound
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Sample] {n D : ℕ}
    {point : Sample → Fin n → K}
    (hpoint : PointMarginalDomination point)
    (Agrees RestrictionLowDegree Degenerate : Candidate → Sample → Prop)
    (GlobalLowDegree : Candidate → Prop)
    (topCoeff : Candidate → MvPolynomial (Fin n) K)
    (c : Candidate) {β : ℝ}
    (hagree_low :
      ∀ s : Sample, Agrees c s → RestrictionLowDegree c s)
    (htop_ne : ¬ GlobalLowDegree c → topCoeff c ≠ 0)
    (htop_deg : ¬ GlobalLowDegree c → (topCoeff c).totalDegree ≤ D)
    (hcover :
      ¬ GlobalLowDegree c →
        ∀ s : Sample, RestrictionLowDegree c s →
          MvPolynomial.eval (point s) (topCoeff c) = 0 ∨ Degenerate c s)
    (hdegenerate : ¬ GlobalLowDegree c → eventProb (Degenerate c) ≤ β)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card K : ℝ) + β < eventProb (Agrees c)) :
    GlobalLowDegree c := by
  apply globalLowDegree_of_sampledAgreement_gt_restrictionLowDegree_bound
    (Agrees := Agrees) (RestrictionLowDegree := RestrictionLowDegree)
    (GlobalLowDegree := GlobalLowDegree) (c := c)
    hagree_low ?_ hagreement_gt
  intro hnot_global
  exact eventProb_restrictionLowDegree_le_degree_div_card_add_degenerate_bound
    (K := K) (Sample := Sample) (n := n) (D := D) (point := point)
    hpoint (RestrictionLowDegree c) (Degenerate c) (topCoeff c)
    (htop_ne hnot_global) (htop_deg hnot_global)
    (hcover hnot_global) (hdegenerate hnot_global)

end TopCoefficientSpotting

end

end
end PCP.MRLowDegree
