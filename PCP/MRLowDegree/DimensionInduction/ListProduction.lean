import PCP.MRLowDegree.DimensionInduction.Selection
import PCP.MRLowDegree.Section6.Consolidation.ListPruning
import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# Section 6 list production in the proof of Lemma 9.1

This file collects the finite Section 6 work used in the
Claim 1 `→` Claim 2 step of Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test
of almost-linear size*.

The main structure, `MRLemma9Section6ListProductionData`, follows the paper.
It starts with a raw Lemma 6.1 list for a sampled view type,
prunes it by Lemma 6.2 at the plane-density threshold `mrLemma9RestrictionThreshold`, and
`MRLemma9Section6ListProductionData.toClaim1ToClaim2ListData` converts the resulting useful list
into the `CandidateList` used by the dimension induction.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

open scoped BigOperators
open Probability Codes

noncomputable section

variable {K F Ω : Type*}
variable [Fintype K] [Field F] [Fintype F] [DecidableEq F]
variable [Fintype Ω] [Nonempty Ω]
variable {k d : ℕ}

/-- The residual loss `(8k - 13) θ_k` of the Section 6 list production in Lemma 9.1, after
pruning. -/
def mrLemma9Section6ResidualLoss
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) : ℝ :=
  (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d

/-- The plane-density threshold `mrLemma9RestrictionThreshold` is nonnegative. -/
theorem mrLemma9RestrictionThreshold_nonneg
    (K F : Type*) [Fintype K] [Fintype F] (k d : ℕ) :
    0 ≤ mrLemma9RestrictionThreshold K F k d := by
  unfold mrLemma9RestrictionThreshold
  positivity

/--
If almost every accepting view is either rejected or explained, then the
accepting-and-explained mass is at least the acceptance mass minus the
unexplained loss.
-/
theorem accept_and_explained_prob_ge_of_reject_or_explained
    (Accept Explained : Ω → Prop) {μ δ : ℝ}
    (hFull : 1 - δ ≤ eventProb (fun ω : Ω => ¬ Accept ω ∨ Explained ω))
    (hAccept : μ ≤ eventProb Accept) :
    μ - δ ≤ eventProb (fun ω : Ω => Accept ω ∧ Explained ω) := by
  classical
  let Good : Ω → Prop := fun ω : Ω => ¬ Accept ω ∨ Explained ω
  let Bad : Ω → Prop := fun ω : Ω => ¬ Good ω
  have hBad : eventProb Bad ≤ δ := by
    have hcomp := eventProb_not_eq_one_sub Good
    dsimp [Bad]
    rw [hcomp]
    linarith
  have hcover :
      ∀ ω : Ω, Accept ω → (Accept ω ∧ Explained ω) ∨ Bad ω := by
    intro ω hω
    by_cases hExplained : Explained ω
    · exact Or.inl ⟨hω, hExplained⟩
    · exact Or.inr (by simp [Bad, Good, hω, hExplained])
  have hmono :
      eventProb Accept ≤
        eventProb (fun ω : Ω => (Accept ω ∧ Explained ω) ∨ Bad ω) :=
    eventProb_mono hcover
  have hor :=
    eventProb_or_le
      (fun ω : Ω => Accept ω ∧ Explained ω) Bad
  linarith

omit [Fintype F] [DecidableEq F] [Nonempty Ω] in
/--
Union bound for accepted mass explained by a finite useful list.

This is the finite conversion from the paper event
`∃ i ∈ T, (Q_i ≡ A)(s)` to the sum of individual accepted-explained masses
stored in `Surface`.
-/
theorem accept_goodIndexedEvent_prob_le_sum
    (Good : Finset (MvPolynomial (Fin k) F))
    (Accept : Ω → Prop)
    (Explains : MvPolynomial (Fin k) F → Ω → Prop) :
    eventProb (fun ω : Ω =>
        Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) ≤
      ∑ P ∈ Good, eventProb (fun ω : Ω => Accept ω ∧ Explains P ω) := by
  classical
  let GoodIdx := {P : MvPolynomial (Fin k) F // P ∈ Good}
  let E : GoodIdx → Ω → Prop := fun P ω => Accept ω ∧ Explains P.1 ω
  have hsubset :
      ∀ ω : Ω,
        Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω →
          ∃ P : GoodIdx, E P ω := by
    intro ω hω
    rcases hω.2 with ⟨P, hP, hExplain⟩
    exact ⟨⟨P, hP⟩, hω.1, hExplain⟩
  have hmono :
      eventProb (fun ω : Ω =>
          Accept ω ∧ ListSoundness.goodIndexedEvent Good Explains ω) ≤
        eventProb (fun ω : Ω => ∃ P : GoodIdx, E P ω) :=
    eventProb_mono hsubset
  have hunion :
      eventProb (fun ω : Ω => ∃ P : GoodIdx, E P ω) ≤
        ∑ P : GoodIdx, eventProb (E P) :=
    eventProb_exists_le_sum E
  have hsum :
      (∑ P : GoodIdx, eventProb (E P)) =
        ∑ P ∈ Good, eventProb (fun ω : Ω => Accept ω ∧ Explains P ω) := by
    rw [← Finset.sum_attach Good]
    rfl
  exact hmono.trans (by simpa [hsum] using hunion)

/--
The data of Lemmas 6.1 and 6.2 of MR in the Claim 1 `→` Claim 2 step of Lemma 9.1.

`Raw` is the Lemma 6.1 list: at most `2 / θ_k` polynomials of degree `≤ 2(k-1)d` that, up to
`rawLoss`, explain every accepting view. `toClaim1ToClaim2ListData` prunes it at
`mrLemma9RestrictionThreshold`, so the retained list has the plane-use
lower bound required for Lemma 6.5 while still explaining enough accepted
consistency mass for Lemma 6.3. The remaining fields identify the view probabilities with the
masses recorded in `surface`.
-/
structure MRLemma9Section6ListProductionData
    (K F Ω : Type*) [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    [Fintype Ω] [Nonempty Ω]
    (surface : Surface F k) (d : ℕ) where
  Accept : Ω → Prop
  Explains : MvPolynomial (Fin k) F → Ω → Prop
  Raw : Finset (MvPolynomial (Fin k) F)
  rawLoss : ℝ
  pruneLoss : ℝ
  raw_card_bound :
    (Raw.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F k d
  raw_degree_bound :
    ∀ P : MvPolynomial (Fin k) F, P ∈ Raw →
      P.totalDegree ≤ 2 * (k - 1) * d
  raw_full_explained :
    1 - rawLoss ≤
      eventProb (fun view : Ω =>
        ¬ Accept view ∨
          ListSoundness.goodIndexedEvent Raw Explains view)
  prune_budget :
    (Raw.card : ℝ) * mrLemma9RestrictionThreshold K F k d ≤ pruneLoss
  total_loss_le_paper :
    rawLoss + pruneLoss ≤ mrLemma9Section6ResidualLoss K F k d
  acceptance_prob_eq :
    eventProb Accept = surface.consistency
  planeExplainedMass_eq :
    ∀ P : MvPolynomial (Fin k) F,
      surface.planeExplainedMass P = eventProb (Explains P)
  acceptExplainedMass_eq :
    ∀ P : MvPolynomial (Fin k) F,
      surface.acceptExplainedMass P =
        eventProb (fun view : Ω => Accept view ∧ Explains P view)

namespace MRLemma9Section6ListProductionData

/--
Lemmas 6.1 and 6.2 of MR, in the finite form needed by Lemma 9.1: the pruned useful sublist of
`Raw` is a `CandidateList` for the Claim 1 `→` Claim 2 step.
-/
def toClaim1ToClaim2ListData
    {surface : Surface F k}
    (data : MRLemma9Section6ListProductionData K F Ω surface d) :
    CandidateList K F surface d where
  Good := usefulSublist data.Raw data.Explains
    (mrLemma9RestrictionThreshold K F k d)
  card_bound := by
    classical
    have hcard :
        ((usefulSublist data.Raw data.Explains
          (mrLemma9RestrictionThreshold K F k d)).card : ℝ) ≤
          (data.Raw.card : ℝ) := by
      exact_mod_cast
        Finset.card_le_card (by
          intro P hP
          exact (mem_usefulSublist_iff.1 hP).1)
    exact hcard.trans data.raw_card_bound
  degree_bound := by
    classical
    intro P hP
    exact data.raw_degree_bound P (mem_usefulSublist_iff.1 hP).1
  plane_mass_gt_threshold := by
    classical
    intro P hP
    have huse := (mem_usefulSublist_iff.1 hP).2
    simpa [data.planeExplainedMass_eq P] using huse
  residual_explained := by
    classical
    intro γ hγ_pos hγ_le
    let threshold := mrLemma9RestrictionThreshold K F k d
    let Useful := usefulSublist data.Raw data.Explains threshold
    have hthreshold_nonneg : 0 ≤ threshold := by
      dsimp [threshold]
      exact mrLemma9RestrictionThreshold_nonneg K F k d
    have hpruned :=
      (usefulSublist_pruning_consolidation
        (Ω := Ω)
        data.Raw data.Accept data.Explains
        (θ := threshold) (δ := data.rawLoss) (ε := data.pruneLoss)
        hthreshold_nonneg data.prune_budget data.raw_full_explained).2
    have hFull :
        1 - (data.rawLoss + data.pruneLoss) ≤
          eventProb (fun view : Ω =>
            ¬ data.Accept view ∨
              ListSoundness.goodIndexedEvent Useful data.Explains view) := by
      dsimp [Useful, threshold] at hpruned ⊢
      linarith
    have hAccept :
        γ ≤ eventProb data.Accept := by
      rw [data.acceptance_prob_eq]
      exact hγ_le
    have hExplained :
        γ - (data.rawLoss + data.pruneLoss) ≤
          eventProb (fun view : Ω =>
            data.Accept view ∧
              ListSoundness.goodIndexedEvent Useful data.Explains view) :=
      accept_and_explained_prob_ge_of_reject_or_explained
        (Ω := Ω) data.Accept
        (fun view : Ω =>
          ListSoundness.goodIndexedEvent Useful data.Explains view)
        hFull hAccept
    have hUnion :
        eventProb (fun view : Ω =>
            data.Accept view ∧
              ListSoundness.goodIndexedEvent Useful data.Explains view) ≤
          ∑ P ∈ Useful, surface.acceptExplainedMass P := by
      calc
        eventProb (fun view : Ω =>
            data.Accept view ∧
              ListSoundness.goodIndexedEvent Useful data.Explains view)
            ≤ ∑ P ∈ Useful,
                eventProb (fun view : Ω => data.Accept view ∧ data.Explains P view) :=
              accept_goodIndexedEvent_prob_le_sum
                (Ω := Ω) Useful data.Accept data.Explains
        _ = ∑ P ∈ Useful, surface.acceptExplainedMass P := by
              apply Finset.sum_congr rfl
              intro P _hP
              rw [data.acceptExplainedMass_eq P]
    have hloss :
        γ - mrLemma9Section6ResidualLoss K F k d ≤
          γ - (data.rawLoss + data.pruneLoss) := by
      linarith [data.total_loss_le_paper]
    exact hloss.trans (hExplained.trans hUnion)

end MRLemma9Section6ListProductionData

end

end
end PCP.MRLowDegree
