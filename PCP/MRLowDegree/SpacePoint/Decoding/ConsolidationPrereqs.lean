import PCP.MRLowDegree.Degree.ManifoldReduction
import PCP.MRLowDegree.Section6.Consolidation.ListPruning
import PCP.MRLowDegree.Section6.Consolidation.PrunedSampler

/-!
# Degree consolidation for the space-point decoder (Lemma 10.2)

This file proves the algebraic and finite sampler steps of the degree-consolidation half of
Lemma 10.2 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*:
degree reduction from many low-degree chart restrictions
(`degree_le_d0_of_many_degree_d0_restrictions`), pruning of a high-degree candidate list
(`prune_highDegree_candidates_to_degree_d0`), and selection of a globally heavy low-degree
candidate (`spacePoint_pruned_degreeConsolidation_selects_lowDegree_candidate`).  The statements
are phrased over the space-point chart sampler `(z,y₁,y₂)`, represented by
`ManifoldLDTView K F m`.

The high-degree decoder and list production, the sampler variance theorem, and the final
constants for Lemma 10.2 are not treated here.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Probability Codes

noncomputable section

variable {K F Candidate : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {m d0 : ℕ}

/-- The restriction of a global polynomial `P` to a space-point chart has total degree `≤ d0`. -/
def spacePointRestrictionDegreeLE
    (P : MvPolynomial (Fin m) F) (view : ManifoldLDTView K F m) (d0 : ℕ) : Prop :=
  (manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P).totalDegree ≤ d0

omit [Fintype K] [Fintype F] [DecidableEq F] in
/--
If the top homogeneous part of `P` is nonzero at the chart base point `z`, then
the chart restriction still has degree above `d0`.
-/
theorem topHomogeneousCoefficient_survives_random_manifold
    (P : MvPolynomial (Fin m) F) (view : ManifoldLDTView K F m)
    (hcoeff :
      MvPolynomial.eval view.1 (homogeneousDegreePart P.totalDegree P) ≠ 0)
    (hhigh : d0 < P.totalDegree) :
    d0 <
      (manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P).totalDegree := by
  by_contra hnot
  have hlow :
      (manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P).totalDegree ≤
        d0 :=
    Nat.le_of_not_gt hnot
  exact hcoeff
    (topHomogeneous_eval_eq_zero_of_manifoldRestriction_totalDegree_le
      (K := K) (F := F) view.1 view.2.1 view.2.2 P hlow hhigh)

/--
The algebraic degree-reduction statement of Lemma 10.2 for space-point
charts.  A polynomial of ambient degree `≤ m * d0` whose chart restrictions
have degree `≤ d0` with probability more than `(m·d0)/|F| + 1/|F|` has degree `≤ d0`.

Schwartz–Zippel alone needs only the `(m·d0)/|F|` term; the extra `1 / |F|` matches the
paper's threshold for the nonzero-normalized space-point sampler.
-/
theorem degree_le_d0_of_many_degree_d0_restrictions
    (P : MvPolynomial (Fin m) F)
    (hdeg : P.totalDegree ≤ m * d0)
    (hmany :
      (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
        eventProb (fun view : ManifoldLDTView K F m =>
          spacePointRestrictionDegreeLE (K := K) (F := F) P view d0)) :
    P.totalDegree ≤ d0 := by
  have hinv_nonneg : 0 ≤ (1 / (Fintype.card F : ℝ) : ℝ) := by
    positivity
  have hmany' :
      (m * d0 : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun view : ManifoldLDTView K F m =>
          spacePointRestrictionDegreeLE (K := K) (F := F) P view d0) := by
    linarith
  let poly : Unit → MvPolynomial (Fin m) F := fun _ => P
  let Agrees : Unit → ManifoldLDTView K F m → Prop :=
    fun _ view => spacePointRestrictionDegreeLE (K := K) (F := F) P view d0
  have hdegree :
      (poly ()).totalDegree ≤ d0 :=
    totalDegree_le_of_sampledAgreement_gt_manifoldRestriction_bound
      (K := K) (F := F) (Sample := ManifoldLDTView K F m) (Candidate := Unit)
      (m := m) (d := d0) (D := m * d0)
      (z := fun view : ManifoldLDTView K F m => view.1)
      (y₁ := fun view : ManifoldLDTView K F m => view.2.1)
      (y₂ := fun view : ManifoldLDTView K F m => view.2.2)
      pointMarginalDomination_manifoldViewBase poly Agrees () hdeg
      (by
        intro view hview
        exact hview)
      (by
        simpa [Agrees] using hmany')
  simpa [poly] using hdegree

/--
Candidate-indexed form of `degree_le_d0_of_many_degree_d0_restrictions`, used for each
candidate before pruning a high-degree decoder list.
-/
theorem highDegreeCandidate_degree_le_of_many_lowDegree_restrictions
    (poly : Candidate → MvPolynomial (Fin m) F)
    (Agrees : Candidate → ManifoldLDTView K F m → Prop)
    (c : Candidate)
    (hdeg : (poly c).totalDegree ≤ m * d0)
    (hagree_low :
      ∀ view : ManifoldLDTView K F m, Agrees c view →
        spacePointRestrictionDegreeLE (K := K) (F := F) (poly c) view d0)
    (hmany :
      (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
        eventProb (Agrees c)) :
    (poly c).totalDegree ≤ d0 := by
  have hagree_le_low :
      eventProb (Agrees c) ≤
        eventProb (fun view : ManifoldLDTView K F m =>
          spacePointRestrictionDegreeLE (K := K) (F := F) (poly c) view d0) :=
    eventProb_mono (hagree_low)
  exact degree_le_d0_of_many_degree_d0_restrictions
    (K := K) (F := F) (m := m) (d0 := d0) (poly c) hdeg
    (lt_of_lt_of_le hmany hagree_le_low)

/--
Prune a high-degree candidate list to the candidates whose explanation event has probability
more than `(m·d0 + 1)/|F|`.  If every candidate has degree `≤ m·d0` and restricts to degree
`≤ d0` on every view it explains, the retained candidates have degree `≤ d0`.  If `|Good|·(m·d0 + 1)/|F| ≤ ε`, the
pruned list `GoodLow` still covers all but `δ + ε` of the views (a union bound over the
discarded candidates).
-/
theorem prune_highDegree_candidates_to_degree_d0
    [DecidableEq Candidate]
    (Good : Finset Candidate)
    (Consistent : ManifoldLDTView K F m → Prop)
    (Explains : Candidate → ManifoldLDTView K F m → Prop)
    (poly : Candidate → MvPolynomial (Fin m) F)
    {δ ε : ℝ}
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
    (hFull :
      1 - δ ≤
        eventProb (fun view : ManifoldLDTView K F m =>
          ¬ Consistent view ∨ ListSoundness.goodIndexedEvent Good Explains view)) :
    ∃ GoodLow : Finset Candidate,
      (∀ c : Candidate, c ∈ GoodLow →
        c ∈ Good ∧
          (poly c).totalDegree ≤ d0 ∧
            (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) <
              eventProb (Explains c)) ∧
        1 - δ - ε ≤
          eventProb (fun view : ManifoldLDTView K F m =>
            ¬ Consistent view ∨
              ListSoundness.goodIndexedEvent GoodLow Explains view) := by
  classical
  let θ : ℝ :=
    (m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)
  have hθ_nonneg : 0 ≤ θ := by
    positivity
  refine ⟨usefulSublist Good Explains θ, ?_, ?_⟩
  · intro c hc
    have hc' :
        c ∈ Good ∧ θ < eventProb (Explains c) :=
      mem_usefulSublist_iff.1 hc
    have hdegree : (poly c).totalDegree ≤ d0 :=
      highDegreeCandidate_degree_le_of_many_lowDegree_restrictions
        (K := K) (F := F) (Candidate := Candidate) (m := m) (d0 := d0)
        poly Explains c (hdegree_bound c hc'.1) (hexplains_low c hc'.1)
        (by
          simpa [θ] using hc'.2)
    exact ⟨hc'.1, hdegree, by simpa [θ] using hc'.2⟩
  · have hpruned :=
      (usefulSublist_pruning_consolidation
        (Ω := ManifoldLDTView K F m) Good Consistent Explains
        hθ_nonneg
        (by
          simpa [θ] using hPruneBudget)
        hFull).2
    simpa [θ] using hpruned

omit [Field K] [Algebra K F] [DecidableEq F] in
/--
Selection after pruning: if a low-degree list `GoodLow` of at most `4/δList` candidates
covers mass `γ` at the level threshold, each density has variance at most `1/H + 1/Fbudget`,
`0 < rad ≤ level − τ` and `(4/δList)·((1/H + 1/Fbudget)/rad²) < γ`, then some candidate of `GoodLow` has degree
`≤ d0` and global density at least `τ`.
-/
theorem spacePoint_sampler_consolidation_selects_lowDegree_candidate
    [DecidableEq Candidate]
    (GoodLow : Finset Candidate)
    (density : Candidate → ManifoldLDTView K F m → ℝ)
    (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    {level τ rad γ δList H Fbudget : ℝ}
    (hrad_pos : 0 < rad) (hH_pos : 0 < H) (hFbudget_pos : 0 < Fbudget)
    (hrad_le : rad ≤ level - τ)
    (hCard : (GoodLow.card : ℝ) ≤ 4 / δList)
    (hMass :
      γ ≤ eventProb (fun view : ManifoldLDTView K F m =>
        ListSoundness.goodIndexedEvent GoodLow
          (fun c view => level ≤ density c view) view))
    (hBudget : (4 / δList) * ((1 / H + 1 / Fbudget) / rad ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ c : Candidate, c ∈ GoodLow →
        Probability.avg (fun view : ManifoldLDTView K F m =>
          (density c view - global c) ^ (2 : ℕ)) ≤ 1 / H + 1 / Fbudget)
    (hlow : ∀ c : Candidate, c ∈ GoodLow → (poly c).totalDegree ≤ d0) :
    ∃ c : Candidate, c ∈ GoodLow ∧ (poly c).totalDegree ≤ d0 ∧ τ ≤ global c := by
  rcases exists_heavy_candidate_of_mr_additive_sampler_budget
      (Ω := ManifoldLDTView K F m) (ι := Candidate)
      GoodLow density global
      (level := level) (τ := τ) (ε := rad) (γ := γ)
      (δ := δList) (H := H) (F := Fbudget)
      hrad_pos hH_pos hFbudget_pos hrad_le hCard hMass hBudget hvar with
    ⟨c, hc, hheavy⟩
  exact ⟨c, hc, hlow c hc, hheavy⟩

/--
The finite part of Lemma 10.2 for a high-degree space-point decoder list.  First prune the
candidates whose local restriction explanation mass is at most the top-homogeneous spotting
threshold; every retained candidate has degree `≤ d0`.  Then the additive space-point sampler
variance bound selects one retained candidate with global density at least `τ`.

The paper's high-degree list decoder supplies `Good`, `Consistent`, and `Explains`.
-/
theorem spacePoint_pruned_degreeConsolidation_selects_lowDegree_candidate
    [DecidableEq Candidate]
    (Good : Finset Candidate)
    (Consistent : ManifoldLDTView K F m → Prop)
    (Explains : Candidate → ManifoldLDTView K F m → Prop)
    (density : Candidate → ManifoldLDTView K F m → ℝ)
    (global : Candidate → ℝ)
    (poly : Candidate → MvPolynomial (Fin m) F)
    {δPrune ε β level τ rad γ δList H Fbudget : ℝ}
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
    (hFull :
      1 - δPrune ≤
        eventProb (fun view : ManifoldLDTView K F m =>
          ¬ Consistent view ∨ ListSoundness.goodIndexedEvent Good Explains view))
    (hInconsistent : eventProb (fun view : ManifoldLDTView K F m =>
        ¬ Consistent view) ≤ β)
    (hγ : γ ≤ 1 - δPrune - ε - β)
    (hExplains_level :
      ∀ c : Candidate, ∀ view : ManifoldLDTView K F m,
        c ∈ usefulSublist Good Explains
          ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
        Explains c view → level ≤ density c view)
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
    exact exists_heavy_candidate_of_pruned_mr_additive_sampler_budget
      (Ω := ManifoldLDTView K F m) (ι := Candidate)
      Good Consistent Explains density global
      (θ := θ) (δPrune := δPrune) (ε := ε) (β := β)
      (level := level) (τ := τ) (rad := rad) (γ := γ)
      (δList := δList) (H := H) (Fbudget := Fbudget)
      hθ_nonneg
      (by simpa [θ] using hPruneBudget)
      hFull hInconsistent hγ
      (by
        intro c view hc hExp
        exact hExplains_level c view (by simpa [θ] using hc) hExp)
      hrad_pos hH_pos hFbudget_pos hrad_le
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

end

end
end PCP.MRLowDegree
