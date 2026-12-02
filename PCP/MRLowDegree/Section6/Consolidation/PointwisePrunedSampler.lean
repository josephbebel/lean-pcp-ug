import Probability.Events.Bounds
import Probability.Events.Product
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.Section6.Consolidation.PrunedSampler

/-!
# Pointwise list pruning and consolidation for Lemma 10.2

Lemma 10.2 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
applies the list-production theorem to the pointwise quantity

`E_s Pr_x[A(s)(x) ≠ A(x) ∨ some candidate explains s]`.

`PCP.MRLowDegree.Section6.Consolidation.PrunedSampler` first thresholds this into a view-level
consistency event.  This file keeps the pointwise expectation through the pruning step of
Lemma 6.2 (`usefulSublist_pointwise_pruning_consolidation`), so the only loss is the union bound
`|Good| θ` over discarded candidates, and then proves the consolidation of Lemma 6.3 in this
form (`exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation`,
`exists_heavy_candidate_of_pointwise_pruned_sampler_consolidation`).
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Ω X ι : Type*}

theorem avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    Probability.avg (fun ω : Ω => f ω + g ω) = Probability.avg f + Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, add_div]

theorem avg_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    Probability.avg (fun ω : Ω => 1 - f ω) = 1 - Probability.avg f := by
  unfold Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, nsmul_eq_mul, sub_div, hcard]

/--
Product probability is unchanged by adjoining an unused right coordinate.
This is the finite Fubini specialization needed to compare a view event with
the corresponding pointwise product event.
-/
theorem eventProb_prod_first_eq [Fintype Ω] [Fintype X] [Nonempty X]
    (E : Ω → Prop) :
    eventProb (fun sample : Ω × X => E sample.1) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_right]
  change Probability.avg (fun ω : Ω => eventProb (fun _x : X => E ω)) = eventProb E
  apply Probability.avg_eq_of_const
  intro ω
  by_cases hω : E ω
  · unfold eventProb Probability.avg
    have hcard : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hω, hcard, Finset.sum_const, nsmul_eq_mul]
  · simp [eventProb, Probability.avg, hω]

/--
Pointwise form of Lemma 6.2.  If the average over views `ω` of
`Pr_x[¬ Accept ω x ∨ some candidate of Good explains ω]` is at least `1 - δ`, then after
discarding the candidates whose explanation probability is at most `θ ≥ 0`, every retained
candidate lies in `Good` with explanation probability above `θ`, and the same average for the
pruned list is at least `1 - δ - ε`, provided `|Good| θ ≤ ε`.
-/
theorem usefulSublist_pointwise_pruning_consolidation
    [Fintype Ω] [Fintype X] [Nonempty X] [DecidableEq ι]
    (Good : Finset ι) (Accept : Ω → X → Prop) (Explains : ι → Ω → Prop)
    {θ δ ε : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δ ≤
        Probability.avg (fun ω : Ω =>
          eventProb (fun x : X =>
            ¬ Accept ω x ∨ ListSoundness.goodIndexedEvent Good Explains ω))) :
    (∀ i : ι, i ∈ usefulSublist Good Explains θ →
        i ∈ Good ∧ θ < eventProb (Explains i)) ∧
      1 - δ - ε ≤
        Probability.avg (fun ω : Ω =>
          eventProb (fun x : X =>
            ¬ Accept ω x ∨
              ListSoundness.goodIndexedEvent
                (usefulSublist Good Explains θ) Explains ω)) := by
  classical
  constructor
  · intro i hi
    exact mem_usefulSublist_iff.1 hi
  · let Useful : Finset ι := usefulSublist Good Explains θ
    let Full : Ω × X → Prop :=
      fun sample : Ω × X =>
        ¬ Accept sample.1 sample.2 ∨
          ListSoundness.goodIndexedEvent Good Explains sample.1
    let Pruned : Ω × X → Prop :=
      fun sample : Ω × X =>
        ¬ Accept sample.1 sample.2 ∨
          ListSoundness.goodIndexedEvent Useful Explains sample.1
    let Low : Ω → Prop :=
      fun ω : Ω =>
        ListSoundness.goodIndexedEvent (lowUseSublist Good Explains θ) Explains ω
    have hLowProb : eventProb Low ≤ ε := by
      dsimp [Low]
      exact (lowUseSublist_explained_prob_le_card_mul
        (Ω := Ω) Good Explains hθ_nonneg).trans hBudget
    have hLowProd :
        eventProb (fun sample : Ω × X => Low sample.1) ≤ ε := by
      rw [eventProb_prod_first_eq (Ω := Ω) (X := X) Low]
      exact hLowProb
    have hcover : ∀ sample : Ω × X, Full sample → Pruned sample ∨ Low sample.1 := by
      intro sample hsample
      rcases hsample with hnot | hexplained
      · exact Or.inl (Or.inl hnot)
      · rcases hexplained with ⟨i, hiGood, hiExplain⟩
        by_cases hiUseful : θ < eventProb (Explains i)
        · exact Or.inl (Or.inr ⟨i, mem_usefulSublist_iff.2 ⟨hiGood, hiUseful⟩,
            hiExplain⟩)
        · have hiLow : eventProb (Explains i) ≤ θ := le_of_not_gt hiUseful
          exact Or.inr ⟨i, mem_lowUseSublist_iff.2 ⟨hiGood, hiLow⟩, hiExplain⟩
    have hPrunedProd :=
      eventProb_ge_sub_of_event_imp_or
        (Ω := Ω × X) (Ideal := Full) (Actual := Pruned)
        (Bad := fun sample : Ω × X => Low sample.1) hcover
    have hFullProd :
        1 - δ ≤ eventProb Full := by
      rw [eventProb_prod_eq_avg_right]
      exact hFull
    have hPrunedAvg :
        eventProb Pruned =
          Probability.avg (fun ω : Ω =>
            eventProb (fun x : X =>
              ¬ Accept ω x ∨
                ListSoundness.goodIndexedEvent Useful Explains ω)) := by
      rw [eventProb_prod_eq_avg_right]
    linarith

/--
If the pointwise error-or-explanation event has probability at least `1 - δ`
and the average accepting mass is at least `μ`, then the accepting mass on
views explained by the list is at least `μ - δ`.
-/
theorem pointwise_explained_acceptMass_ge
    [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    (Accept : Ω → X → Prop) (Explained : Ω → Prop) {μ δ : ℝ}
    (hFull :
      1 - δ ≤
        Probability.avg (fun ω : Ω =>
          eventProb (fun x : X => ¬ Accept ω x ∨ Explained ω)))
    (hAccept :
      μ ≤ Probability.avg (fun ω : Ω => eventProb (Accept ω))) :
    μ - δ ≤
      Probability.avg (fun ω : Ω =>
        Agreement.propIndicator (Explained ω) * eventProb (Accept ω)) := by
  classical
  let GoodMass : Ω → ℝ :=
    fun ω : Ω => eventProb (fun x : X => ¬ Accept ω x ∨ Explained ω)
  let ExplainedMass : Ω → ℝ :=
    fun ω : Ω => Agreement.propIndicator (Explained ω) * eventProb (Accept ω)
  let BadAcceptMass : Ω → ℝ := fun ω : Ω => 1 - GoodMass ω
  have hpoint :
      ∀ ω : Ω, eventProb (Accept ω) = ExplainedMass ω + BadAcceptMass ω := by
    intro ω
    by_cases hExplained : Explained ω
    · have hGood : GoodMass ω = 1 := by
        dsimp [GoodMass]
        unfold eventProb Probability.avg
        have hcard : (Fintype.card X : ℝ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        simp [hExplained, hcard, Finset.sum_const, nsmul_eq_mul]
      simp [ExplainedMass, BadAcceptMass, Agreement.propIndicator, hExplained, hGood]
    · have hGood :
          GoodMass ω = eventProb (fun x : X => ¬ Accept ω x) := by
        dsimp [GoodMass]
        apply congrArg eventProb
        funext x
        simp [hExplained]
      have hnot := eventProb_not_eq_one_sub (fun x : X => Accept ω x)
      simp [ExplainedMass, BadAcceptMass, Agreement.propIndicator, hExplained, hGood]
      linarith
  have havg_point :
      Probability.avg (fun ω : Ω => eventProb (Accept ω)) =
        Probability.avg (fun ω : Ω => ExplainedMass ω + BadAcceptMass ω) :=
    Probability.avg_eq_of_const hpoint
  have havg_split :
      Probability.avg (fun ω : Ω => eventProb (Accept ω)) =
        Probability.avg ExplainedMass + Probability.avg BadAcceptMass := by
    rw [havg_point, avg_add]
  have hbad :
      Probability.avg BadAcceptMass ≤ δ := by
    have hbad_eq : Probability.avg BadAcceptMass = 1 - Probability.avg GoodMass := by
      dsimp [BadAcceptMass]
      rw [avg_one_sub]
    rw [hbad_eq]
    linarith
  linarith

/--
If an explained view has accepting mass at most the density of every explaining
candidate, then the explained accepting mass is controlled by the event that
some useful candidate has density at least `level`, up to the threshold
`level` itself.  This is the thresholding step in MR Lemma 6.3.
-/
theorem explained_acceptMass_le_densityLevelEvent_add_level
    [Fintype X] [Nonempty X] [DecidableEq ι]
    (Useful : Finset ι) (Accept : Ω → X → Prop)
    (Explains : ι → Ω → Prop) (density : ι → Ω → ℝ) {level : ℝ}
    (hlevel_nonneg : 0 ≤ level)
    (hExplains_density :
      ∀ i : ι, ∀ ω : Ω, i ∈ Useful →
        Explains i ω → eventProb (Accept ω) ≤ density i ω) :
    ∀ ω : Ω,
      Agreement.propIndicator
          (ListSoundness.goodIndexedEvent Useful Explains ω) *
          eventProb (Accept ω) ≤
        Agreement.propIndicator
          (ListSoundness.goodIndexedEvent Useful
            (fun i ω => level ≤ density i ω) ω) +
          level := by
  classical
  intro ω
  by_cases hExplained : ListSoundness.goodIndexedEvent Useful Explains ω
  · rcases hExplained with ⟨i, hiUseful, hiExplain⟩
    have hExplainedEvent : ListSoundness.goodIndexedEvent Useful Explains ω :=
      ⟨i, hiUseful, hiExplain⟩
    by_cases hLevel :
        ListSoundness.goodIndexedEvent Useful
          (fun i ω => level ≤ density i ω) ω
    · have hprob : eventProb (Accept ω) ≤ 1 := eventProb_le_one (Accept ω)
      simp [Agreement.propIndicator, hExplainedEvent, hLevel]
      linarith
    · have hnot : ¬ level ≤ density i ω := by
        intro hiLevel
        exact hLevel ⟨i, hiUseful, hiLevel⟩
      have haccept : eventProb (Accept ω) ≤ density i ω :=
        hExplains_density i ω hiUseful hiExplain
      have hlt : density i ω < level := not_le.mp hnot
      simp [Agreement.propIndicator, hExplainedEvent, hLevel]
      linarith
  · by_cases hLevel :
        ListSoundness.goodIndexedEvent Useful
          (fun i ω => level ≤ density i ω) ω
    · simp [Agreement.propIndicator, hExplained, hLevel]
      linarith
    · simp [Agreement.propIndicator, hExplained, hLevel, hlevel_nonneg]

/--
Finite consolidation for Lemma 6.3 in pointwise form.  Suppose the pointwise
error-or-explanation average is at least `1 - δ`, the average accepting mass is at least `μ`,
and on every view explained by a candidate `i ∈ Good` the accepting mass is at most the local
density `density i ω`.  If `0 ≤ μ - δ - eps`, `|Good| ≤ L`, and for every `i ∈ Good` the
probability that `density i ω ≥ global i + eps` is at most `η ≥ 0`, with `L η < eps`, then some
`i ∈ Good` has `global i ≥ μ - δ - 2 eps`.

The argument: explained accepting mass is at least `μ - δ`; on views where no candidate has
local density at least `μ - δ - eps`, that mass is at most `μ - δ - eps`; the remaining views
are covered by the union bound over the list.
-/
theorem exists_heavy_candidate_of_pointwise_sampler_deviation_consolidation
    [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [DecidableEq ι]
    (Good : Finset ι) (Accept : Ω → X → Prop) (Explains : ι → Ω → Prop)
    (density : ι → Ω → ℝ) (global : ι → ℝ)
    {μ δ eps η L : ℝ}
    (hlevel_nonneg : 0 ≤ μ - δ - eps)
    (hFull :
      1 - δ ≤
        Probability.avg (fun ω : Ω =>
          eventProb (fun x : X =>
            ¬ Accept ω x ∨ ListSoundness.goodIndexedEvent Good Explains ω)))
    (hAcceptAvg : μ ≤ Probability.avg (fun ω : Ω => eventProb (Accept ω)))
    (hExplains_density :
      ∀ i : ι, ∀ ω : Ω, i ∈ Good →
        Explains i ω → eventProb (Accept ω) ≤ density i ω)
    (hη_nonneg : 0 ≤ η)
    (hCard : (Good.card : ℝ) ≤ L)
    (hDeviationBudget : L * η < eps)
    (hDeviation :
      ∀ i : ι, i ∈ Good →
        eventProb (fun ω : Ω => global i + eps ≤ density i ω) ≤ η) :
    ∃ i : ι, i ∈ Good ∧ μ - δ - 2 * eps ≤ global i := by
  classical
  let level : ℝ := μ - δ - eps
  let Explained : Ω → Prop :=
    fun ω : Ω => ListSoundness.goodIndexedEvent Good Explains ω
  let DensityExplained : Ω → Prop :=
    fun ω : Ω =>
      ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ density i ω) ω
  have hExplainedMass :
      μ - δ ≤
        Probability.avg (fun ω : Ω =>
          Agreement.propIndicator (Explained ω) * eventProb (Accept ω)) :=
    pointwise_explained_acceptMass_ge
      (Ω := Ω) (X := X) Accept Explained hFull hAcceptAvg
  have hThresholdAvg :
      Probability.avg (fun ω : Ω =>
          Agreement.propIndicator (Explained ω) * eventProb (Accept ω)) ≤
        eventProb DensityExplained + level := by
    have hpoint :=
      explained_acceptMass_le_densityLevelEvent_add_level
        (Ω := Ω) (X := X) Good Accept Explains density
        (level := level)
        (by
          dsimp [level]
          exact hlevel_nonneg)
        (by
          intro i ω hi hExplain
          exact hExplains_density i ω hi hExplain)
    have havg_le :
        Probability.avg (fun ω : Ω =>
            Agreement.propIndicator (Explained ω) * eventProb (Accept ω)) ≤
          Probability.avg (fun ω : Ω =>
            Agreement.propIndicator (DensityExplained ω) + level) :=
      Probability.avg_le_avg' hpoint
    have hright :
        Probability.avg (fun ω : Ω =>
            Agreement.propIndicator (DensityExplained ω) + level) =
          eventProb DensityExplained + level := by
      rw [avg_add_const]
      rfl
    rwa [hright] at havg_le
  by_contra hnone
  have hNoHeavy :
      ∀ i : ι, i ∈ Good → global i < μ - δ - 2 * eps := by
    intro i hi
    have hnot : ¬ μ - δ - 2 * eps ≤ global i := by
      intro hheavy
      exact hnone ⟨i, hi, hheavy⟩
    exact lt_of_not_ge hnot
  have hDensityProb_le : eventProb DensityExplained ≤ (Good.card : ℝ) * η := by
    dsimp [DensityExplained]
    apply ListSoundness.goodIndexedEvent_prob_le_card_mul
    intro i hi
    have hmono :
        eventProb (fun ω : Ω => level ≤ density i ω) ≤
          eventProb (fun ω : Ω => global i + eps ≤ density i ω) := by
      apply eventProb_mono
      intro ω hω
      have hgap : global i + eps < level := by
        dsimp [level]
        have hi := hNoHeavy i hi
        linarith
      exact le_trans (le_of_lt hgap) hω
    exact hmono.trans (hDeviation i hi)
  have hDensityProb_lt : eventProb DensityExplained < eps := by
    have hcardBudget : (Good.card : ℝ) * η ≤ L * η :=
      mul_le_mul_of_nonneg_right hCard hη_nonneg
    exact lt_of_le_of_lt (hDensityProb_le.trans hcardBudget) hDeviationBudget
  have hupper :
      Probability.avg (fun ω : Ω =>
          Agreement.propIndicator (Explained ω) * eventProb (Accept ω)) <
        μ - δ := by
    have htmp : eventProb DensityExplained + level < μ - δ := by
      dsimp [level]
      linarith
    exact lt_of_le_of_lt hThresholdAvg htmp
  linarith

/--
Pointwise pruned-sampler consolidation.  Start from the pointwise error-or-explanation average
`≥ 1 - δ` of Lemma 10.2, prune the candidates with explanation probability at most `θ`
(Lemma 6.2, `|Good| θ ≤ ε`), and threshold the explained accepting mass by local density at
`level ≥ 0`.  If `γ ≤ μ - δ - ε - level`, `0 < rad ≤ level - τ`, the pruned list has at most
`L` candidates, each with density variance at most `κ ≥ 0`, and `L κ / rad² < γ`, then some
retained candidate has `global i ≥ τ`.
-/
theorem exists_heavy_candidate_of_pointwise_pruned_sampler_consolidation
    [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [DecidableEq ι]
    (Good : Finset ι) (Accept : Ω → X → Prop) (Explains : ι → Ω → Prop)
    (density : ι → Ω → ℝ) (global : ι → ℝ)
    {θ δ ε level τ rad κ γ μ L : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hPruneBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δ ≤
        Probability.avg (fun ω : Ω =>
          eventProb (fun x : X =>
            ¬ Accept ω x ∨ ListSoundness.goodIndexedEvent Good Explains ω)))
    (hAcceptAvg : μ ≤ Probability.avg (fun ω : Ω => eventProb (Accept ω)))
    (hMassBudget : γ ≤ μ - δ - ε - level)
    (hlevel_nonneg : 0 ≤ level)
    (hExplains_density :
      ∀ i : ι, ∀ ω : Ω, i ∈ usefulSublist Good Explains θ →
        Explains i ω → eventProb (Accept ω) ≤ density i ω)
    (hrad_pos : 0 < rad) (hrad_le : rad ≤ level - τ) (hκ_nonneg : 0 ≤ κ)
    (hCard : ((usefulSublist Good Explains θ).card : ℝ) ≤ L)
    (hBudget : L * (κ / rad ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ i : ι, i ∈ usefulSublist Good Explains θ →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤ κ) :
    ∃ i : ι, i ∈ usefulSublist Good Explains θ ∧ τ ≤ global i := by
  classical
  let Useful : Finset ι := usefulSublist Good Explains θ
  let DensityExplained : Ω → Prop :=
    fun ω : Ω =>
      ListSoundness.goodIndexedEvent Useful (fun i ω => level ≤ density i ω) ω
  have hPrunedFull :=
    (usefulSublist_pointwise_pruning_consolidation
      (Ω := Ω) (X := X) Good Accept Explains
      hθ_nonneg hPruneBudget hFull).2
  have hExplainedMass :
      μ - (δ + ε) ≤
        Probability.avg (fun ω : Ω =>
          Agreement.propIndicator
              (ListSoundness.goodIndexedEvent Useful Explains ω) *
              eventProb (Accept ω)) := by
    have hPrunedFull' :
        1 - (δ + ε) ≤
          Probability.avg (fun ω : Ω =>
            eventProb (fun x : X =>
              ¬ Accept ω x ∨
                ListSoundness.goodIndexedEvent Useful Explains ω)) := by
      dsimp [Useful] at hPrunedFull ⊢
      linarith
    have h :=
      pointwise_explained_acceptMass_ge
        (Ω := Ω) (X := X) Accept
        (fun ω : Ω => ListSoundness.goodIndexedEvent Useful Explains ω)
        (μ := μ) (δ := δ + ε) hPrunedFull' hAcceptAvg
    linarith
  have hThresholdAvg :
      Probability.avg (fun ω : Ω =>
          Agreement.propIndicator
              (ListSoundness.goodIndexedEvent Useful Explains ω) *
              eventProb (Accept ω)) ≤
        eventProb DensityExplained + level := by
    have hpoint :=
      explained_acceptMass_le_densityLevelEvent_add_level
        (Ω := Ω) (X := X) Useful Accept Explains density
        hlevel_nonneg (by
          intro i ω hi hExplain
          exact hExplains_density i ω hi hExplain)
    have havg_le :
        Probability.avg (fun ω : Ω =>
            Agreement.propIndicator
                (ListSoundness.goodIndexedEvent Useful Explains ω) *
                eventProb (Accept ω)) ≤
          Probability.avg (fun ω : Ω =>
            Agreement.propIndicator (DensityExplained ω) + level) :=
      Probability.avg_le_avg' hpoint
    have hright :
        Probability.avg (fun ω : Ω =>
            Agreement.propIndicator (DensityExplained ω) + level) =
          eventProb DensityExplained + level := by
      rw [avg_add_const]
      rfl
    rwa [hright] at havg_le
  have hDensityMass : γ ≤ eventProb DensityExplained := by
    linarith
  exact exists_heavy_candidate_of_sampler_levelSet
    (Ω := Ω) (ι := ι) Useful density global
    (level := level) (τ := τ) (ε := rad) (κ := κ) (γ := γ) (L := L)
    hrad_pos hrad_le hκ_nonneg hCard hDensityMass hBudget hvar

end

end
end PCP.MRLowDegree
