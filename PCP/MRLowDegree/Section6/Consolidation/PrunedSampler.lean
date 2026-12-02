import PCP.MRLowDegree.Section6.Consolidation.ListPruning
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Pruned sampler consolidation

Lemmas 6.2 and 6.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, are applied one after the other: first prune a local decoder list to the
candidates with explanation probability above a threshold `θ`, then apply a sampler variance
bound to show that some retained candidate has large global agreement.  This file proves the
combined finite statement, in a general form and in the two normalizations used with
Corollary 5.6 (variance `1 / H`) and Lemma 10.2 (variance `1 / H + 1 / Fbudget`).
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Ω ι : Type*}

/--
Combined Section 6 consolidation.  Suppose `¬ Consistent ∨ some candidate of Good explains` has
probability at least `1 - δ`, inconsistent samples have probability at most `β`, and the
candidates with explanation probability at most `θ ≥ 0` are pruned, with `|Good| θ ≤ ε`.  If
every retained candidate that explains a sample has local density at least `level` there,
`γ ≤ 1 - δ - ε - β`, `0 < rad ≤ level - τ`, the pruned list has at most `L` members, each with
density variance at most `κ ≥ 0`, and `L κ / rad² < γ`, then some retained candidate has
`global i ≥ τ`.
-/
theorem exists_heavy_candidate_of_pruned_sampler_consolidation
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Consistent : Ω → Prop) (Explains : ι → Ω → Prop)
    (density : ι → Ω → ℝ) (global : ι → ℝ)
    {θ δ ε β level τ rad κ γ L : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hPruneBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δ ≤
        eventProb (fun ω : Ω =>
          ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Good Explains ω))
    (hInconsistent : eventProb (fun ω : Ω => ¬ Consistent ω) ≤ β)
    (hγ : γ ≤ 1 - δ - ε - β)
    (hExplains_level :
      ∀ i : ι, ∀ ω : Ω, i ∈ usefulSublist Good Explains θ →
        Explains i ω → level ≤ density i ω)
    (hrad_pos : 0 < rad) (hrad_le : rad ≤ level - τ) (hκ_nonneg : 0 ≤ κ)
    (hCard : ((usefulSublist Good Explains θ).card : ℝ) ≤ L)
    (hBudget : L * (κ / rad ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ i : ι, i ∈ usefulSublist Good Explains θ →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤ κ) :
    ∃ i : ι, i ∈ usefulSublist Good Explains θ ∧ τ ≤ global i := by
  classical
  let Useful : Finset ι := usefulSublist Good Explains θ
  let PrunedExplained : Ω → Prop :=
    fun ω : Ω => ListSoundness.goodIndexedEvent Useful Explains ω
  let DensityExplained : Ω → Prop :=
    fun ω : Ω =>
      ListSoundness.goodIndexedEvent Useful (fun i ω => level ≤ density i ω) ω
  have hPruned :=
    (usefulSublist_pruning_consolidation
      (Ω := Ω) Good Consistent Explains
      hθ_nonneg hPruneBudget hFull).2
  have hExplained_lower :
      1 - δ - ε - β ≤ eventProb PrunedExplained := by
    have hSub :
        eventProb (fun ω : Ω =>
            ¬ Consistent ω ∨
              ListSoundness.goodIndexedEvent Useful Explains ω) -
          eventProb (fun ω : Ω => ¬ Consistent ω) ≤
            eventProb PrunedExplained := by
      dsimp [PrunedExplained]
      refine eventProb_ge_sub_of_event_imp_or
        (Ω := Ω)
        (Ideal := fun ω : Ω =>
          ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Useful Explains ω)
        (Actual := fun ω : Ω => ListSoundness.goodIndexedEvent Useful Explains ω)
        (Bad := fun ω : Ω => ¬ Consistent ω) ?_
      intro ω hω
      rcases hω with hbad | hgood
      · exact Or.inr hbad
      · exact Or.inl hgood
    linarith
  have hDensity_lower : γ ≤ eventProb DensityExplained := by
    have hmono : eventProb PrunedExplained ≤ eventProb DensityExplained := by
      dsimp [PrunedExplained, DensityExplained]
      apply eventProb_mono
      intro ω hω
      rcases hω with ⟨i, hiUseful, hiExplain⟩
      exact ⟨i, hiUseful, hExplains_level i ω hiUseful hiExplain⟩
    linarith
  exact exists_heavy_candidate_of_sampler_levelSet
    (Ω := Ω) (ι := ι) Useful density global
    (level := level) (τ := τ) (ε := rad) (κ := κ) (γ := γ) (L := L)
    hrad_pos hrad_le hκ_nonneg hCard hDensity_lower hBudget hvar

/--
`exists_heavy_candidate_of_pruned_sampler_consolidation` with the Corollary 5.6 normalization:
retained-list size at most `4 / δList`, density variances at most `1 / H` (`H > 0`), and
`(4 / δList) · 1 / (H rad²) < γ`.
-/
theorem exists_heavy_candidate_of_pruned_mr_sampler_budget
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Consistent : Ω → Prop) (Explains : ι → Ω → Prop)
    (density : ι → Ω → ℝ) (global : ι → ℝ)
    {θ δPrune ε β level τ rad γ δList H : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hPruneBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δPrune ≤
        eventProb (fun ω : Ω =>
          ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Good Explains ω))
    (hInconsistent : eventProb (fun ω : Ω => ¬ Consistent ω) ≤ β)
    (hγ : γ ≤ 1 - δPrune - ε - β)
    (hExplains_level :
      ∀ i : ι, ∀ ω : Ω, i ∈ usefulSublist Good Explains θ →
        Explains i ω → level ≤ density i ω)
    (hrad_pos : 0 < rad) (hH_pos : 0 < H)
    (hrad_le : rad ≤ level - τ)
    (hCard : ((usefulSublist Good Explains θ).card : ℝ) ≤ 4 / δList)
    (hBudget : (4 / δList) * (1 / (H * rad ^ (2 : ℕ))) < γ)
    (hvar :
      ∀ i : ι, i ∈ usefulSublist Good Explains θ →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ i : ι, i ∈ usefulSublist Good Explains θ ∧ τ ≤ global i := by
  classical
  have hκ_nonneg : 0 ≤ (1 / H : ℝ) := by
    positivity
  have hBudget' :
      (4 / δList) * ((1 / H : ℝ) / rad ^ (2 : ℕ)) < γ := by
    have hH_ne : H ≠ 0 := ne_of_gt hH_pos
    have hrad2_ne : rad ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (ne_of_gt hrad_pos)
    have hdiv :
        (4 / δList) * ((1 / H : ℝ) / rad ^ (2 : ℕ)) =
          (4 / δList) * (1 / (H * rad ^ (2 : ℕ))) := by
      field_simp [hH_ne, hrad2_ne]
    rwa [hdiv]
  exact exists_heavy_candidate_of_pruned_sampler_consolidation
    (Ω := Ω) (ι := ι)
    Good Consistent Explains density global
    (θ := θ) (δ := δPrune) (ε := ε) (β := β)
    (level := level) (τ := τ) (rad := rad) (κ := 1 / H)
    (γ := γ) (L := 4 / δList)
    hθ_nonneg hPruneBudget hFull hInconsistent hγ hExplains_level
    hrad_pos hrad_le hκ_nonneg hCard hBudget' hvar

/--
`exists_heavy_candidate_of_pruned_sampler_consolidation` with the additive variance bound of
Lemma 10.2: retained-list size at most `4 / δList`, density variances at most
`1 / H + 1 / Fbudget` (`H, Fbudget > 0`), and `(4 / δList) · (1 / H + 1 / Fbudget) / rad² < γ`.
-/
theorem exists_heavy_candidate_of_pruned_mr_additive_sampler_budget
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (Consistent : Ω → Prop) (Explains : ι → Ω → Prop)
    (density : ι → Ω → ℝ) (global : ι → ℝ)
    {θ δPrune ε β level τ rad γ δList H Fbudget : ℝ}
    (hθ_nonneg : 0 ≤ θ)
    (hPruneBudget : (Good.card : ℝ) * θ ≤ ε)
    (hFull :
      1 - δPrune ≤
        eventProb (fun ω : Ω =>
          ¬ Consistent ω ∨ ListSoundness.goodIndexedEvent Good Explains ω))
    (hInconsistent : eventProb (fun ω : Ω => ¬ Consistent ω) ≤ β)
    (hγ : γ ≤ 1 - δPrune - ε - β)
    (hExplains_level :
      ∀ i : ι, ∀ ω : Ω, i ∈ usefulSublist Good Explains θ →
        Explains i ω → level ≤ density i ω)
    (hrad_pos : 0 < rad) (hH_pos : 0 < H) (hFbudget_pos : 0 < Fbudget)
    (hrad_le : rad ≤ level - τ)
    (hCard : ((usefulSublist Good Explains θ).card : ℝ) ≤ 4 / δList)
    (hBudget : (4 / δList) * ((1 / H + 1 / Fbudget) / rad ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ i : ι, i ∈ usefulSublist Good Explains θ →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤
          1 / H + 1 / Fbudget) :
    ∃ i : ι, i ∈ usefulSublist Good Explains θ ∧ τ ≤ global i := by
  classical
  have hκ_nonneg : 0 ≤ (1 / H + 1 / Fbudget : ℝ) := by
    positivity
  exact exists_heavy_candidate_of_pruned_sampler_consolidation
    (Ω := Ω) (ι := ι)
    Good Consistent Explains density global
    (θ := θ) (δ := δPrune) (ε := ε) (β := β)
    (level := level) (τ := τ) (rad := rad) (κ := 1 / H + 1 / Fbudget)
    (γ := γ) (L := 4 / δList)
    hθ_nonneg hPruneBudget hFull hInconsistent hγ hExplains_level
    hrad_pos hrad_le hκ_nonneg hCard hBudget hvar

end

end
end PCP.MRLowDegree
