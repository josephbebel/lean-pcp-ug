import PCP.MRLowDegree.Section6.Consolidation.List
import PCP.LDT.Sampling

/-!
# Sampler-based list consolidation

Lemma 6.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
combines a local list decoder with a sampler: if a bounded list explains many sampled local
views, then some candidate has large global agreement.
`PCP.MRLowDegree.Section6.Consolidation.List` proves the pigeonhole step assuming a non-heavy
candidate has small local explanation probability.  This file derives that hypothesis from a
variance bound on the sampled densities by Chebyshev's inequality.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {Ω ι : Type*}

/--
If a candidate has global density below `τ` and `ε ≤ level - τ`, then the event that its
sampled local density is at least `level` is contained in the deviation event
`ε ≤ |density - global|`.
-/
theorem eventProb_levelSet_le_deviation_of_global_lt
    [Fintype Ω] (density : Ω → ℝ) {global level τ ε : ℝ}
    (hε_le : ε ≤ level - τ) (hglobal : global < τ) :
    eventProb (fun ω : Ω => level ≤ density ω) ≤
      eventProb (fun ω : Ω => ε ≤ |density ω - global|) := by
  apply eventProb_mono
  intro ω hω
  have hdiff : ε ≤ density ω - global := by
    linarith
  exact hdiff.trans (le_abs_self (density ω - global))

/--
If `global < τ`, `0 < ε ≤ level - τ` and the density has variance around `global` at most `κ`,
then the local density is at least `level` with probability at most `κ / ε²`.
-/
theorem eventProb_levelSet_le_of_variance_bound
    [Fintype Ω] (density : Ω → ℝ) {global level τ ε κ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ) (hglobal : global < τ)
    (hvar :
      Probability.avg (fun ω : Ω => (density ω - global) ^ (2 : ℕ)) ≤ κ) :
    eventProb (fun ω : Ω => level ≤ density ω) ≤ κ / ε ^ (2 : ℕ) := by
  exact (eventProb_levelSet_le_deviation_of_global_lt
    (Ω := Ω) density hε_le hglobal).trans
      (sampledDensity_deviation_le_of_variance_bound
        (density := density) (globalDensity := global) hε_pos hvar)

/--
Finite form of Lemma 6.3.  Let `Good` have at most `L` candidates, each with density variance
at most `κ ≥ 0`, and suppose that with probability at least `γ` some candidate has local
density at least `level`.  If `0 < ε ≤ level - τ` and `L κ / ε² < γ`, then some candidate
`i ∈ Good` has `global i ≥ τ`.
-/
theorem exists_heavy_candidate_of_sampler_levelSet
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (density : ι → Ω → ℝ) (global : ι → ℝ)
    {level τ ε κ γ L : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ) (hκ_nonneg : 0 ≤ κ)
    (hCard : (Good.card : ℝ) ≤ L)
    (hMass :
      γ ≤ eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ density i ω) ω))
    (hBudget : L * (κ / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ i : ι, i ∈ Good →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤ κ) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ global i := by
  have hη_nonneg : 0 ≤ κ / ε ^ (2 : ℕ) := by
    positivity
  exact exists_heavy_candidate_of_list_size_bound
    (Ω := Ω) (ι := ι)
    Good (fun i ω => level ≤ density i ω) (fun i => τ ≤ global i)
    hη_nonneg hCard hMass hBudget (by
      intro i hi hnotHeavy
      exact eventProb_levelSet_le_of_variance_bound
        (Ω := Ω) (density i)
        (global := global i) (level := level) (τ := τ) (ε := ε) (κ := κ)
        hε_pos hε_le (lt_of_not_ge hnotHeavy) (hvar i hi))

/--
Lemma 6.3 in the normalization used with Corollary 5.6: list size at most `4 / δ`, density
variances at most `1 / H`, and `(4 / δ) · 1 / (H ε²) < γ` (with `ε, δ, H > 0`).
-/
theorem exists_heavy_candidate_of_mr_sampler_budget
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (density : ι → Ω → ℝ) (global : ι → ℝ)
    {level τ ε γ δ H : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ density i ω) ω))
    (hBudget : (4 / δ) * (1 / (H * ε ^ (2 : ℕ))) < γ)
    (hvar :
      ∀ i : ι, i ∈ Good →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ global i := by
  have hκ_nonneg : 0 ≤ (1 / H : ℝ) := by
    positivity
  have hBudget' : (4 / δ) * ((1 / H) / ε ^ (2 : ℕ)) < γ := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hε2_ne : ε ^ (2 : ℕ) ≠ 0 := by
      exact pow_ne_zero 2 (ne_of_gt hε_pos)
    have hH_ne : H ≠ 0 := ne_of_gt hH_pos
    have hdiv :
        (4 / δ) * ((1 / H : ℝ) / ε ^ (2 : ℕ)) =
          (4 / δ) * (1 / (H * ε ^ (2 : ℕ))) := by
      field_simp [hδ_ne, hH_ne, hε2_ne]
    rwa [hdiv]
  exact exists_heavy_candidate_of_sampler_levelSet
    (Ω := Ω) (ι := ι) Good density global
    (level := level) (τ := τ) (ε := ε) (κ := 1 / H)
    (γ := γ) (L := 4 / δ)
    hε_pos hε_le hκ_nonneg hCard hMass hBudget' hvar

/--
Lemma 6.3 in the normalization of Lemma 10.2, where the variance of the subspace-vs-point
sampler has the additive form `1 / H + 1 / F`: list size at most `4 / δ`, density variances at
most `1 / H + 1 / F`, and `(4 / δ) · (1 / H + 1 / F) / ε² < γ`.
-/
theorem exists_heavy_candidate_of_mr_additive_sampler_budget
    [Fintype Ω] [DecidableEq ι]
    (Good : Finset ι) (density : ι → Ω → ℝ) (global : ι → ℝ)
    {level τ ε γ δ H F : ℝ}
    (hε_pos : 0 < ε) (hH_pos : 0 < H) (hF_pos : 0 < F)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good (fun i ω => level ≤ density i ω) ω))
    (hBudget : (4 / δ) * ((1 / H + 1 / F) / ε ^ (2 : ℕ)) < γ)
    (hvar :
      ∀ i : ι, i ∈ Good →
        Probability.avg (fun ω : Ω => (density i ω - global i) ^ (2 : ℕ)) ≤
          1 / H + 1 / F) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ global i := by
  have hκ_nonneg : 0 ≤ (1 / H + 1 / F : ℝ) := by
    positivity
  exact exists_heavy_candidate_of_sampler_levelSet
    (Ω := Ω) (ι := ι) Good density global
    (level := level) (τ := τ) (ε := ε) (κ := 1 / H + 1 / F)
    (γ := γ) (L := 4 / δ)
    hε_pos hε_le hκ_nonneg hCard hMass hBudget hvar

end

end
end PCP.MRLowDegree
