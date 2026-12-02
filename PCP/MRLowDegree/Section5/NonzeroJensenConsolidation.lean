import PCP.MRLowDegree.Section5.JensenConsolidation
import PCP.MRLowDegree.Section5.NonzeroLineSampler

/-!
# Jensen consolidation with the nonzero-line sampler budget

This module connects the Jensen (outer sampler) form of Corollary 5.6 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*, to the subfield-line sampler budget of
`PCP.MRLowDegree.Section5.NonzeroLineSampler` (the sampler over nonzero directions,
`SubfieldNonzeroLineSample`). The Jensen sampler has the
sharper `1 / (|K| * ε^2)` deviation term, so it also satisfies the nonzero-line
budget `1 / (|K| * ε^2) + 1 / |K|` used after conditioning on nonzero directions.
-/

namespace PCP.MRLowDegree
section
open Probability Codes

noncomputable section

variable {K F Outer Line Candidate : Type*}
variable [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]
variable [Fintype Outer] [Fintype Line] [Nonempty Line]

namespace FlattenedSubfieldLineSampler

variable {m : ℕ} {A : (Fin m → F) → Prop}

/--
Jensen outer samplers satisfy the same deviation budget as the
nonzero-direction subfield-line sampler: the sharper outer Jensen estimate
implies the `SubfieldNonzeroLineSample` conditioning budget.
-/
theorem deviation_le_nonzeroLine_baseZeroLossBudget
    [DecidableEq F]
    (sampler : FlattenedSubfieldLineSampler K F Outer Line A) {ε : ℝ}
    (hε_pos : 0 < ε) :
    eventProb
        (fun s : Outer =>
          ε ≤ |sampler.subspaceDensity s - eventProb A|) ≤
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
        1 / (Fintype.card K : ℝ) := by
  have hsharp :=
    sampler.deviation_le_inv_card_mul
      (K := K) (F := F) (Outer := Outer) (Line := Line) hε_pos
  have hzero_nonneg : 0 ≤ (1 / (Fintype.card K : ℝ) : ℝ) := by
    positivity
  linarith

end FlattenedSubfieldLineSampler

/--
List consolidation for a Jensen-lifted outer sampler, stated with the exact
conditioning-loss budget for the nonzero-direction subfield-line sampler:

`(4 / δ) * (1 / (|K| * ε^2) + 1 / |K^m|)`.
-/
theorem exists_heavy_candidate_of_flattenedSubfieldJensenSampler_conditionedNonzeroLineBudget
    [DecidableEq Candidate] [DecidableEq F]
    {m : ℕ} (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    (sampler :
      ∀ c : Candidate, FlattenedSubfieldLineSampler K F Outer Line (A c))
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun s : Outer =>
        ListSoundness.goodIndexedEvent Good
          (fun c s => level ≤ (sampler c).subspaceDensity s) s))
    (hBudget :
      (4 / δ) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card (Fin m → K) : ℝ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  let η : ℝ :=
    1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
      1 / (Fintype.card (Fin m → K) : ℝ)
  have hη_nonneg : 0 ≤ η := by
    dsimp [η]
    positivity
  refine exists_heavy_candidate_of_list_size_bound
    (Ω := Outer) (ι := Candidate)
    Good
    (fun c s => level ≤ (sampler c).subspaceDensity s)
    (fun c => τ ≤ eventProb (A c))
    (η := η) (γ := γ) (L := 4 / δ)
    hη_nonneg hCard hMass ?_ ?_
  · simpa [η] using hBudget
  · intro c _hc hnotHeavy
    have hlevel :=
      eventProb_levelSet_le_deviation_of_global_lt
        (Ω := Outer)
        (density := (sampler c).subspaceDensity)
        (global := eventProb (A c)) (level := level) (τ := τ) (ε := ε)
        hε_le (lt_of_not_ge hnotHeavy)
    have hsharp :=
      FlattenedSubfieldLineSampler.deviation_le_inv_card_mul
        (K := K) (F := F) (Outer := Outer) (Line := Line) (sampler c) hε_pos
    have hzero_nonneg : 0 ≤ (1 / (Fintype.card (Fin m → K) : ℝ) : ℝ) := by
      positivity
    exact hlevel.trans (hsharp.trans (by linarith))

/--
List consolidation for a Jensen-lifted outer sampler, stated with the same
coarsened union-bound budget as the nonzero-direction subfield-line sampler in positive
dimension:

`(4 / δ) * (1 / (|K| * ε^2) + 1 / |K|)`.

Thus an outer sampler built by Jensen from flattened subfield lines can be
used in a list-consolidation step whose numerical budget was prepared for
`SubfieldNonzeroLineSample`, provided the ambient dimension `m` is positive.
-/
theorem exists_heavy_candidate_of_flattenedSubfieldJensenSampler_nonzeroLineBudget
    [DecidableEq Candidate] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (Good : Finset Candidate)
    (A : Candidate → (Fin m → F) → Prop)
    (sampler :
      ∀ c : Candidate, FlattenedSubfieldLineSampler K F Outer Line (A c))
    {level τ ε γ δ : ℝ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hMass :
      γ ≤ eventProb (fun s : Outer =>
        ListSoundness.goodIndexedEvent Good
          (fun c s => level ≤ (sampler c).subspaceDensity s) s))
    (hδ_pos : 0 < δ)
    (hBudget :
      (4 / δ) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card K : ℝ)) < γ) :
    ∃ c : Candidate, c ∈ Good ∧ τ ≤ eventProb (A c) := by
  classical
  have hdir_le_base := inv_card_directionSpace_le_inv_card_base (K := K) hm
  have hsum_le :
      1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
          1 / (Fintype.card (Fin m → K) : ℝ) ≤
        1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
          1 / (Fintype.card K : ℝ) := by
    linarith
  have hcoef_nonneg : 0 ≤ 4 / δ := by
    positivity
  have hBudget' :
      (4 / δ) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) +
            1 / (Fintype.card (Fin m → K) : ℝ)) < γ := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg) hBudget
  exact exists_heavy_candidate_of_flattenedSubfieldJensenSampler_conditionedNonzeroLineBudget
    (K := K) (F := F) (Outer := Outer) (Line := Line)
    (m := m) Good A sampler hε_pos hε_le hCard hMass hBudget'

end

end
end PCP.MRLowDegree
