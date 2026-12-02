import PCP.MRLowDegree.Section6.PointConsistency.Concrete
import PCP.MRLowDegree.Section6.Consolidation.Sampler

/-!
# Point-consistency consolidation (Lemma 6.3 of Moshkovitz–Raz)

This file combines the list-decoding coverage with Lemma 6.3 of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*, to extract a single heavy candidate,
measuring density by point consistency: the density of candidate `i` on a sampled subspace `ω`
is its agreement rate `pointSetAgreementRate (qval i ω) (bval ω)` with the point oracle on the
points of `ω`, and Lemma 6.3 is applied over the subspace sample space `Ω`. The analogous
statement with whole-line agreement as density is `subspaceLDT_consolidation_of_sampler`.

The proof of `subspaceLDT_pointConsistency_consolidation` has two steps:

* `pointConsistency_cover_ge_concrete`: the list-decoding coverage gives cover mass at least
  `Pr[level ≤ point consistency] − δ`;
* `exists_heavy_candidate_of_mr_sampler_budget` (Lemma 6.3): there is a single candidate `i`
  whose global mean `global i` is at least `τ`, using the variance bound `hvar`
  (Corollary 5.6, for instance through `pointSetAgreementRate_variance_le_of_lineProduct`).

## Hypotheses

* `hConsMass`: the point consistency is at least `level` with probability at least `γ + δ`.
* `hcover`: the Lemma 6.1 list-decoding coverage over `Ω`, in point-consistency form.
* `hvar`: every candidate in `Good` has density variance at most `1/H` about `global i`.
* `hBudget`, `hCard`, `hε_le`: the numerical conditions of Lemma 6.3,
  `(4/δ) · 1/(H ε²) < γ`, `|Good| ≤ 4/δ` and `ε ≤ level − τ`.
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability Codes

variable {F : Type*} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
/-- Point-consistency consolidation. Over a subspace sample `Ω` with point sets `Pts ω`,
candidate values `qval`, oracle values `aval` and point-oracle values `bval`, let the density of
candidate `i` be `pointSetAgreementRate (qval i ω) (bval ω)` and the point consistency be
`pointSetAgreementRate (aval ω) (bval ω)`. Assume `0 < ε ≤ level − τ`, `0 < δ`, `0 < H`,
`|Good| ≤ 4/δ`, `(4/δ) · 1/(H ε²) < γ`, that the point consistency is at least `level` with
probability at least `γ + δ`, the list-decoding coverage `hcover`, and that every `i ∈ Good` has
density variance at most `1/H` about `global i`. Then some `i ∈ Good` has `τ ≤ global i`. -/
theorem subspaceLDT_pointConsistency_consolidation
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
    {Pts : Ω → Type*} [∀ ω, Fintype (Pts ω)]
    (Good : Finset ι)
    (qval : ι → (ω : Ω) → Pts ω → F)
    (aval : (ω : Ω) → Pts ω → F)
    (bval : (ω : Ω) → Pts ω → F)
    (global : ι → ℝ)
    {level τ ε γ δ H : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hCard : (Good.card : ℝ) ≤ 4 / δ)
    (hConsMass : γ + δ ≤
      eventProb (fun ω : Ω => level ≤ pointSetAgreementRate (aval ω) (bval ω)))
    (hcover : 1 - δ ≤ eventProb (fun ω : Ω =>
      ¬ (level ≤ pointSetAgreementRate (aval ω) (bval ω)) ∨
        ∃ i ∈ Good, ∀ p : Pts ω, qval i ω p = aval ω p))
    (hBudget : (4 / δ) * (1 / (H * ε ^ (2 : ℕ))) < γ)
    (hvar : ∀ i : ι, i ∈ Good →
      Probability.avg (fun ω : Ω =>
        (pointSetAgreementRate (qval i ω) (bval ω) - global i) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ global i := by
  -- Step 1 (point-consistency cover mass over `Ω`).
  have hcov :
      eventProb (fun ω : Ω => level ≤ pointSetAgreementRate (aval ω) (bval ω)) - δ ≤
        eventProb (fun ω : Ω =>
          ListSoundness.goodIndexedEvent Good
            (fun i ω => level ≤ pointSetAgreementRate (qval i ω) (bval ω)) ω) :=
    pointConsistency_cover_ge_concrete Good qval aval bval level hcover
  have hmass :
      γ ≤ eventProb (fun ω : Ω =>
        ListSoundness.goodIndexedEvent Good
          (fun i ω => level ≤ pointSetAgreementRate (qval i ω) (bval ω)) ω) := by
    linarith [hcov, hConsMass]
  -- Step 2 (Lemma 6.3): consolidate to a single globally heavy candidate.
  exact exists_heavy_candidate_of_mr_sampler_budget Good
    (fun i ω => pointSetAgreementRate (qval i ω) (bval ω)) global
    hε_pos hδ_pos hH_pos hε_le hCard hmass hBudget hvar

end
end PCP.MRLowDegree
