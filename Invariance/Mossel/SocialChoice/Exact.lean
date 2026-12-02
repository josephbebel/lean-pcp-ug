import Invariance.Mossel.CorrelatedSpaces.BonamiBecknerExact
import Invariance.Mossel.SocialChoice.Sampling
import Invariance.Mossel.Condorcet.Correlation

/-!
# Exact maximal correlations of the social-choice spaces

This file computes exactly the maximal correlation of two correlated spaces from Section 7 of
Mossel, "Gaussian bounds for noise correlation of functions". For the sampled-vote space
`sampleVoteJoint ρ` (a uniform vote revealed with probability `ρ > 0`) the maximal correlation is
at most `τ` if and only if `√ρ ≤ τ` (Lemma 7.1). For the reduced Condorcet space
`condorcetRankCountJoint r` with `r > 1` it is at most `τ` if and only if
`√((r - 1) / (3 (r + 1))) ≤ τ` (Lemma 7.3). Each equivalence combines the upper bound and the
lower-bound witness proved in `Invariance.Mossel.SocialChoice.Sampling` and
`Invariance.Mossel.Condorcet.Correlation`.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace FiniteProbabilityMass

/-- Mossel's Lemma 7.1: for `0 < ρ ≤ 1`, the sampled-vote space has pair maximal correlation at
most `τ` if and only if `√ρ ≤ τ`. -/
theorem sampleVoteJoint_pairMaximalCorrelationAtMost_iff_sqrt
    {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    (sampleVoteJoint ρ hρ0 hρ1).PairMaximalCorrelationAtMost τ ↔
      Real.sqrt ρ ≤ τ := by
  constructor
  · intro hmax
    by_contra hnot
    exact sampleVoteJoint_not_pairMaximalCorrelationAtMost_lt_sqrt
      hρ0 hρ1 hρpos (lt_of_not_ge hnot) hmax
  · intro hle
    exact pairMaximalCorrelationAtMost_mono
      (sampleVoteJoint_pairMaximalCorrelationAtMost_sqrt hρ0 hρ1) hle

/-- Mossel's Lemma 7.1 for `maxCorrelationAtMost`: the bound `τ` holds if and only if `√ρ ≤ τ`. -/
theorem sampleVoteJoint_maxCorrelationAtMost_iff_sqrt
    {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    maxCorrelationAtMost (sampleVoteJoint ρ hρ0 hρ1) τ ↔
      Real.sqrt ρ ≤ τ := by
  constructor
  · intro hmax
    by_contra hnot
    exact sampleVoteJoint_not_maxCorrelationAtMost_lt_sqrt
      hρ0 hρ1 hρpos (lt_of_not_ge hnot) hmax
  · intro hle
    exact maxCorrelationAtMost_mono
      (sampleVoteJoint_maxCorrelationAtMost_sqrt hρ0 hρ1) hle

end FiniteProbabilityMass

namespace Condorcet

open Mossel.FiniteProbabilityMass

namespace FiniteProbabilityMass

/-- Mossel's Lemma 7.3: for `r > 1`, the reduced Condorcet space has pair maximal correlation at
most `τ` if and only if `rhoMaxVote r = √((r - 1) / (3 (r + 1))) ≤ τ`. -/
theorem condorcetRankCountJoint_pairMaximalCorrelationAtMost_iff_rhoMaxVote
    {r : ℕ} (hr : 1 < r) {τ : ℝ} :
    (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)).PairMaximalCorrelationAtMost τ ↔
      rhoMaxVote r ≤ τ := by
  constructor
  · intro hmax
    by_contra hnot
    exact condorcetRankCountJoint_not_pairMaximalCorrelationAtMost_lt_rhoMaxVote
      hr (lt_of_not_ge hnot) hmax
  · intro hle
    exact pairMaximalCorrelationAtMost_mono
      (condorcetRankCountJoint_pairMaximalCorrelationAtMost
        (r := r) (Nat.zero_lt_of_lt hr))
      hle

/-- Mossel's Lemma 7.3 for `maxCorrelationAtMost`: the bound `τ` holds if and only if
`rhoMaxVote r ≤ τ`. -/
theorem condorcetRankCountJoint_maxCorrelationAtMost_iff_rhoMaxVote
    {r : ℕ} (hr : 1 < r) {τ : ℝ} :
    maxCorrelationAtMost (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)) τ ↔
      rhoMaxVote r ≤ τ := by
  constructor
  · intro hmax
    by_contra hnot
    exact condorcetRankCountJoint_not_maxCorrelationAtMost_lt_rhoMaxVote
      hr (lt_of_not_ge hnot) hmax
  · intro hle
    exact maxCorrelationAtMost_mono
      (maxCorrelationAtMost_of_pairMaximalCorrelationAtMost
        (Real.sqrt_nonneg _)
        (condorcetRankCountJoint_pairMaximalCorrelationAtMost
          (r := r) (Nat.zero_lt_of_lt hr)))
      hle

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
