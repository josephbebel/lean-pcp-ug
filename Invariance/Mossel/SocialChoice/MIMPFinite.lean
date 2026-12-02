import Invariance.Mossel.SocialChoice.MIMP
import Invariance.Mossel.SocialChoice.Tensor

/-!
# Majority Is Most Predictable on the sampled-vote product space

This file applies the Majority Is Most Predictable (MIMP) estimate of
`Invariance.Mossel.SocialChoice.MIMP` to `n + 1` independent copies of the sampled-vote space of
Mossel's Lemma 7.1. The remaining hypothesis is the two-function Majority Is Stablest type bound
for this finite correlated space, taken as an explicit hypothesis `hTwo`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

/-- Observed statuses of `n + 1` sampled votes (the left space of the product law). -/
abbrev SampleVoteTensorStatus (n : ℕ) :=
  (i : Fin (n + 1)) → SampleStatus

/-- True values of `n + 1` votes (the right space of the product law). -/
abbrev SampleVoteTensorVote (n : ℕ) :=
  (i : Fin (n + 1)) → SampleVote

/--
The product of `n + 1` independent copies of `sampleVoteJoint ρ`, a correlated law on
(statuses, votes), as in Mossel's proof of MIMP.
-/
def sampleVoteTensorPairMass
    (n : ℕ) {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) :
    FiniteProbabilityMass (SampleVoteTensorStatus n × SampleVoteTensorVote n) :=
  pairTensorPiMass n
    (fun _i : Fin (n + 1) => SampleStatus)
    (fun _i : Fin (n + 1) => SampleVote)
    (fun _i : Fin (n + 1) =>
      sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))

/-- The sampled-vote tensor law has full left support when `0 < ρ < 1`. -/
theorem leftFullSupport_sampleVoteTensorPairMass
    (n : ℕ) {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) :
    LeftFullSupport (sampleVoteTensorPairMass n hρpos hρlt) := by
  unfold sampleVoteTensorPairMass
  exact leftFullSupport_pairTensorPiMass n
    (fun _i : Fin (n + 1) => SampleStatus)
    (fun _i : Fin (n + 1) => SampleVote)
    (fun _i : Fin (n + 1) =>
      sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))
    (fun _i : Fin (n + 1) =>
      leftFullSupport_sampleVoteJoint hρpos hρlt)

/--
MIMP for the sampled-vote product law: if every pair of `[0,1]`-valued functions `u` of the votes
and `v` of the statuses satisfies `E[v u] ≤ stabThrMax₂ (√ρ) (E u) (E v) + ε/4`, then every
centered `f` of the votes with values in `[-1,1]` satisfies `E[|T f|] ≤ (2/π) arcsin √ρ + ε`,
where `T f` is the conditional expectation of `f` given the statuses.
-/
theorem sampleVoteTensor_hardSignPredictability_le_of_pairIndicatorBound
    (n : ℕ) {ρ ε : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1)
    {f : SampleVoteTensorVote n → ℝ}
    (hf_center :
      (marginalRight (sampleVoteTensorPairMass n hρpos hρlt)).avg f = 0)
    (hfIcc : ∀ y : SampleVoteTensorVote n, -1 ≤ f y ∧ f y ≤ 1)
    (hTwo :
      ∀ (u : SampleVoteTensorVote n → ℝ)
        (v : SampleVoteTensorStatus n → ℝ),
        (∀ y : SampleVoteTensorVote n, 0 ≤ u y ∧ u y ≤ 1) →
        (∀ x : SampleVoteTensorStatus n, 0 ≤ v x ∧ v x ≤ 1) →
        pairAvg (sampleVoteTensorPairMass n hρpos hρlt) v u
          ≤ stabThrMax₂ (Real.sqrt ρ)
              ((marginalRight (sampleVoteTensorPairMass n hρpos hρlt)).avg u)
              ((marginalLeft (sampleVoteTensorPairMass n hρpos hρlt)).avg v) +
            ε / 4) :
    (marginalLeft (sampleVoteTensorPairMass n hρpos hρlt)).avg
        (fun x : SampleVoteTensorStatus n =>
          |markovRightToLeft (sampleVoteTensorPairMass n hρpos hρlt) f x|)
      ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt ρ) + ε := by
  exact hardSignMarkovPredictability_le_of_pairIndicatorBound
    (sampleVoteTensorPairMass n hρpos hρlt)
    (leftFullSupport_sampleVoteTensorPairMass n hρpos hρlt)
    (le_of_lt hρpos) hρlt hf_center hfIcc hTwo

end FiniteProbabilityMass

end

end Invariance.Mossel
