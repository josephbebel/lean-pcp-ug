import Invariance.Mossel.Tensorization.Pi

/-!
# Products of Mossel's social-choice correlated spaces

This file applies the tensorization of maximal correlation (Mossel's Proposition 2.13, in the form
`exactPairMaximalCorrelation_pairTensorPiMass`) to the two social-choice correlated spaces of
Mossel, "Gaussian bounds for noise correlation of functions": the sampled-vote space of
Lemma 7.1 and the reduced Condorcet rank-count space of Lemma 7.3. A product of `n + 1`
independent copies has the same maximal correlation as one copy: `√ρ`, respectively
`rhoMaxVote r`.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace FiniteProbabilityMass

/-- The maximum of a constant family over a nonempty finite prefix is that constant. -/
theorem finPrefixMax_const (n : ℕ) (c : ℝ) :
    finPrefixMax n (fun _i : Fin (n + 1) => c) = c := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      simp [finPrefixMax, ih, max_self]

/--
For `0 < ρ < 1`, the product of `n + 1` copies of the sampled-vote space has exact maximal
correlation `√ρ`, as for one copy (Mossel's Lemma 7.1).
-/
theorem exactPairMaximalCorrelation_sampleVoteTensorPi
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) (n : ℕ) :
    ExactPairMaximalCorrelationOnUnitInterval
      (pairTensorPiMass n
        (fun _i : Fin (n + 1) => SampleStatus)
        (fun _i : Fin (n + 1) => SampleVote)
        (fun _i : Fin (n + 1) =>
          sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt)))
      (Real.sqrt ρ) := by
  have hbase :=
    exactPairMaximalCorrelation_pairTensorPiMass n
      (fun _i : Fin (n + 1) => SampleStatus)
      (fun _i : Fin (n + 1) => SampleVote)
      (fun _i : Fin (n + 1) =>
        sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt))
      (fun _i : Fin (n + 1) => Real.sqrt ρ)
      (fun _i : Fin (n + 1) =>
        leftFullSupport_sampleVoteJoint hρpos hρlt)
      (fun _i : Fin (n + 1) =>
        exactPairMaximalCorrelation_sampleVoteJoint
          (le_of_lt hρpos) (le_of_lt hρlt) hρpos)
  exact ⟨fun τ hτ0 hτ1 => by
    simpa [finPrefixMax_const] using hbase.bound_iff τ hτ0 hτ1⟩

/--
The product of `n + 1` sampled-vote spaces satisfies the unit-second-moment bound
`maxCorrelationAtMost _ (√ρ)`.
-/
theorem maxCorrelationAtMost_sampleVoteTensorPi
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) (n : ℕ) :
    maxCorrelationAtMost
      (pairTensorPiMass n
        (fun _i : Fin (n + 1) => SampleStatus)
        (fun _i : Fin (n + 1) => SampleVote)
        (fun _i : Fin (n + 1) =>
          sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt)))
      (Real.sqrt ρ) := by
  have hsqrt_le_one : Real.sqrt ρ ≤ 1 := by
    have h := Real.sqrt_le_sqrt (le_of_lt hρlt)
    simpa using h
  exact
    (exactPairMaximalCorrelation_sampleVoteTensorPi hρpos hρlt n).maxCorrelationAtMost
      (Real.sqrt_nonneg ρ) hsqrt_le_one

end FiniteProbabilityMass

namespace Condorcet

namespace FiniteProbabilityMass

open Mossel.FiniteProbabilityMass

/--
For `r > 1`, the product of `n + 1` copies of the reduced Condorcet rank-count space has exact
maximal correlation `rhoMaxVote r`, as for one copy (Mossel's Lemma 7.3).
-/
theorem exactPairMaximalCorrelation_condorcetRankCountTensorPi
    {r : ℕ} (hr : 1 < r) (n : ℕ) :
    Mossel.FiniteProbabilityMass.ExactPairMaximalCorrelationOnUnitInterval
      (Mossel.FiniteProbabilityMass.pairTensorPiMass n
        (fun _i : Fin (n + 1) => Fin r)
        (fun _i : Fin (n + 1) => Comparison)
        (fun _i : Fin (n + 1) =>
          condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)))
      (rhoMaxVote r) := by
  have hbase :=
    Mossel.FiniteProbabilityMass.exactPairMaximalCorrelation_pairTensorPiMass n
      (fun _i : Fin (n + 1) => Fin r)
      (fun _i : Fin (n + 1) => Comparison)
      (fun _i : Fin (n + 1) =>
        condorcetRankCountJoint r (Nat.zero_lt_of_lt hr))
      (fun _i : Fin (n + 1) => rhoMaxVote r)
      (fun _i : Fin (n + 1) =>
        leftFullSupport_condorcetRankCountJoint (Nat.zero_lt_of_lt hr))
      (fun _i : Fin (n + 1) =>
        exactPairMaximalCorrelation_condorcetRankCountJoint hr)
  exact ⟨fun τ hτ0 hτ1 => by
    simpa [Mossel.FiniteProbabilityMass.finPrefixMax_const] using
      hbase.bound_iff τ hτ0 hτ1⟩

/--
The product of `n + 1` reduced Condorcet rank-count spaces satisfies the unit-second-moment bound
`maxCorrelationAtMost _ (rhoMaxVote r)`.
-/
theorem maxCorrelationAtMost_condorcetRankCountTensorPi
    {r : ℕ} (hr : 1 < r) (n : ℕ) :
    Mossel.FiniteProbabilityMass.maxCorrelationAtMost
      (Mossel.FiniteProbabilityMass.pairTensorPiMass n
        (fun _i : Fin (n + 1) => Fin r)
        (fun _i : Fin (n + 1) => Comparison)
        (fun _i : Fin (n + 1) =>
          condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)))
      (rhoMaxVote r) := by
  have hρ0 : 0 ≤ rhoMaxVote r := Real.sqrt_nonneg _
  have hρ1 : rhoMaxVote r ≤ 1 := by
    have hle := rhoMaxVote_le_inv_sqrt_three (r := r) (Nat.zero_lt_of_lt hr)
    have hsqrt3_pos : 0 < Real.sqrt (3 : ℝ) := by positivity
    have hinv_le_one : 1 / Real.sqrt (3 : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hsqrt3_pos]
      have hsqrt3_ge_one : 1 ≤ Real.sqrt (3 : ℝ) := by
        have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 3)
        rw [Real.sqrt_one] at h
        exact h
      linarith
    exact hle.trans hinv_le_one
  exact
    (exactPairMaximalCorrelation_condorcetRankCountTensorPi hr n).maxCorrelationAtMost
      hρ0 hρ1

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
