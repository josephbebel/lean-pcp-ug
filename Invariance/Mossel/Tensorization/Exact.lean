import Invariance.Mossel.Tensorization.TwoFactorExact
import Invariance.Mossel.SocialChoice.Exact

/-!
# Exact finite correlation constants

This file records exact maximal-correlation constants of finite joint laws from Mossel's paper
(*Gaussian bounds for noise correlation of functions*): a law has exact constant `ρ` when, for
every `τ ∈ [0, 1]`, the maximal-correlation bound `τ` holds exactly when `ρ ≤ τ`. The main
result is the tensor rule: if two factor laws with full left support have exact constants `ρ`
and `σ`, their product law has exact constant `max ρ σ`, matching Proposition 2.13 on the
interval `[0, 1]`. The exact constants of the Bonami-Beckner law (`ρ`), the sampled-vote law
(`√ρ`) and the reduced Condorcet rank-count law (`rhoMaxVote r`) are recorded as examples.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The left marginal has full finite support. -/
def LeftFullSupport (P : FiniteProbabilityMass (X × Y)) : Prop :=
  ∀ x : X, (marginalLeft P).weight x ≠ 0

/--
`P` has exact pair maximal-correlation constant `ρ` on `[0,1]`: for every `τ ∈ [0, 1]`,
`P.PairMaximalCorrelationAtMost τ` holds if and only if `ρ ≤ τ`.

Only bounds `τ ∈ [0, 1]` are compared, since the tensor rule
(`ExactPairMaximalCorrelationOnUnitInterval.tensor`) is proved for bounds in that range.
-/
structure ExactPairMaximalCorrelationOnUnitInterval
  (P : FiniteProbabilityMass (X × Y)) (ρ : ℝ) : Prop where
  bound_iff :
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (P.PairMaximalCorrelationAtMost τ ↔ ρ ≤ τ)

/-- The exact constant itself gives the weighted pair maximal-correlation bound. -/
theorem ExactPairMaximalCorrelationOnUnitInterval.pairMaximalCorrelationAtMost
    {P : FiniteProbabilityMass (X × Y)} {ρ : ℝ}
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    P.PairMaximalCorrelationAtMost ρ :=
  (hP.bound_iff ρ hρ0 hρ1).mpr le_rfl

/--
The exact finite pair-correlation constant also supplies Mossel's normalized
`maxCorrelationAtMost` formulation.
-/
theorem ExactPairMaximalCorrelationOnUnitInterval.maxCorrelationAtMost
    {P : FiniteProbabilityMass (X × Y)} {ρ : ℝ}
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    maxCorrelationAtMost P ρ :=
  maxCorrelationAtMost_of_pairMaximalCorrelationAtMost hρ0
    (hP.pairMaximalCorrelationAtMost hρ0 hρ1)

variable {X₁ Y₁ X₂ Y₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/--
Exact maximal correlation tensorizes: if `P` and `Q` have full left support and exact constants
`ρ` and `σ`, then `pairTensorMass P Q` has exact constant `max ρ σ`.
-/
theorem ExactPairMaximalCorrelationOnUnitInterval.tensor
    {P : FiniteProbabilityMass (X₁ × Y₁)}
    {Q : FiniteProbabilityMass (X₂ × Y₂)}
    {ρ σ : ℝ}
    (hPleft : LeftFullSupport P) (hQleft : LeftFullSupport Q)
    (hP : ExactPairMaximalCorrelationOnUnitInterval P ρ)
    (hQ : ExactPairMaximalCorrelationOnUnitInterval Q σ) :
    ExactPairMaximalCorrelationOnUnitInterval (pairTensorMass P Q) (max ρ σ) := by
  exact ⟨fun (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) => by
    calc
      (pairTensorMass P Q).PairMaximalCorrelationAtMost τ
          ↔ P.PairMaximalCorrelationAtMost τ ∧
              Q.PairMaximalCorrelationAtMost τ :=
          pairTensorMass_pairMaximalCorrelationAtMost_iff
            P Q hPleft hQleft hτ0 hτ1
      _ ↔ ρ ≤ τ ∧ σ ≤ τ := by
          rw [hP.bound_iff τ hτ0 hτ1, hQ.bound_iff τ hτ0 hτ1]
      _ ↔ max ρ σ ≤ τ := by
          rw [max_le_iff]⟩

/--
The Bonami-Beckner law with parameter `ρ` over a finite base law with at least two positive
atoms has exact maximal-correlation constant `ρ`.
-/
theorem exactPairMaximalCorrelation_bonamiBecknerJoint_of_two_positive_atoms
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FiniteProbabilityMass Ω) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {a b : Ω} (hab : a ≠ b)
    (ha : 0 < P.weight a) (hb : 0 < P.weight b) :
    ExactPairMaximalCorrelationOnUnitInterval
      (bonamiBecknerJoint P ρ hρ0 hρ1) ρ := by
  exact ⟨fun (τ : ℝ) (_hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1) =>
    bonamiBecknerJoint_pairMaximalCorrelationAtMost_iff_of_two_positive_atoms
      (P := P) (ρ := ρ) (τ := τ) hρ0 hρ1 hab ha hb⟩

/-- Full left support for Bonami-Beckner laws whose base law has full support. -/
theorem leftFullSupport_bonamiBecknerJoint
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FiniteProbabilityMass Ω) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hP : ∀ x : Ω, P.weight x ≠ 0) :
    LeftFullSupport (bonamiBecknerJoint P ρ hρ0 hρ1) := by
  intro x
  rw [bonamiBecknerJoint_marginalLeft_weight]
  exact hP x

/-- The sampled-vote law has exact maximal-correlation constant `√ρ` when `0 < ρ ≤ 1`. -/
theorem exactPairMaximalCorrelation_sampleVoteJoint
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρpos : 0 < ρ) :
    ExactPairMaximalCorrelationOnUnitInterval
      (sampleVoteJoint ρ hρ0 hρ1) (Real.sqrt ρ) := by
  exact ⟨fun (τ : ℝ) (_hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1) =>
    sampleVoteJoint_pairMaximalCorrelationAtMost_iff_sqrt
      (ρ := ρ) (τ := τ) hρ0 hρ1 hρpos⟩

/-- Full left support for the sampled-vote law when `0 < ρ < 1`. -/
theorem leftFullSupport_sampleVoteJoint
    {ρ : ℝ} (hρpos : 0 < ρ) (hρlt : ρ < 1) :
    LeftFullSupport
      (sampleVoteJoint ρ (le_of_lt hρpos) (le_of_lt hρlt)) := by
  exact sampleVoteJoint_marginalLeft_weight_ne hρpos hρlt

end FiniteProbabilityMass

namespace Condorcet

namespace FiniteProbabilityMass

open Mossel.FiniteProbabilityMass

/--
For `r > 1`, the reduced Condorcet rank-count law from Mossel's Lemma 7.3 has exact
maximal-correlation constant `rhoMaxVote r`.
-/
theorem exactPairMaximalCorrelation_condorcetRankCountJoint
    {r : ℕ} (hr : 1 < r) :
    Mossel.FiniteProbabilityMass.ExactPairMaximalCorrelationOnUnitInterval
      (condorcetRankCountJoint r (Nat.zero_lt_of_lt hr)) (rhoMaxVote r) := by
  exact ⟨fun (τ : ℝ) (_hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1) =>
    condorcetRankCountJoint_pairMaximalCorrelationAtMost_iff_rhoMaxVote
      (r := r) (τ := τ) hr⟩

/-- Full left support for the reduced Condorcet rank-count law. -/
theorem leftFullSupport_condorcetRankCountJoint
    {r : ℕ} (hr : 0 < r) :
    Mossel.FiniteProbabilityMass.LeftFullSupport
      (condorcetRankCountJoint r hr) := by
  exact condorcetRankCountJoint_marginalLeft_weight_ne hr

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
