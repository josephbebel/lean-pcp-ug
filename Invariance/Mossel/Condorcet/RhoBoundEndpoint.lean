import Invariance.Mossel.Condorcet.MIBFCEndpoint
import Invariance.Mossel.RhoBound.Recurrence

/-!
# Condorcet bound in terms of the sequence `B_k(ρ, μ)`

The proof of Theorem 1.5 of Mossel, "Gaussian bounds for noise correlation of functions", first
bounds the probability that a fixed candidate is maximal by a recursive Gaussian threshold
expression, then applies Lemma 5.4 to the sequence `B_k(ρ, μ)`. This file connects the two
steps: the balanced recursive Condorcet threshold is exactly
`rhoBoundSequence (rhoMaxVote r) (1/2) m`.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace Condorcet

namespace FiniteProbabilityMass

open Invariance.Mossel.FiniteProbabilityMass Probability

variable {Ω Cand : Type*} [Fintype Ω] [Fintype Cand]

/-- The balanced Condorcet recursive threshold is the sequence `B_m(ρ, 1/2)` of Mossel's
Lemma 5.4, at `ρ = rhoMaxVote r`. -/
theorem condorcetRecursiveGaussian_eq_rhoBoundSequence
    (r m : ℕ) :
    stabThrMaxList (List.replicate m (rhoMaxVote r))
        (List.replicate (m + 1) (1 / 2 : ℝ)) =
      rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m := by
  rw [rhoBoundSequence_eq_stabThrMaxList_replicate]

/--
Finite form of Mossel's Theorem 1.5 with the bound written as `B_m(ρ, 1/2)`
(`rhoBoundSequence`), the form to which Lemma 5.4 applies.
-/
theorem avg_exists_maxEvent_le_card_mul_rhoBoundSequence
    (p : FiniteProbabilityMass Ω)
    {r m : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    (F : Cand → List (Ω → ℝ))
    (hlen : ∀ c : Cand, (F c).length = m + 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ c : Cand, listFunctionsMemIcc (F c))
    (hmean : ∀ c : Cand, ∀ f ∈ F c, p.avg f = 1 / 2)
    (hMax :
      ∀ c : Cand, ∀ ω : Ω,
        eventIndicator (Max c) ω ≤ listPointwiseProduct (F c) ω)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
      ≤
    (Fintype.card Cand : ℝ) *
      (rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m +
        (m : ℝ) * ε) := by
  have hfinite :=
    avg_exists_maxEvent_le_card_mul_condorcetRecursiveGaussian
      p hr Max F hlen hε hF hmean hMax hTwo
  rw [condorcetRecursiveGaussian_eq_rhoBoundSequence r m] at hfinite
  exact hfinite

/--
Symmetric finite form of Mossel's Theorem 1.5 with the bound written as `B_m(ρ, 1/2)`: the
fixed-candidate-to-any-candidate step of the paper.
-/
theorem avg_exists_maxEvent_le_card_mul_rhoBoundSequence_of_symmetry
    (p : FiniteProbabilityMass Ω)
    {r m : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    (c0 : Cand)
    (hdisjoint :
      ∀ ω : Ω, ∀ c d : Cand, Max c ω → Max d ω → c = d)
    (hsym :
      ∀ c : Cand,
        p.avg (eventIndicator (Max c))
          = p.avg (eventIndicator (Max c0)))
    (F : List (Ω → ℝ)) (hlen : F.length = m + 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hF : listFunctionsMemIcc F)
    (hmean : ∀ f ∈ F, p.avg f = 1 / 2)
    (hMax :
      ∀ ω : Ω, eventIndicator (Max c0) ω ≤ listPointwiseProduct F ω)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
      ≤
    (Fintype.card Cand : ℝ) *
      (rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m +
        (m : ℝ) * ε) := by
  have hfinite :=
    avg_exists_maxEvent_le_card_mul_condorcetRecursiveGaussian_of_symmetry
      p hr Max c0 hdisjoint hsym F hlen hε hF hmean hMax hTwo
  rw [condorcetRecursiveGaussian_eq_rhoBoundSequence r m] at hfinite
  exact hfinite

/--
Finite form of Mossel's Theorem 1.5 under any power-profile upper bound `hseq` on the sequence
`B_m(ρ, 1/2)`. Mossel's Lemma 5.4 supplies such a bound asymptotically.
-/
theorem avg_exists_maxEvent_le_card_mul_powerProfile_of_rhoBoundSequence
    (p : FiniteProbabilityMass Ω)
    {r m : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    (F : Cand → List (Ω → ℝ))
    (hlen : ∀ c : Cand, (F c).length = m + 1)
    {ε α C : ℝ} (hε : 0 ≤ ε)
    (hseq :
      rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m
        ≤ rhoBoundPowerProfile α C m)
    (hF : ∀ c : Cand, listFunctionsMemIcc (F c))
    (hmean : ∀ c : Cand, ∀ f ∈ F c, p.avg f = 1 / 2)
    (hMax :
      ∀ c : Cand, ∀ ω : Ω,
        eventIndicator (Max c) ω ≤ listPointwiseProduct (F c) ω)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
      ≤
    (Fintype.card Cand : ℝ) *
      (rhoBoundPowerProfile α C m + (m : ℝ) * ε) := by
  have hB :=
    avg_exists_maxEvent_le_card_mul_rhoBoundSequence
      p hr Max F hlen hε hF hmean hMax hTwo
  have hinside :
      rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m + (m : ℝ) * ε
        ≤ rhoBoundPowerProfile α C m + (m : ℝ) * ε := by
    linarith
  exact hB.trans
    (mul_le_mul_of_nonneg_left hinside (by positivity))

/--
Symmetric form of `avg_exists_maxEvent_le_card_mul_powerProfile_of_rhoBoundSequence`, for the
case in the proof of Mossel's Theorem 1.5 where all candidates have the same maximality
probability.
-/
theorem avg_exists_maxEvent_le_card_mul_powerProfile_of_rhoBoundSequence_of_symmetry
    (p : FiniteProbabilityMass Ω)
    {r m : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    (c0 : Cand)
    (hdisjoint :
      ∀ ω : Ω, ∀ c d : Cand, Max c ω → Max d ω → c = d)
    (hsym :
      ∀ c : Cand,
        p.avg (eventIndicator (Max c))
          = p.avg (eventIndicator (Max c0)))
    (F : List (Ω → ℝ)) (hlen : F.length = m + 1)
    {ε α C : ℝ} (hε : 0 ≤ ε)
    (hseq :
      rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m
        ≤ rhoBoundPowerProfile α C m)
    (hF : listFunctionsMemIcc F)
    (hmean : ∀ f ∈ F, p.avg f = 1 / 2)
    (hMax :
      ∀ ω : Ω, eventIndicator (Max c0) ω ≤ listPointwiseProduct F ω)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
      ≤
    (Fintype.card Cand : ℝ) *
      (rhoBoundPowerProfile α C m + (m : ℝ) * ε) := by
  have hB :=
    avg_exists_maxEvent_le_card_mul_rhoBoundSequence_of_symmetry
      p hr Max c0 hdisjoint hsym F hlen hε hF hmean hMax hTwo
  have hinside :
      rhoBoundSequence (rhoMaxVote r) (1 / 2 : ℝ) m + (m : ℝ) * ε
        ≤ rhoBoundPowerProfile α C m + (m : ℝ) * ε := by
    linarith
  exact hB.trans
    (mul_le_mul_of_nonneg_left hinside (by positivity))

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
