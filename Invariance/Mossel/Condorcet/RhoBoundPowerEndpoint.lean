import Invariance.Mossel.Condorcet.RhoBoundEndpoint
import Invariance.Mossel.RhoBound.PowerProfile

/-!
# Condorcet bound with the power profile of Lemma 5.4

This file inserts the power-profile form of Lemma 5.4 of Mossel, "Gaussian bounds for noise
correlation of functions" (`rhoBoundSequence_powerProfile_eventually`) into the finite form of
Theorem 1.5 (majority is best for Condorcet, MIBFC).
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace Condorcet

namespace FiniteProbabilityMass

open Invariance.Mossel.FiniteProbabilityMass Probability

variable {Ω Cand : Type*} [Fintype Ω] [Fintype Cand]

/--
Finite form of Mossel's Theorem 1.5 with Lemma 5.4 applied.

Assume every pair of `[0,1]`-valued functions satisfies the two-function bound
`E[fg] ≤ stabThrMax₂ ρ E[f] E[g] + ε`, where `ρ = rhoMaxVote r`. For every exponent `α` with
`0 < α < (1 - ρ²) / ρ²` there are constants `C > 0` and `N` such that for all `m ≥ N` the
probability that some candidate is maximal is at most `|Cand| · (rhoBoundPowerProfile α C m + m ε)`.
-/
theorem avg_exists_maxEvent_le_card_mul_powerProfile_eventually
    (p : FiniteProbabilityMass Ω)
    {r : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (hαlt : α < (1 - rhoMaxVote r ^ (2 : ℕ)) / rhoMaxVote r ^ (2 : ℕ))
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ m : ℕ, N ≤ m →
        ∀ (F : Cand → List (Ω → ℝ)),
          (∀ c : Cand, (F c).length = m + 1) →
          (∀ c : Cand, listFunctionsMemIcc (F c)) →
          (∀ c : Cand, ∀ f ∈ F c, p.avg f = 1 / 2) →
          (∀ c : Cand, ∀ ω : Ω,
            eventIndicator (Max c) ω ≤ listPointwiseProduct (F c) ω) →
          p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
            ≤
          (Fintype.card Cand : ℝ) *
            (rhoBoundPowerProfile α C m + (m : ℝ) * ε) := by
  have hρ : 0 < rhoMaxVote r ∧ rhoMaxVote r < 1 :=
    ⟨rhoMaxVote_pos hr, rhoMaxVote_lt_one hr⟩
  have hμ : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by
    norm_num
  rcases rhoBoundSequence_powerProfile_eventually hρ hμ hα hαlt with
    ⟨C, N, hCpos, hseq⟩
  refine ⟨C, N, hCpos, ?_⟩
  intro m hm F hlen hF hmean hMax
  exact avg_exists_maxEvent_le_card_mul_powerProfile_of_rhoBoundSequence
    p hr Max F hlen hε (hseq m hm) hF hmean hMax hTwo

/--
Symmetric form of `avg_exists_maxEvent_le_card_mul_powerProfile_eventually`: the
fixed-candidate-to-any-candidate step in the proof of Mossel's Theorem 1.5.
-/
theorem avg_exists_maxEvent_le_card_mul_powerProfile_eventually_of_symmetry
    (p : FiniteProbabilityMass Ω)
    {r : ℕ} (hr : 1 < r)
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
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 < α)
    (hαlt : α < (1 - rhoMaxVote r ^ (2 : ℕ)) / rhoMaxVote r ^ (2 : ℕ))
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ m : ℕ, N ≤ m →
        ∀ (F : List (Ω → ℝ)),
          F.length = m + 1 →
          listFunctionsMemIcc F →
          (∀ f ∈ F, p.avg f = 1 / 2) →
          (∀ ω : Ω, eventIndicator (Max c0) ω ≤ listPointwiseProduct F ω) →
          p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
            ≤
          (Fintype.card Cand : ℝ) *
            (rhoBoundPowerProfile α C m + (m : ℝ) * ε) := by
  have hρ : 0 < rhoMaxVote r ∧ rhoMaxVote r < 1 :=
    ⟨rhoMaxVote_pos hr, rhoMaxVote_lt_one hr⟩
  have hμ : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by
    norm_num
  rcases rhoBoundSequence_powerProfile_eventually hρ hμ hα hαlt with
    ⟨C, N, hCpos, hseq⟩
  refine ⟨C, N, hCpos, ?_⟩
  intro m hm F hlen hF hmean hMax
  exact avg_exists_maxEvent_le_card_mul_powerProfile_of_rhoBoundSequence_of_symmetry
    p hr Max c0 hdisjoint hsym F hlen hε (hseq m hm) hF hmean hMax hTwo

/--
Finite form of Mossel's Theorem 1.5 with Lemma 5.4 applied at exponent `α = 2`. The inequality
`2 < (1 - rhoMaxVote r^2) / rhoMaxVote r^2` makes this exponent admissible, and is the
arithmetic reason the fixed-candidate probability has the paper's `k^{-2+o(1)}` behavior.
-/
theorem avg_exists_maxEvent_le_card_mul_quadraticProfile_eventually
    (p : FiniteProbabilityMass Ω)
    {r : ℕ} (hr : 1 < r)
    (Max : Cand → Ω → Prop)
    [∀ c : Cand, DecidablePred (Max c)]
    [DecidablePred fun ω : Ω => ∃ c : Cand, Max c ω]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ m : ℕ, N ≤ m →
        ∀ (F : Cand → List (Ω → ℝ)),
          (∀ c : Cand, (F c).length = m + 1) →
          (∀ c : Cand, listFunctionsMemIcc (F c)) →
          (∀ c : Cand, ∀ f ∈ F c, p.avg f = 1 / 2) →
          (∀ c : Cand, ∀ ω : Ω,
            eventIndicator (Max c) ω ≤ listPointwiseProduct (F c) ω) →
          p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
            ≤
          (Fintype.card Cand : ℝ) *
            (rhoBoundPowerProfile 2 C m + (m : ℝ) * ε) := by
  exact avg_exists_maxEvent_le_card_mul_powerProfile_eventually
    p hr Max hε (by norm_num : 0 < (2 : ℝ))
    (two_lt_rhoMaxVote_rhoBoundExponent hr) hTwo

/--
Symmetric fixed-candidate form of
`avg_exists_maxEvent_le_card_mul_quadraticProfile_eventually`.
-/
theorem avg_exists_maxEvent_le_card_mul_quadraticProfile_eventually_of_symmetry
    (p : FiniteProbabilityMass Ω)
    {r : ℕ} (hr : 1 < r)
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
    {ε : ℝ} (hε : 0 ≤ ε)
    (hTwo :
      ∀ (f g : Ω → ℝ),
        (∀ ω : Ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        (∀ ω : Ω, 0 ≤ g ω ∧ g ω ≤ 1) →
        p.avg (fun ω : Ω => f ω * g ω)
          ≤ stabThrMax₂ (rhoMaxVote r) (p.avg f) (p.avg g) + ε) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ m : ℕ, N ≤ m →
        ∀ (F : List (Ω → ℝ)),
          F.length = m + 1 →
          listFunctionsMemIcc F →
          (∀ f ∈ F, p.avg f = 1 / 2) →
          (∀ ω : Ω, eventIndicator (Max c0) ω ≤ listPointwiseProduct F ω) →
          p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
            ≤
          (Fintype.card Cand : ℝ) *
            (rhoBoundPowerProfile 2 C m + (m : ℝ) * ε) := by
  exact avg_exists_maxEvent_le_card_mul_powerProfile_eventually_of_symmetry
    p hr Max c0 hdisjoint hsym hε (by norm_num : 0 < (2 : ℝ))
    (two_lt_rhoMaxVote_rhoBoundExponent hr) hTwo

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
