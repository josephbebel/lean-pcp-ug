import Invariance.Mossel.Condorcet.MIBFC
import Invariance.Mossel.Condorcet.DisjointEvents
import Invariance.Mossel.Condorcet.UnionBound

/-!
# Finite form of the Condorcet bound

This file combines the fixed-candidate product estimate from the proof of Theorem 1.5 of Mossel,
"Gaussian bounds for noise correlation of functions" (majority is best for Condorcet, MIBFC)
with the finite union bound. It proves the step that passes from bounding the probability that
candidate `1` is maximal to bounding the probability that some candidate is the unique maximum,
before the asymptotic estimate on the recursive Gaussian threshold (Lemma 5.4) is applied.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

namespace Condorcet

namespace FiniteProbabilityMass

open Invariance.Mossel.FiniteProbabilityMass Probability

variable {Ω Cand : Type*} [Fintype Ω] [Fintype Cand]

/--
Finite form of Mossel's Theorem 1.5, before the asymptotic estimate of Lemma 5.4.

For every candidate `c`, assume the event `Max c` is pointwise dominated by a product of
`m + 1` balanced comparison indicators. If every two-function split satisfies the MIST upper
bound at the reduced Condorcet correlation, then the probability that some candidate is maximal
is at most the number of candidates times the fixed-candidate recursive Gaussian bound.
-/
theorem avg_exists_maxEvent_le_card_mul_condorcetRecursiveGaussian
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
      (stabThrMaxList (List.replicate m (rhoMaxVote r))
        (List.replicate (m + 1) (1 / 2 : ℝ)) +
          (m : ℝ) * ε) := by
  refine avg_eventIndicator_exists_le_card_mul p Max ?_
  intro c
  have hdom :
      p.avg (eventIndicator (Max c)) ≤
        p.avg (listPointwiseProduct (F c)) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise p
      (hMax c)
  have hfixed :=
    avg_listPointwiseProduct_le_condorcetRecursiveGaussian
      p hr (F c) (hlen c) hε (hF c) (hmean c) hTwo
  exact hdom.trans hfixed

/--
Symmetric finite form of Mossel's Theorem 1.5.

This is the paper's fixed-candidate-to-any-candidate step: if the candidate maximality events
are pairwise disjoint and all candidates have the same maximality probability, then the union
probability is exactly the number of candidates times the fixed-candidate probability. The
fixed-candidate probability is then bounded by the recursive Gaussian threshold.
-/
theorem avg_exists_maxEvent_le_card_mul_condorcetRecursiveGaussian_of_symmetry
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
      (stabThrMaxList (List.replicate m (rhoMaxVote r))
        (List.replicate (m + 1) (1 / 2 : ℝ)) +
          (m : ℝ) * ε) := by
  have hexact :
      p.avg (eventIndicator fun ω : Ω => ∃ c : Cand, Max c ω)
        = (Fintype.card Cand : ℝ) *
          p.avg (eventIndicator (Max c0)) :=
    avg_eventIndicator_exists_eq_card_mul_of_pairwiseDisjoint_uniform
      p Max hdisjoint hsym
  have hdom :
      p.avg (eventIndicator (Max c0)) ≤ p.avg (listPointwiseProduct F) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise p hMax
  have hfixed :=
    avg_listPointwiseProduct_le_condorcetRecursiveGaussian
      p hr F hlen hε hF hmean hTwo
  rw [hexact]
  exact mul_le_mul_of_nonneg_left
    (hdom.trans hfixed) (by positivity)

end FiniteProbabilityMass

end Condorcet

end

end Invariance.Mossel
