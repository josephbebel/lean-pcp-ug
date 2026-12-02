import Games.FeigeKilian.Theorem6
import Games.FeigeKilian.CleverOrientation

/-!
# Feige--Kilian, Theorem 6 on the orientation game

This file applies Theorem 6 (`feigeKilian_theorem6_clever_verifier_lower_bound`) to the
orientation game of Section 5 on a `d`-regular graph. Edge expansion of all sets of at most `m`
vertices gives the `Y`-softness of the game (Lemma 15), and regularity bounds its `X`-degree by
`d`.
-/

namespace Games.FeigeKilian

noncomputable section

section
open Probability

open Classical

/--
Theorem 6 of Feige--Kilian for the orientation game on a `d`-regular graph `H` in which every set
of at most `m` vertices has edge expansion at least `d - k/4`, with `7t < 2m`. Under the
randomness and size hypotheses of `feigeKilian_theorem6_clever_verifier_lower_bound`, there is a
provers' strategy against which the clever verifier accepts on a fraction at least
`(∑_{j ≤ K} C(|phase₁| + |phase₂|, j))⁻¹ · (dℓ)^(-K)` of the seeds, `K = ⌊c / (ε - φ)⌋`.
-/
theorem feigeKilian_orientation_theorem6_clever_verifier_lower_bound
    {V : Type*}
    (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    [DecidableEq V] [LinearOrder V] [LinearOrder (V ⊕ V)] [Nonempty H.Dart]
    {m b ell : ℕ}
    (d k t : ℕ)
    (phase₁ phase₂ : Finset (Fin m))
    (question : (Fin b → Bool) → Fin m → V ⊕ V)
    (hreg : H.IsRegularOfDegree d) (hk : 0 < k)
    (hsize : 7 * t < 2 * m)
    (hexpand : ∀ Q : Finset V, Q.card ≤ m → edgeExpansionAtLeast H d k Q)
    (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n)
    (hbudget : (ell : ℝ) < n ^ ε / 2)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hd : 0 < d) (hell : 0 < ell) (fallback : V)
    (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy V V (V → Bool) (V → Bool) ell,
      (1 : ℝ) /
          (∑ j ∈ Finset.range (Nat.floor (c / (ε - φ)) + 1),
            Nat.choose (phase₁.card + phase₂.card) j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ Nat.floor (c / (ε - φ)) ≤
        (Finset.filter (fun r : (Fin b → Bool) =>
          feigeKilianCleverVerifierAccepts (orientationGameSupport H)
            (orientationPairAccept H k) strategy
              (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                question phase₂ r hphase₂)
              (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                question phase₁ r hphase₁))
          (Finset.univ : Finset (Fin b → Bool))).card /
          (Fintype.card (Fin b → Bool) : ℝ) := by
  let : Nonempty V :=
    ⟨(Classical.choice (inferInstance : Nonempty H.Dart)).fst⟩
  have hysoft := feigeKilian_orientation_game_y_soft_of_expansion_range
    H d k m t hreg hk hsize hexpand
  have hdegree := feigeKilian_orientation_game_support_left_degree_le H d hreg
  exact feigeKilian_theorem6_clever_verifier_lower_bound
    (S := orientationGameSupport H) (question := question)
    phase₁ phase₂ hphase₁ hphase₂ k d t n c ε φ hn hbits hphi hbudget
    hdegree hd hell fallback (orientationPairAccept H k) hysoft hfactor hk
    hpublicCarrier hlocalCarrier

end

end

end Games.FeigeKilian
