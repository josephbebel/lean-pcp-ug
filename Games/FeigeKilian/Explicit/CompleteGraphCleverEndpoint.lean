import Games.FeigeKilian.Explicit.CompleteGraphEndpoint

/-!
# Feige–Kilian: the clever-verifier bound for complete graphs

On the complete graph with `N = q ^ (2h) + 1` vertices, one pair of digit code maps gives both
Section 5.3 facts for the digitized orientation game: its value is at most `N ^ (-c)` and it is
`Y`-soft (`feigeKilian_completeGraph_digit_orientation_endpoint`). This file combines them with
the Section 4 lower bound for clever verifiers with Boolean seeds, so that a single statement
(`feigeKilian_completeGraph_digit_clever_seed_endpoint`) gives both the low value of the game and
the lower bound on the probability that a clever verifier accepts.
-/

namespace Games.FeigeKilian
section
open Probability

noncomputable section

open Classical

private noncomputable instance completeGraphSumLinearOrder (N : ℕ) :
    LinearOrder (Fin N ⊕ Fin N) := by
  let eV : (Fin N ⊕ Fin N) ≃ Fin (Fintype.card (Fin N ⊕ Fin N)) :=
    Fintype.equivFin _
  exact LinearOrder.lift' eV eV.injective

/-- Feige–Kilian, Theorem 6 for the digitized orientation game on the complete graph with
`N = q ^ (2h) + 1` vertices (`q = 5k`, `16 ≤ h`, `0 < k`, `7t < 2m`, `4 (m - 1) ≤ k`). There are
digit code maps such that the game has value at most `N ^ (-c)` for some `c > 0`, and, against a
clever verifier whose two question phases are generated from `b ≤ cSeed · log₂ n` random bits,
there is a strategy and an advice pattern `A` accepted with probability over the seeds at least
`(∑_{j ≤ K} C(|phase₁| + |phase₂|, j))⁻¹ · (q ^ (2h) · phaseEll) ^ (-K)`. The parameters
`seedK`, `ε`, `φ`, `K` satisfy the relations of the Section 4 bound, and `t` must be at least
`2 · phaseEll · seedK` and `q ^ (2h) · phaseEll`. -/
theorem feigeKilian_completeGraph_digit_clever_seed_endpoint
    (q k h m t : ℕ) (hh : 16 ≤ h) (hk : 0 < k) (hq : q = 5 * k)
    (hsize : 7 * t < 2 * m) (hexpand : 4 * (m - 1) ≤ k)
    {phaseM b K phaseEll : ℕ}
    (phase₁ phase₂ : Finset (Fin phaseM))
    (question : (Fin b → Bool) → Fin phaseM →
      Fin (q ^ (2 * h) + 1) ⊕ Fin (q ^ (2 * h) + 1))
    (hphase₁ : phase₁.card ≤ phaseEll) (hphase₂ : phase₂.card ≤ phaseEll)
    (seedK : ℕ) (n cSeed ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ cSeed * log2 n)
    (hfactor : (seedK : ℝ) = n ^ ε / (2 * (phaseEll : ℝ)))
    (hphi : φ = (1 + log2 (phaseEll : ℝ)) / log2 n) (hφ : φ < ε)
    (hK : Nat.floor (cSeed / (ε - φ)) ≤ K)
    (hseedK : 0 < seedK) (hphaseEll : 0 < phaseEll)
    (fallback : Fin (q ^ (2 * h) + 1))
    (hpublicCarrier : 2 * phaseEll * seedK ≤ t)
    (hlocalCarrier : q ^ (2 * h) * phaseEll ≤ t) :
    letI : Nat.AtLeastTwo (q ^ (2 * h) + 1) := ⟨by
      have hqpos : 0 < q := by omega
      have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
      omega⟩
    ∃ codeLeft codeRight :
        (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))).Dart →
          Fin (2 * h) → Fin q,
      ∃ c : ℝ, 0 < c ∧
        (digitOrientationGame (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
          q (2 * h) h k codeLeft codeRight).value ≤
          (Fintype.card (Fin (q ^ (2 * h) + 1)) : ℝ) ^ (-c) ∧
        ∃ strategy :
            FeigeKilianCleverStrategy (Fin (q ^ (2 * h) + 1))
              (Fin (q ^ (2 * h) + 1))
              (DigitListAnswer q (2 * h) k) (DigitListAnswer q (2 * h) k) phaseEll,
          ∃ A : AdvicePattern (phase₁.card + phase₂.card) K,
            ∃ _g : (i : ↥A.1) → Fin (q ^ (2 * h) * phaseEll),
              (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
                  Nat.choose (phase₁.card + phase₂.card) j) *
                  (1 / ((q ^ (2 * h) * phaseEll : ℕ) : ℝ)) ^ K ≤
                (Finset.filter (fun seed : (Fin b → Bool) =>
                  feigeKilianCleverVerifierAccepts
                    (orientationGameSupport
                      (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1))))
                    (digitOrientationPairAccept
                      (⊤ : SimpleGraph (Fin (q ^ (2 * h) + 1)))
                      q (2 * h) h k codeLeft codeRight) strategy
                    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                      question phase₂ seed hphase₂)
                    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                      question phase₁ seed hphase₁))
                  (Finset.univ : Finset (Fin b → Bool))).card /
                  (Fintype.card (Fin b → Bool) : ℝ) := by
  classical
  let N : ℕ := q ^ (2 * h) + 1
  let : Nat.AtLeastTwo N := by
    have hqpos : 0 < q := by omega
    have hp : 0 < q ^ (2 * h) := Nat.pow_pos hqpos
    exact ⟨by dsimp [N]; omega⟩
  obtain ⟨codeLeft, codeRight, c, hc, hvalue, hysoft⟩ :=
    feigeKilian_completeGraph_digit_orientation_endpoint q k h m t hh hk hq hsize hexpand
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (q ^ (2 * h)) := by
    have htop := SimpleGraph.IsRegularOfDegree.top (V := Fin N)
    simpa [N] using htop
  have hdegree : ∀ x : Fin N,
      ((orientationGameSupport (⊤ : SimpleGraph (Fin N))).filter
        (fun p => p.1 = x)).card ≤ q ^ (2 * h) := by
    exact feigeKilian_orientation_game_support_left_degree_le
      (⊤ : SimpleGraph (Fin N)) (q ^ (2 * h)) hreg
  have hqpos : 0 < q := by omega
  have hresult :=
    feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
      (S := orientationGameSupport (⊤ : SimpleGraph (Fin N))) question phase₁ phase₂
      hphase₁ hphase₂ seedK (q ^ (2 * h)) t n cSeed ε φ hn hbits hfactor hphi hφ hK
      hdegree (Nat.pow_pos hqpos) hphaseEll fallback
      (digitOrientationPairAccept (⊤ : SimpleGraph (Fin N)) q (2 * h) h k
        codeLeft codeRight)
      (by simpa [N] using hysoft) hseedK hpublicCarrier hlocalCarrier
  refine ⟨codeLeft, codeRight, c, hc, ?_, ?_⟩
  · simpa [N, Fintype.card_fin] using hvalue
  · simpa [N] using hresult

end
end
end Games.FeigeKilian
