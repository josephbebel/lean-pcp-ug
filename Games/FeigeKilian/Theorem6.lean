import Games.FeigeKilian.CleverVerifier

/-!
# Feige--Kilian, Theorem 6

Theorem 6 of Feige--Kilian, *Impossibility results for recycling random bits in two-prover
proof systems*: for a `Y`-soft game with `X`-degree at most `d`, a clever verifier that uses
`c log n` random bits to choose two sets of at most `ℓ < n^ε / 2` questions cannot make the
error smaller than about `(d ℓ)^(-O(c/ε))`. This file states the finite form, with the number of
advice rounds fixed to `K = ⌊c / (ε - φ)⌋`, `φ = (1 + log₂ ℓ) / log₂ n`, as in Lemma 12. The
ingredients (the shrinking of the advice patterns and the guess of the other prover's
questions) are proved in `Games.FeigeKilian.CleverVerifier`.
-/

namespace Games.FeigeKilian

noncomputable section

section
open Probability

open Classical

/--
Theorem 6 of Feige--Kilian, for a verifier that reads a seed `r ∈ {0,1}^b`.

Assume `b ≤ c log₂ n`, the two phases have at most `ℓ` questions each, `ℓ < n^ε / 2`,
`φ = (1 + log₂ ℓ) / log₂ n`, the game is `Y`-soft at size `t` (`YSoftExtension`), every `x` has
at most `d` neighbours in the support `S`, `k = n^ε / (2ℓ)` is a positive integer, `2ℓk ≤ t` and
`dℓ ≤ t`. Then there is a provers' strategy against which the clever verifier accepts on a
fraction at least `(∑_{j ≤ K} C(|phase₁| + |phase₂|, j))⁻¹ · (dℓ)^(-K)` of the seeds, where
`K = ⌊c / (ε - φ)⌋`. The proof derives `φ < ε` from `ℓ < n^ε / 2` through
`log (n^ε / (2ℓ)) = (ε - φ) log n`.
-/
theorem feigeKilian_theorem6_clever_verifier_lower_bound
    {X Y P Q : Type*}
    [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (X ⊕ Y)]
    {m b ell : ℕ}
    (S : Finset (X × Y))
    (question : (Fin b → Bool) → Fin m → X ⊕ Y)
    (phase₁ phase₂ : Finset (Fin m))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k d t : ℕ)
    (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n)
    (hbudget : (ell : ℝ) < n ^ ε / 2)
    (hdegree : ∀ x : X, (S.filter (fun p => p.1 = x)).card ≤ d)
    (hd : 0 < d) (hell : 0 < ell) (fallback : Y)
    (accept : X → Y → P → Q → Prop)
    (hysoft : YSoftExtension S accept t)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hk : 0 < k) (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : d * ell ≤ t) :
    ∃ strategy : FeigeKilianCleverStrategy X Y P Q ell,
      (1 : ℝ) /
          (∑ j ∈ Finset.range (Nat.floor (c / (ε - φ)) + 1),
            Nat.choose (phase₁.card + phase₂.card) j) *
          (1 / ((d * ell : ℕ) : ℝ)) ^ Nat.floor (c / (ε - φ)) ≤
        (Finset.filter (fun r : (Fin b → Bool) =>
          feigeKilianCleverVerifierAccepts S accept strategy
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₂ r hphase₂)
            (FeigeKilianCleverQuestionSet.ofCanonicalPhase
              question phase₁ r hphase₁))
          (Finset.univ : Finset (Fin b → Bool))).card /
          (Fintype.card (Fin b → Bool) : ℝ) := by
  have hell' : (0 : ℝ) < (ell : ℝ) := by
    exact_mod_cast hell
  have hratio : 1 < n ^ ε / (2 * (ell : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ell : ℝ))).2
    nlinarith [hbudget]
  let K : ℕ := Nat.floor (c / (ε - φ))
  have hlogratio : 0 < Real.log (n ^ ε / (2 * (ell : ℝ))) :=
    Real.log_pos hratio
  have hlogeq :
      Real.log (n ^ ε / (2 * (ell : ℝ))) = (ε - φ) * Real.log n := by
    exact feigeKilian_log_shrink_factor_eq hn hell' hphi
  have hdiff : 0 < ε - φ := by
    by_contra hnot
    have hle : ε - φ ≤ 0 := le_of_not_gt hnot
    have hnonpos :
        (ε - φ) * Real.log n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt (Real.log_pos hn))
    linarith
  have hphi' : φ < ε := sub_pos.mp hdiff
  have hK : Nat.floor (c / (ε - φ)) ≤ K := by
    exact le_rfl
  have h :=
    feigeKilian_canonical_visible_common_strategy_success_mass_lower_bound_of_seed_bits
      (K := K) S question phase₁ phase₂ hphase₁ hphase₂ k d t n c ε φ hn
      hbits hfactor hphi hphi' hK hdegree hd hell fallback accept hysoft hk
      hpublicCarrier hlocalCarrier
  rcases h with ⟨strategy, _, _, hmass⟩
  exact ⟨strategy, by simpa [K] using hmass⟩

end

end

end Games.FeigeKilian
