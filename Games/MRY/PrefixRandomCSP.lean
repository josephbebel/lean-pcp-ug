import Games.MRY.PrefixRepetition

/-!
# Moshkovitz–Ramnarayan–Yuen: the random-CSP theorem for the correlated prefix scheme

The random-CSP theorem of Moshkovitz–Ramnarayan–Yuen (MRY), Appendix D combined with the Main
Theorem (`Games.EdgeGame.random_csp_no_robust_embedding_of_scheme_cap`), is stated for a
repetition scheme whose edge type (`carrier`) may depend on the sampled base game.  This file
instantiates it with the non-product prefix scheme `Games.EdgeGame.mryPrefixRepeatedEdgeScheme`
of `Games.MRY.PrefixRepetition`: the first two repeated edges share one base edge and the remaining
`k - 2` edges are independent.  The scheme has size blowup exactly `N ^ (k - 2)`, where `N` is the
number of edges of the sampled base game.
-/

namespace Games.MRY

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeGame

open Classical

set_option maxHeartbeats 5000000 in
/-- The random-CSP no-go theorem for the correlated prefix scheme: for `k ≥ 3` and parameters
satisfying the stated finite conditions, with probability at least `99/100` over the random base
game `z` (uniform permutations and a random constraint table), for every `γ` bounded by the base
value, the prefix repetition of `z` is not a `(γ, 2η)`-robust embedding.  The condition on `δ` is
`δ ≤ (16 Φ (log₂ Φ)²)⁻¹` with `Φ = N ^ (k - 2)` the size blowup, `N = d·t`. -/
theorem _root_.Games.EdgeGame.random_csp_no_robust_embedding_of_mry_prefix_repetition
    {d t k : ℕ} (hd : 0 < d) (ht : 0 < t) (hk2 : 2 ≤ k) (hk3 : 3 ≤ k)
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet] [Nonempty Alphabet]
    [Nonempty (Fin d × Fin t)]
    (β : NNReal) (hβ : β ≤ 1) (η δ : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdlog : 4 * (1 + Real.log (Fintype.card Alphabet : ℝ)) /
        (η ^ (2 : ℕ) * δ ^ (2 : ℕ)) < (d : ℝ))
    (hbudgetGap : 2 * Real.log 2 <
      η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8)
    (htgap : Real.log 800 /
        (η ^ (2 : ℕ) * δ ^ (4 : ℕ) * (d : ℝ) / 8 - 2 * Real.log 2) ≤ (t : ℝ))
    (httwo : Real.log 800 / 2 ≤ (t : ℝ))
    (hε : 2 * η < 1 / 23)
    (hgap : (β : ℝ) + η ≤ 1 - 40 * η)
    (hparallel : 200 * (d : ℝ) ^ (2 : ℕ) ≤
      2 * η * (Fintype.card (Fin d × Fin t) : ℝ))
    (hδbound : δ ≤
      (16 * ((Fintype.card (Fin d × Fin t) : ℝ) ^ (k - 2)) *
        (log2 ((Fintype.card (Fin d × Fin t) : ℝ) ^ (k - 2))) ^ 2)⁻¹) :
    ((FDist.uniform (Fin d → Equiv.Perm (Fin t))).prod
        (randomConstraintTable β hβ)).prob
      (fun z =>
        ∀ γ : ℕ → ℝ,
          (∀ m, γ m ≤ (randomCspGame (Alphabet := Alphabet) hd ht z).value) →
          letI := (mryPrefixRepeatedEdgeScheme
            (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
            (E := Fin d × Fin t) k hk2).carrierFintype
              (randomCspGame (Alphabet := Alphabet) hd ht z)
          letI := (mryPrefixRepeatedEdgeScheme
            (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
            (E := Fin d × Fin t) k hk2).carrierNonempty
              (randomCspGame (Alphabet := Alphabet) hd ht z)
          ¬ IsRobustEmbedding
            ((mryPrefixRepeatedEdgeScheme
              (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
              (E := Fin d × Fin t) k hk2).repeated
                (randomCspGame (Alphabet := Alphabet) hd ht z)) γ (2 * η)) ≥
      (99 / 100 : ℝ) := by
  let scheme := mryPrefixRepeatedEdgeScheme
    (X := Fin t) (Y := Fin t) (A := Alphabet) (B := Alphabet)
    (E := Fin d × Fin t) k hk2
  let N : ℝ := (Fintype.card (Fin d × Fin t) : ℝ)
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hηN : 2 * η * N < (1 / 23 : ℝ) * N := by
    exact mul_lt_mul_of_pos_right hε hNpos
  have hpar : 200 * (d : ℝ) ^ (2 : ℕ) ≤ 2 * η * N := by
    simpa [N] using hparallel
  have hpar' : 200 * (d : ℝ) ^ (2 : ℕ) < (1 / 23 : ℝ) * N :=
    hpar.trans_lt hηN
  have hd1 : 1 ≤ d := by omega
  have hd1real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd2real : (1 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have hN512 : (512 : ℝ) ≤ N := by
    nlinarith [hpar', hd2real]
  have hNone : (1 : ℝ) ≤ N := by linarith
  have hkexp : 1 ≤ k - 2 := by omega
  have hpow : N ≤ N ^ (k - 2) := by
    have hpow' := pow_le_pow_right₀ hNone hkexp
    simpa using hpow'
  have hΦlarge : (512 : ℝ) ≤
      scheme.sizeCap (Fintype.card (Fin d × Fin t)) := by
    simpa [scheme, mryPrefixRepeatedEdgeScheme, N] using hN512.trans hpow
  have hδbound' : δ ≤
      (16 * scheme.sizeCap (Fintype.card (Fin d × Fin t)) *
        (log2 (scheme.sizeCap (Fintype.card (Fin d × Fin t)))) ^ 2)⁻¹ := by
    simpa [scheme, mryPrefixRepeatedEdgeScheme, N] using hδbound
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk2
  have h := random_csp_no_robust_embedding_of_scheme_cap
    (d := d) (t := t) (k := k) (Alphabet := Alphabet)
    hd ht hk β hβ η δ hη hηhalf hδ hδ1 hdlog hbudgetGap htgap httwo hε hgap hparallel
    scheme hΦlarge hδbound'
  simpa only [scheme, mryPrefixRepeatedEdgeScheme] using h

end

end

end Games.MRY
