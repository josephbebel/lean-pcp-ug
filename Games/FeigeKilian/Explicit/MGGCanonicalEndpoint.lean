import Games.FeigeKilian.Explicit.RegularFamily
import Games.FeigeKilian.CleverOrientation

/-!
# Feige–Kilian: the clever-verifier bound for the Margulis–Gabber–Galil family

The Margulis–Gabber–Galil (MGG) lift gives, for every `r ≥ 2`, an 8-regular graph on
`Fin (5 r²)` in which every vertex set of size at most `5 r² / 8` expands with slack `29`
(`mgg_canonical_expanding_graph`). This file applies the orientation-game form of Feige–Kilian's
Theorem 6 (`feigeKilian_orientation_game_seed_bits_success_mass_lower_bound`) to these graphs and
obtains the two-phase clever-verifier success bound on `Fin (5 r²)`. The only extra numerical
hypothesis is `29 ≤ k`, under which the slack-`29` expansion implies the expansion with slack `k`
that the theorem requires.
-/

namespace Games.FeigeKilian
section
open Probability

noncomputable section

open Classical

private noncomputable instance mggCanonicalSumLinearOrder (r : ℕ) :
    LinearOrder (Fin (5 * r ^ 2) ⊕ Fin (5 * r ^ 2)) := by
  let eV : (Fin (5 * r ^ 2) ⊕ Fin (5 * r ^ 2)) ≃
      Fin (Fintype.card (Fin (5 * r ^ 2) ⊕ Fin (5 * r ^ 2))) :=
    Fintype.equivFin _
  exact LinearOrder.lift' eV eV.injective

/-- Every 8-regular graph on `Fin (5 r²)` with `r ≠ 0` has a dart. -/
theorem mgg_canonical_dart_nonempty
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    ∀ H : SimpleGraph (Fin (5 * r ^ 2)),
      H.IsRegularOfDegree 8 → Nonempty H.Dart := by
  intro H hreg
  have hN : 0 < 5 * r ^ 2 := by
    positivity
  let v : Fin (5 * r ^ 2) := ⟨0, hN⟩
  have hneigh : (H.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos]
    rw [H.card_neighborFinset_eq_degree, hreg.degree_eq]
    norm_num
  obtain ⟨w, hw⟩ := hneigh
  have hadj : H.Adj v w := (H.mem_neighborFinset v w).1 hw
  exact ⟨⟨(v, w), hadj⟩⟩

/--
Feige–Kilian, Theorem 6 for the orientation game on the MGG family: for `r ≥ 2` there is an
8-regular graph `H` on `Fin (5 r²)` and a strategy accepted by the clever verifier, over its `b`
random seed bits, with probability at least
`(∑_{j ≤ K} C(|phase₁| + |phase₂|, j))⁻¹ · (8 · ell) ^ (-K)`. The hypotheses are those of
`feigeKilian_orientation_game_seed_bits_success_mass_lower_bound` with expansion cutoff
`m ≤ 5 r² / 8`, together with `29 ≤ k`.
-/
theorem mgg_canonical_orientation_game_seed_bits_success_mass_lower_bound
    (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    {m b K ell : ℕ}
    (phase₁ phase₂ : Finset (Fin m))
    (question : (Fin b → Bool) → Fin m →
      Fin (5 * r ^ 2) ⊕ Fin (5 * r ^ 2))
    (hphase₁ : phase₁.card ≤ ell) (hphase₂ : phase₂.card ≤ ell)
    (k t : ℕ)
    (n c ε φ : ℝ)
    (hn : 1 < n)
    (hbits : (b : ℝ) ≤ c * log2 n)
    (hfactor : (k : ℝ) = n ^ ε / (2 * (ell : ℝ)))
    (hphi : φ = (1 + log2 (ell : ℝ)) / log2 n)
    (hφ : φ < ε)
    (hK : Nat.floor (c / (ε - φ)) ≤ K)
    (hsize : 7 * t < 2 * m)
    (hm : m ≤ (5 * r ^ 2) / 8)
    (hk29 : 29 ≤ k)
    (hk : 0 < k) (hell : 0 < ell)
    (fallback : Fin (5 * r ^ 2))
    (hpublicCarrier : 2 * ell * k ≤ t)
    (hlocalCarrier : 8 * ell ≤ t) :
    ∃ H : SimpleGraph (Fin (5 * r ^ 2)),
      H.IsRegularOfDegree 8 ∧
        ∃ strategy :
            FeigeKilianCleverStrategy (Fin (5 * r ^ 2)) (Fin (5 * r ^ 2))
              (Fin (5 * r ^ 2) → Bool) (Fin (5 * r ^ 2) → Bool) ell,
            (1 : ℝ) / (∑ j ∈ Finset.range (K + 1),
                  Nat.choose (phase₁.card + phase₂.card) j) *
                  (1 / ((8 * ell : ℕ) : ℝ)) ^ K ≤
                (Finset.filter (fun r : (Fin b → Bool) =>
                  feigeKilianCleverVerifierAccepts
                    (orientationGameSupport H)
                    (orientationPairAccept H k) strategy
                    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                      question phase₂ r hphase₂)
                    (FeigeKilianCleverQuestionSet.ofCanonicalPhase
                      question phase₁ r hphase₁))
                  (Finset.univ : Finset (Fin b → Bool))).card /
                  (Fintype.card (Fin b → Bool) : ℝ) := by
  obtain ⟨H, hreg, hexpand29⟩ := mgg_canonical_expanding_graph r hr
  let : DecidableRel H.Adj := Classical.decRel _
  let : Nonempty H.Dart := mgg_canonical_dart_nonempty r hr H hreg
  have hexpand : ∀ Q : Finset (Fin (5 * r ^ 2)),
      Q.card ≤ m → edgeExpansionAtLeast H 8 k Q := by
    intro Q hQ
    have hQ8 : Q.card ≤ (5 * r ^ 2) / 8 := hQ.trans hm
    have hbase := hexpand29 Q hQ8
    have hbase' :=
      (edgeExpansionAtLeast_iff_internalEdgeCount_le H 8 29 Q hreg).1 hbase
    apply (edgeExpansionAtLeast_iff_internalEdgeCount_le H 8 k Q hreg).2
    exact hbase'.trans (Nat.mul_le_mul_right _ hk29)
  refine ⟨H, hreg, ?_⟩
  obtain ⟨strategy, _, _, hsuccess⟩ :=
    feigeKilian_orientation_game_seed_bits_success_mass_lower_bound
      H 8 k m t b K ell phase₁ phase₂ question hreg hk hsize hexpand
      n c ε φ hn hbits hfactor hphi hφ hK hphase₁ hphase₂
      (by norm_num) hell fallback hk hpublicCarrier hlocalCarrier
  exact ⟨strategy, hsuccess⟩

end
end
end Games.FeigeKilian
