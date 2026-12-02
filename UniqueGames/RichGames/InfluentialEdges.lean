import UniqueGames.RichGames.LongCodeReduction

/-!
# Influential edges in the weighted Rich Games test

An accepting assignment yields a single output fibre and a source labelling
whose selected coordinate has high influence both in a vertex average and
in the restricted function on a positive mass of incident edges.
-/

namespace UniqueGames.RichGames

open Games

noncomputable section

universe u

/-- The influential-coordinate and conditioning steps of Section 5.2.
The alphabet, noise, and influence threshold are uniform over source sizes. -/
theorem exists_fiber_prob_influential_edges (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ρ : NNReal, ∃ hρ : ρ ≤ 1,
      ρ < 1 ∧ 1 - (ρ : ℝ) ≤ ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {L R Ω : Type u} [Fintype L] [Fintype R] [Fintype Ω]
        [DecidableEq L] [DecidableEq R] [DecidableEq Ω] {n : ℕ}
        (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω), 0 < n →
        ∀ F : Strategy (L × LongCodePoint (k + 2) (2 * n))
            (L × LongCodePoint (k + 2) (2 * n)) (ZMod (k + 2)) (ZMod (k + 2)),
          ε ≤ (ugTest (m := k + 2) Pg ρ hρ).winProb F →
          ∃ r : ZMod (k + 2), ∃ G : L × LongCodePoint (k + 2) (2 * n) → ZMod (k + 2),
            (G = F.1 ∨ G = F.2) ∧ ∃ a : R → Fin n,
              δ / 2 * (ε / (4 * ((k + 2 : ℕ) : ℝ))) ≤ Pg.q.prob (fun e =>
                δ ≤ longCodeInfluence (q := k + 2) (hFun Pg ρ G r (Pg.left e)) (a (Pg.left e)) ∧
                δ / 2 ≤ longCodeInfluence (q := k + 2) (gFun Pg ρ G r e) (a (Pg.left e))) := by
  classical
  obtain ⟨k, ρ, hρ, hρlt, hρε, δ, hδ, hinfl⟩ := exists_fiber_prob_influential.{u} ε hε
  refine ⟨k, ρ, hρ, hρlt, hρε, δ, hδ, ?_⟩
  intro L R Ω _ _ _ _ _ _ n Pg hn F hF
  obtain ⟨r, hr⟩ := hinfl Pg hn F hF
  let high (G : L × LongCodePoint (k + 2) (2 * n) → ZMod (k + 2)) (v : R) : Prop :=
    ∃ j : Fin n, δ ≤ longCodeInfluence (q := k + 2) (hFun Pg ρ G r v) j
  let c : ℝ := ε / (4 * ((k + 2 : ℕ) : ℝ))
  have htwo : ε / (2 * ((k + 2 : ℕ) : ℝ)) = 2 * c := by
    dsimp only [c]
    field_simp
    ring
  have hsum : 2 * c ≤ (qLeft (srcE Pg)).prob (high F.1) +
      (qLeft (srcE Pg)).prob (high F.2) := by
    rw [← htwo]
    exact hr.trans (prob_or_le _ _ _)
  obtain ⟨G, hside, hG⟩ : ∃ G : L × LongCodePoint (k + 2) (2 * n) → ZMod (k + 2),
      (G = F.1 ∨ G = F.2) ∧ c ≤ (qLeft (srcE Pg)).prob (high G) := by
    by_cases h : c ≤ (qLeft (srcE Pg)).prob (high F.1)
    · exact ⟨F.1, Or.inl rfl, h⟩
    · exact ⟨F.2, Or.inr rfl, by linarith⟩
  have hex (v : R) : ∃ j : Fin n,
      high G v → δ ≤ longCodeInfluence (q := k + 2) (hFun Pg ρ G r v) j := by
    by_cases h : high G v
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨⟨0, hn⟩, fun hv => (h hv).elim⟩
  choose a ha using hex
  refine ⟨r, G, hside, a, ?_⟩
  let S (v : R) (e : Ω) :=
    δ / 2 ≤ longCodeInfluence (q := k + 2) (gFun Pg ρ G r e) (a v)
  have hchain := prob_chain_src Pg (high G) S fun v hv =>
    prob_influential_gFun Pg ρ hρ G r v (a v) hδ.le (ha v hv)
  exact (mul_le_mul_of_nonneg_left hG (div_nonneg hδ.le (by norm_num))).trans
    (hchain.trans (prob_mono _ _ _ fun e he => ⟨ha _ he.1, he.2⟩))

end

end UniqueGames.RichGames
