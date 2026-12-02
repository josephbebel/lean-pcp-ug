import UniqueGames.RichGames.LongCodeSoundnessRange

/-!
# The weighted Rich Games long-code reduction

The §5.2 soundness proof uses Theorem 2.13 at a single even degree, set by
the noise parameter. An eventual fourth-moment estimate at each fixed even
degree suffices. Below the dimension cutoff the source game already has a
strategy of value at least the reciprocal of its left alphabet size.
-/

namespace UniqueGames.RichGames

open Games Slice.SymmetricGroup

noncomputable section

universe w

/-- The concrete §5 long-code reduction has completeness and soundness in
every positive source dimension given the eventual two-to-one fourth-moment
estimate. The target alphabet, noise, and soundness gap are chosen before
the source game. -/
theorem exists_longCodeReduction_weighted_of_eventualFourthMomentBound
    (hmoment : ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n → TwoToOneFourthMomentBound n (2 * d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ρ : NNReal, ∃ hρ : ρ ≤ 1, ρ < 1 ∧ ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ {L R Ω : Type w} [Fintype L] [Fintype R] [Fintype Ω]
        [DecidableEq L] [DecidableEq R] [DecidableEq Ω] {n : ℕ}
        (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω),
        0 < n → (∀ ω, IsDToOne 2 (Pg.proj ω)) → IsRichE Pg →
        (∀ σ : Strategy R L (Fin n) (Fin (2 * n)),
          1 - 2 * (1 - Pg.winProb σ) - 3 * ε ≤
            (ugTest (m := k + 2) Pg ρ hρ).winProb
              (dictator (m := k + 2) σ.2, dictator (m := k + 2) σ.2)) ∧
        (∀ F : Strategy (L × LongCodePoint (k + 2) (2 * n))
            (L × LongCodePoint (k + 2) (2 * n)) (ZMod (k + 2)) (ZMod (k + 2)),
          ε ≤ (ugTest (m := k + 2) Pg ρ hρ).winProb F →
            ∃ σ : Strategy R L (Fin n) (Fin (2 * n)), η < Pg.winProb σ) := by
  obtain ⟨k, ρ, hρ, hρlt, hnoise, d, hd, η, hη, hηε, hsound⟩ :=
    ugTest_soundness_of_fourthMomentBound.{w} ε hε
  obtain ⟨N, hN⟩ := hmoment d
  let lowDimGap : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hgap : 0 < lowDimGap := by dsimp [lowDimGap]; positivity
  refine ⟨k, ρ, hρ, hρlt, min η lowDimGap, lt_min hη hgap, (min_le_left _ _).trans hηε, ?_⟩
  intro L R Ω _ _ _ _ _ _ n Pg hn htwo hrich
  constructor
  · intro σ
    have hcomp := ugTest_completeness (m := k + 2) Pg ρ hρ htwo σ
    linarith
  · intro F hF
    rcases le_or_gt (n - 1) N with hsmall | hlarge
    · obtain ⟨σ, hσ⟩ := exists_strategy_winProb_ge_inv Pg hn
      refine ⟨σ, lt_of_lt_of_le ?_ hσ⟩
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : (n : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (show n ≤ N + 1 by omega)
      have hlt : lowDimGap < 1 / (n : ℝ) := by
        dsimp only [lowDimGap]
        rw [div_lt_div_iff₀ (by positivity) hnR]
        nlinarith
      exact (min_le_right _ _).trans_lt hlt
    · obtain ⟨σ, hσ⟩ := hsound Pg hn (hN (n - 1) hlarge) htwo hrich F hF
      exact ⟨σ, (min_le_left _ _).trans_lt hσ⟩

end

end UniqueGames.RichGames
