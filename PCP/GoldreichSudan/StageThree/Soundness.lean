import PCP.GoldreichSudan.StageThree.Uniformized

/-!
# Goldreich–Sudan §4.2.4 — the fixed-stage strategy union

This file proves the union-bound step of Lemma 4.12 over the finite Stage-III sample space of
`PCP.GoldreichSudan.StageThree.Uniformized`. For fixed restricted samples `S₁` and `S₂` whose
fibers are nonempty, it takes the union of the additive sampling tail over the three finite
answer-function spaces. The Stage-II soundness bound is a hypothesis of this conditional
statement; the probability that it holds is bounded by `AbstractedVerifier.lemma49`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂] [Fintype A] [Fintype A₁] [Fintype A₂]

section StrategyUnion

variable [Nonempty Q]

/-! ### The fixed-`(S₁,S₂)` union bound -/

/-- **Stage III strategy union** (GS Lemma 4.12): if the Stage-II restricted verifier accepts
every answer triple with probability at most `6ε`, then a uniformly random indexed `T` of size
`N` lets some triple be accepted with probability more than `7ε` with probability at most
`|A|^{|Q|}·|A₁|^{|Q₁|}·|A₂|^{|Q₂|}·exp(−2ε²N)` (the additive Hoeffding tail times the number of
strategy triples). -/
theorem eventProb_stageThreeAccept_gt_seven_mul_le
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hsound : ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      V.restrictedAcceptProb S₁ S₂ P P₁ P₂ ≤ 6 * ε) :
    Probability.eventProb (fun T : Fin N → V.stageThreeCoins S₁ S₂ =>
      ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
        7 * ε < V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2) ≤
      (((Fintype.card A ^ Fintype.card Q : ℕ) *
          (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
          (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) := by
  classical
  letI : Nonempty (V.stageThreeCoins S₁ S₂) := by
    let x : Q := Classical.choice (inferInstance : Nonempty Q)
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    have hpair : 0 < V.stageThreePairCard S₁ S₂ x :=
      V.stageThreePairCard_pos S₁ S₂ hne₁ hne₂ x
    have hmultiple : 0 < V.stageThreeCardMultiple S₁ S₂ :=
      V.stageThreeCardMultiple_pos S₁ S₂ hne₁ hne₂
    have hmult : 0 < V.stageThreeMultiplicity S₁ S₂ x := by
      exact Nat.div_pos
        (Nat.le_of_dvd hmultiple (V.stageThreePairCard_dvd_multiple S₁ S₂ x)) hpair
    exact ⟨⟨x, ⟨⟨0, hmult⟩, ⟨p₁, p₂⟩⟩⟩⟩
  have hmono : ∀ T : Fin N → V.stageThreeCoins S₁ S₂,
      (∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
        7 * ε < V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2) →
      ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
        V.restrictedAcceptProb S₁ S₂ s.1 s.2.1 s.2.2 + ε <
          V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2 := by
    intro T hT
    obtain ⟨s, hs⟩ := hT
    refine ⟨s, ?_⟩
    have hW := hsound s.1 s.2.1 s.2.2
    linarith
  calc
    Probability.eventProb (fun T : Fin N → V.stageThreeCoins S₁ S₂ =>
        ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
          7 * ε < V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2) ≤
        Probability.eventProb (fun T : Fin N → V.stageThreeCoins S₁ S₂ =>
          ∃ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
            V.restrictedAcceptProb S₁ S₂ s.1 s.2.1 s.2.2 + ε <
              V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2) :=
      Probability.eventProb_mono hmono
    _ ≤ ∑ s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
        Probability.eventProb (fun T : Fin N → V.stageThreeCoins S₁ S₂ =>
          V.restrictedAcceptProb S₁ S₂ s.1 s.2.1 s.2.2 + ε <
            V.uniformizedStageThreeAcceptProb S₁ S₂ T s.1 s.2.1 s.2.2) :=
      Probability.eventProb_exists_le_sum _
    _ ≤ ∑ _s : (Q → A) × (Q₁ → A₁) × (Q₂ → A₂),
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) := by
      refine Finset.sum_le_sum fun s _hs => ?_
      exact V.eventProb_stageThreeAccept_gt_restricted_add_le S₁ S₂ hne₁ hne₂ hN
        s.1 s.2.1 s.2.2 hε
    _ = (((Fintype.card A ^ Fintype.card Q : ℕ) *
          (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
          (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      simp [Fintype.card_prod, Fintype.card_fun]
      ring

end StrategyUnion

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
