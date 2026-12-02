import PCP.GoldreichSudan.StageThree.Verifier

/-!
# Goldreich–Sudan §4.2.4: the finite Stage-III verifier

From the finite sample of Lemma 4.12 (`exists_stageThreeGoodSample`) this file obtains the
heterogeneous three-prover verifier `W_{S₁,S₂,T}` itself, with the dependent coin type `T`, and
proves its soundness bound `7ε` and its perfect completeness. The transfer uses the equivalence of
acceptance probabilities `stageThreeVerifier_soundness_iff`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

section FiniteStageThreeAssembly

variable [Nonempty Q]

/-- Soundness of Stage III (Lemma 4.12 of Goldreich–Sudan): for sample sizes `N₁, N₂, N` satisfying
the displayed tail bounds there are samples `S₁, S₂, T` that are good and for which every strategy
is accepted by `W_{S₁,S₂,T}` with probability at most `7ε`. -/
theorem exists_stageThreeVerifier_soundness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε) {N₁ N₂ N : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : 0 < N)
    (hstat₁ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20)
    (hstat₂ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20)
    (hBE3tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) ≤ 1 / 20)
    (hBE4tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) ≤ 1 / 20)
    (hTtail : (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) ≤ 2 / 15) :
    ∃ (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
      (T : Fin N → V.stageThreeCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ 7 * ε := by
  obtain ⟨S₁, S₂, T, hgood, hbound⟩ :=
    exists_stageThreeGoodSample (V := V) hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail
  refine ⟨S₁, S₂, T, hgood, ?_⟩
  exact (stageThreeVerifier_soundness_iff V S₁ S₂ T (7 * ε)).2 hbound

/-- The finite verifier `W_{S₁,S₂,T}` of `exists_stageThreeVerifier_soundness` also has perfect
completeness when the original verifier has a strategy accepted on every random string. -/
theorem exists_stageThreeVerifier_completeness_soundness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε) {N₁ N₂ N : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN : 0 < N)
    (hstat₁ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₁ : ℝ))) ≤ 1 / 20)
    (hstat₂ : 2 * (Fintype.card Q : ℝ) *
        Real.exp (-((ε ^ (2 : ℕ) / 4) * (1 / (Fintype.card Q : ℝ)) * (N₂ : ℝ))) ≤ 1 / 20)
    (hBE3tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₁ : ℝ))) ≤ 1 / 20)
    (hBE4tail : ((Fintype.card A ^ Fintype.card Q : ℕ) : ℝ) *
        Real.exp (-((1 / 10) * (ε / 2) * (N₂ : ℝ))) ≤ 1 / 20)
    (hTtail : (((Fintype.card A ^ Fintype.card Q : ℕ) *
        (Fintype.card A₁ ^ Fintype.card Q₁ : ℕ) *
        (Fintype.card A₂ ^ Fintype.card Q₂ : ℕ) : ℕ) : ℝ) *
        Real.exp (-(2 * ε ^ (2 : ℕ) * (N : ℝ))) ≤ 2 / 15)
    (hcomplete : ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    ∃ (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
      (T : Fin N → V.stageThreeCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        (∃ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit s = 1) ∧
        ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ 7 * ε := by
  obtain ⟨S₁, S₂, T, hgood, hsound⟩ :=
    exists_stageThreeVerifier_soundness (V := V) hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail
  obtain ⟨P, P₁, P₂, hacc⟩ := hcomplete
  have hperfect := stageThreeVerifier_perfectCompleteness V hV.toStructuralProperties
    S₁ S₂ T hN P P₁ P₂ hacc
  refine ⟨S₁, S₂, T, hgood, ⟨(P, P₁, P₂), hperfect⟩, hsound⟩

end FiniteStageThreeAssembly

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
