import PCP.GoldreichSudan.StageThree.Global

/-!
# Goldreich–Sudan §4.2.4 — the finite heterogeneous Stage-III verifier

The paper's `W_{S₁,S₂,T}` verifier has three different query alphabets and, in general, three
different answer alphabets. The homogeneous `PCP.BSVW03.ProverOneRound` interface, with one
question and one answer type, does not fit this finite construction. This file defines a
heterogeneous one-round interface `ThreeProverVerifier` and instantiates it with the indexed
Stage-III sample `T`.

This is a finite verifier construction only. The power-of-two encodings and the reduction belong
to the proof of Lemma 4.5.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ### A typed three-prover one-round verifier -/

/-- A three-prover one-round verifier with the separate query and answer types used by
Goldreich–Sudan's `V`, `V₁`, and `V₂` predicates. -/
structure ThreeProverVerifier (Stmt Rand Q Q₁ Q₂ A A₁ A₂ : Type*) [Fintype Rand] where
  /-- The three questions sent on a public random string. -/
  query : Stmt → Rand → Q × Q₁ × Q₂
  /-- The verifier's conjunction predicate on the three returned answers. -/
  accept : Stmt → Rand → A → A₁ → A₂ → Prop

namespace ThreeProverVerifier

variable {Stmt Rand Q Q₁ Q₂ A A₁ A₂ : Type*} [Fintype Rand]

/-- A deterministic strategy profile for the three typed provers. -/
abbrev Strategy := (Q → A) × (Q₁ → A₁) × (Q₂ → A₂)

/-- Acceptance of a fixed strategy on one public random string. -/
def accepts (W : ThreeProverVerifier Stmt Rand Q Q₁ Q₂ A A₁ A₂) (φ : Stmt)
    (s : Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂) (A := A) (A₁ := A₁) (A₂ := A₂)) (r : Rand) : Prop :=
  W.accept φ r (s.1 (W.query φ r).1) (s.2.1 (W.query φ r).2.1)
    (s.2.2 (W.query φ r).2.2)

/-- Acceptance probability of a fixed typed strategy. -/
def acceptanceProb (W : ThreeProverVerifier Stmt Rand Q Q₁ Q₂ A A₁ A₂) (φ : Stmt)
    (s : Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂) (A := A) (A₁ := A₁) (A₂ := A₂)) : ℝ :=
  Probability.eventProb (W.accepts φ s)

/-- Perfect completeness for a typed three-prover verifier. -/
def CompletenessOne (W : ThreeProverVerifier Stmt Rand Q Q₁ Q₂ A A₁ A₂)
    (Valid : Stmt → Prop) : Prop :=
  ∀ φ, Valid φ → ∃ s : Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂) (A := A) (A₁ := A₁) (A₂ := A₂),
    W.acceptanceProb φ s = 1

/-- Soundness at most `η` for a typed three-prover verifier. -/
def SoundnessAtMost (W : ThreeProverVerifier Stmt Rand Q Q₁ Q₂ A A₁ A₂) (η : ℝ)
    (Valid : Stmt → Prop) : Prop :=
  ∀ φ, ¬ Valid φ → ∀ s : Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
    (A := A) (A₁ := A₁) (A₂ := A₂), W.acceptanceProb φ s ≤ η

end ThreeProverVerifier

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

/-! ### The paper's finite `W_{S₁,S₂,T}` -/

/-- The finite Stage-III verifier `W_{S₁,S₂,T}` from GS §4.2.4.

The random string is the index `i : Fin N`; the indexed coin `T i` exposes the common question and
the two restricted coins.  The three query maps therefore return `q`, `q₁`, and `q₂` separately,
and acceptance is exactly `V₁ ∧ V₂` on those two coins. -/
def stageThreeVerifier (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂) :
    ThreeProverVerifier PUnit (Fin N) Q Q₁ Q₂ A A₁ A₂ where
  query := fun _ i =>
    let p := T i
    (p.1, V.q₁ p.2.2.1.val.2, V.q₂ p.2.2.2.val.2)
  accept := fun _ i a a₁ a₂ =>
    let p := T i
    V.V₁ p.2.2.1.val.2 a a₁ ∧ V.V₂ p.2.2.2.val.2 a a₂

/-- The acceptance probability of `stageThreeVerifier` on a strategy triple is, by definition,
`uniformizedStageThreeAcceptProb`. -/
theorem stageThreeVerifier_acceptanceProb_eq
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit (P, P₁, P₂) =
      V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂ := by
  rfl

/-- Perfect completeness of the finite `W_{S₁,S₂,T}` verifier. -/
theorem stageThreeVerifier_perfectCompleteness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    [Nonempty Q]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (hV : StructuralProperties V) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂) (hN : 0 < N)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit (P, P₁, P₂) = 1 := by
  rw [stageThreeVerifier_acceptanceProb_eq]
  exact V.uniformizedStageThreeAcceptProb_eq_one hV S₁ S₂ T hN P P₁ P₂ hacc

/-- The finite verifier's soundness predicate is exactly the all-strategy Stage-III bound. -/
theorem stageThreeVerifier_soundness_iff
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂) (η : ℝ) :
    (∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
        (A := A) (A₁ := A₁) (A₂ := A₂),
        (V.stageThreeVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ η) ↔
      ∀ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
        V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂ ≤ η := by
  constructor
  · intro h P P₁ P₂
    simpa [stageThreeVerifier_acceptanceProb_eq] using h (P, P₁, P₂)
  · intro h s
    rcases s with ⟨P, P₁, P₂⟩
    rw [stageThreeVerifier_acceptanceProb_eq]
    exact h P P₁ P₂

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
