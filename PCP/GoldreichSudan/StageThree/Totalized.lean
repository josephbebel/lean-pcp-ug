import PCP.GoldreichSudan.StageThree.Verifier

/-!
# Goldreich–Sudan §4.2.3–4.2.4 — the totalized Stage-III sample space

The finite sample space `stageThreeCoins` of `PCP.GoldreichSudan.StageThree.Uniformized` is a
uniform realization of the nested Stage-II distribution on a good outer sample. It is empty when
one restricted common-question fiber is empty. The paper's Stage-II verifier instead accepts on
such a fiber, and its perfect-completeness argument does not require a good outer sample.

This file adds the totalization that matches the paper: an empty pair fiber is represented by one
dummy outcome, whose acceptance predicate is `True`; nonempty fibers keep their original pair
type. Each totalized fiber therefore has cardinality at least `1`, so the replicated sample space
`stageThreeTotalCoins` is always nonempty, and on `stageThreeGood` samples it recovers the original
sample space and its nested average.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

section TotalizedSampler

variable [Nonempty Q]

/-- One common-question fiber of the totalized Stage-III sample space. A nonempty pair fiber is
unchanged; an empty fiber is represented by one dummy point. -/
def stageThreeTotalPair (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : Type _ := by
  classical
  exact if h : Nonempty (V.stageThreePair S₁ S₂ x) then V.stageThreePair S₁ S₂ x else PUnit

/-- The cardinality of a totalized common-question fiber. -/
def stageThreeTotalPairCard (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : ℕ := by
  classical
  exact if h : Nonempty (V.stageThreePair S₁ S₂ x) then
    Fintype.card (V.stageThreePair S₁ S₂ x)
  else 1

/-- A totalized fiber is finite. -/
noncomputable instance stageThreeTotalPair.instFintype
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    Fintype (V.stageThreeTotalPair S₁ S₂ x) := by
  classical
  dsimp [stageThreeTotalPair]
  split
  · infer_instance
  · infer_instance

theorem stageThreeTotalPair_card (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    Fintype.card (V.stageThreeTotalPair S₁ S₂ x) = V.stageThreeTotalPairCard S₁ S₂ x := by
  classical
  by_cases h : Nonempty (V.stageThreePair S₁ S₂ x)
  · have he : V.stageThreeTotalPair S₁ S₂ x ≃ V.stageThreePair S₁ S₂ x := by
      unfold stageThreeTotalPair
      split
      · exact Equiv.refl _
      · rename_i h'
        exact (h' h).elim
    rw [Fintype.card_congr he]
    unfold stageThreeTotalPairCard
    split
    · rfl
    · rename_i h'
      exact (h' h).elim
  · have he : V.stageThreeTotalPair S₁ S₂ x ≃ PUnit := by
      unfold stageThreeTotalPair
      split
      · rename_i h'
        exact (h h').elim
      · exact Equiv.refl _
    rw [Fintype.card_congr he]
    unfold stageThreeTotalPairCard
    split
    · rename_i h'
      exact (h h').elim
    · rfl

theorem stageThreeTotalPairCard_pos (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    0 < V.stageThreeTotalPairCard S₁ S₂ x := by
  classical
  by_cases h : Nonempty (V.stageThreePair S₁ S₂ x)
  · unfold stageThreeTotalPairCard
    split
    · exact Fintype.card_pos_iff.mpr h
    · rename_i h'
      exact (h' h).elim
  · unfold stageThreeTotalPairCard
    split
    · rename_i h'
      exact (h h').elim
    · norm_num

/-- The common replication cardinality after empty fibers have been totalized: the product over
common questions `x` of the totalized fiber cardinalities. -/
def stageThreeTotalCardMultiple (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) : ℕ :=
  ∏ x : Q, V.stageThreeTotalPairCard S₁ S₂ x

theorem stageThreeTotalPairCard_dvd_multiple
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    V.stageThreeTotalPairCard S₁ S₂ x ∣ V.stageThreeTotalCardMultiple S₁ S₂ := by
  classical
  exact Finset.dvd_prod_of_mem (fun y : Q => V.stageThreeTotalPairCard S₁ S₂ y)
    (Finset.mem_univ x)

theorem stageThreeTotalCardMultiple_pos
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) :
    0 < V.stageThreeTotalCardMultiple S₁ S₂ := by
  unfold stageThreeTotalCardMultiple
  exact Finset.prod_pos fun x _ => V.stageThreeTotalPairCard_pos S₁ S₂ x

/-- The number of copies attached to every totalized pair in one common-question fiber. -/
def stageThreeTotalMultiplicity (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : ℕ :=
  V.stageThreeTotalCardMultiple S₁ S₂ / V.stageThreeTotalPairCard S₁ S₂ x

/-- The totalized Stage-III sample space: a finite uniform realization of the nested Stage-II
distribution, in which every common question carries the same total mass and empty fibers are
replaced by a dummy point. -/
abbrev stageThreeTotalCoins (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) : Type _ :=
  Σ x : Q, Fin (V.stageThreeTotalMultiplicity S₁ S₂ x) ×
    V.stageThreeTotalPair S₁ S₂ x

theorem stageThreeTotalPair_card_fiber_eq_multiple
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    Fintype.card (Fin (V.stageThreeTotalMultiplicity S₁ S₂ x) ×
      V.stageThreeTotalPair S₁ S₂ x) = V.stageThreeTotalCardMultiple S₁ S₂ := by
  rw [Fintype.card_prod, Fintype.card_fin, V.stageThreeTotalPair_card]
  exact Nat.div_mul_cancel (V.stageThreeTotalPairCard_dvd_multiple S₁ S₂ x)

theorem stageThreeTotalCoins_card (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) :
    Fintype.card (V.stageThreeTotalCoins S₁ S₂) =
      Fintype.card Q * V.stageThreeTotalCardMultiple S₁ S₂ := by
  rw [Fintype.card_sigma]
  simp_rw [V.stageThreeTotalPair_card_fiber_eq_multiple S₁ S₂]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem stageThreeTotal_uniformized_avg_eq_nested_avg
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (f : ∀ x : Q, V.stageThreeTotalPair S₁ S₂ x → ℝ) :
    Probability.avg (fun p : V.stageThreeTotalCoins S₁ S₂ => f p.1 p.2.2) =
      Probability.avg (fun x : Q => Probability.avg (f x)) := by
  classical
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (V.stageThreeTotalCardMultiple S₁ S₂ : ℝ) ≠ 0 := by
    exact_mod_cast (V.stageThreeTotalCardMultiple_pos S₁ S₂).ne'
  have hpair : ∀ x : Q, (V.stageThreeTotalPairCard S₁ S₂ x : ℝ) ≠ 0 := by
    intro x
    exact_mod_cast (V.stageThreeTotalPairCard_pos S₁ S₂ x).ne'
  have hfiber (x : Q) :
      (∑ p : Fin (V.stageThreeTotalMultiplicity S₁ S₂ x) ×
        V.stageThreeTotalPair S₁ S₂ x, f x p.2) =
        (V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
          ∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hmul (x : Q) :
      (V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
          (V.stageThreeTotalPairCard S₁ S₂ x : ℝ) =
        (V.stageThreeTotalCardMultiple S₁ S₂ : ℝ) := by
    exact_mod_cast
      (Nat.div_mul_cancel (V.stageThreeTotalPairCard_dvd_multiple S₁ S₂ x))
  unfold Probability.avg
  rw [V.stageThreeTotalCoins_card, Fintype.sum_sigma]
  simp_rw [hfiber]
  rw [Nat.cast_mul]
  calc
    (∑ x : Q, (V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
        ∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) /
        ((Fintype.card Q : ℝ) * V.stageThreeTotalCardMultiple S₁ S₂) =
      ∑ x : Q,
        ((V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
          ∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) /
          ((Fintype.card Q : ℝ) * V.stageThreeTotalCardMultiple S₁ S₂) := by
      rw [← Finset.sum_div]
    _ = ∑ x : Q,
        (∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) /
          (V.stageThreeTotalPairCard S₁ S₂ x : ℝ) /
            (Fintype.card Q : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      field_simp [hQ, hL, hpair x]
      calc
        ((V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
            ∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) *
            (V.stageThreeTotalPairCard S₁ S₂ x : ℝ) =
          (∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) *
            ((V.stageThreeTotalMultiplicity S₁ S₂ x : ℝ) *
              (V.stageThreeTotalPairCard S₁ S₂ x : ℝ)) := by ring
        _ = (∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) *
            (V.stageThreeTotalCardMultiple S₁ S₂ : ℝ) := by rw [hmul x]
    _ = (∑ x : Q,
        (∑ p : V.stageThreeTotalPair S₁ S₂ x, f x p) /
          (Fintype.card (V.stageThreeTotalPair S₁ S₂ x) : ℝ)) /
        (Fintype.card Q : ℝ) := by
      rw [← Finset.sum_div]
      apply congrArg (fun z : ℝ => z / (Fintype.card Q : ℝ))
      apply Finset.sum_congr rfl
      intro x hx
      rw [V.stageThreeTotalPair_card]

/-- A totalized fiber over a nonempty pair fiber is the original pair fiber. -/
def stageThreeTotalPairEquiv
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (h : Nonempty (V.stageThreePair S₁ S₂ x)) :
    V.stageThreeTotalPair S₁ S₂ x ≃ V.stageThreePair S₁ S₂ x := by
  classical
  unfold stageThreeTotalPair
  split
  · exact Equiv.refl _
  · rename_i h'
    exact (h' h).elim

/-- A totalized fiber over an empty pair fiber is the one-point type. -/
def stageThreeTotalPairEquivEmpty
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (h : ¬ Nonempty (V.stageThreePair S₁ S₂ x)) :
    V.stageThreeTotalPair S₁ S₂ x ≃ PUnit := by
  classical
  unfold stageThreeTotalPair
  split
  · rename_i h'
    exact (h h').elim
  · exact Equiv.refl _

/-! ### A total evaluation map for the typed verifier -/

/-- Extract the original Stage-III pair from a totalized pair when the original fiber is
nonempty.  The `none` case is the dummy fiber, whose verifier predicate is `True`. -/
def stageThreeTotalPairAsOld
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (p : V.stageThreeTotalPair S₁ S₂ x) : Option (V.stageThreePair S₁ S₂ x) := by
  classical
  exact if h : Nonempty (V.stageThreePair S₁ S₂ x) then
    some (V.stageThreeTotalPairEquiv S₁ S₂ x h p)
  else none

theorem stageThreeTotalPairAsOld_eq_some
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (p : V.stageThreeTotalPair S₁ S₂ x)
    (h : Nonempty (V.stageThreePair S₁ S₂ x)) :
    V.stageThreeTotalPairAsOld S₁ S₂ x p =
      some (V.stageThreeTotalPairEquiv S₁ S₂ x h p) := by
  unfold stageThreeTotalPairAsOld
  simp only [dite_eq_left h]

theorem stageThreeTotalPairAsOld_eq_none
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (p : V.stageThreeTotalPair S₁ S₂ x)
    (h : ¬ Nonempty (V.stageThreePair S₁ S₂ x)) :
    V.stageThreeTotalPairAsOld S₁ S₂ x p = none := by
  unfold stageThreeTotalPairAsOld
  simp only [dite_eq_right h]

/-- Acceptance of a strategy triple at one point of a totalized fiber: the Stage-III predicate
`V₁ ∧ V₂` on a nonempty fiber, and `True` at the dummy point of an empty fiber. -/
def stageThreeTotalAcceptAt
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (p : V.stageThreeTotalPair S₁ S₂ x) : Prop := by
  classical
  by_cases h : Nonempty (V.stageThreePair S₁ S₂ x)
  · exact V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂
      (V.stageThreeTotalPairEquiv S₁ S₂ x h p)
  · exact True

/-- Acceptance of a strategy triple at one point of the totalized sample space. -/
def stageThreeTotalAccept
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (p : V.stageThreeTotalCoins S₁ S₂) : Prop :=
  V.stageThreeTotalAcceptAt S₁ S₂ p.1 P P₁ P₂ p.2.2

/-- The acceptance probability of `W_{S₁,S₂,T}` on the totalized sample space: the fraction of
indices `i` at which `T i` is accepted. -/
def stageThreeTotalAcceptProb
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ N : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeTotalCoins S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ :=
  Probability.avg fun i : Fin N =>
    Probability.propIndicator (V.stageThreeTotalAccept S₁ S₂ P P₁ P₂ (T i))

/-- The typed Stage-III verifier on the totalized sample space. A nonempty pair fiber exposes its
two restricted questions; an empty fiber uses fixed dummy questions because its acceptance
predicate is `True` and therefore ignores both answers. -/
def stageThreeTotalVerifier
    [Nonempty Q₁] [Nonempty Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeTotalCoins S₁ S₂) :
    ThreeProverVerifier PUnit (Fin N) Q Q₁ Q₂ A A₁ A₂ where
  query := fun _ i =>
    by
      classical
      let p := T i
      exact match V.stageThreeTotalPairAsOld S₁ S₂ p.1 p.2.2 with
      | some p' => (p.1, V.q₁ p'.1.val.2, V.q₂ p'.2.val.2)
      | none => (p.1, Classical.choice (inferInstance : Nonempty Q₁),
          Classical.choice (inferInstance : Nonempty Q₂))
  accept := fun _ i a a₁ a₂ =>
    by
      classical
      let p := T i
      exact match V.stageThreeTotalPairAsOld S₁ S₂ p.1 p.2.2 with
      | some p' => V.V₁ p'.1.val.2 a a₁ ∧ V.V₂ p'.2.val.2 a a₂
      | none => True

theorem stageThreeTotalVerifier_acceptanceProb_eq
    [Nonempty Q₁] [Nonempty Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeTotalCoins S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit (P, P₁, P₂) =
      V.stageThreeTotalAcceptProb S₁ S₂ T P P₁ P₂ := by
  unfold ThreeProverVerifier.acceptanceProb stageThreeTotalAcceptProb Probability.eventProb
  apply congrArg Probability.avg
  funext i
  classical
  by_cases h : Nonempty (V.stageThreePair S₁ S₂ (T i).1)
  · have hopt := V.stageThreeTotalPairAsOld_eq_some S₁ S₂ (T i).1 (T i).2.2 h
    simp only [Probability.propIndicator, ThreeProverVerifier.accepts,
      stageThreeTotalVerifier, stageThreeTotalAccept, stageThreeTotalAcceptAt,
      stageThreeAcceptAt, hopt, dite_eq_left h]
  · have hnone := V.stageThreeTotalPairAsOld_eq_none S₁ S₂ (T i).1 (T i).2.2 h
    simp only [Probability.propIndicator, ThreeProverVerifier.accepts,
      stageThreeTotalVerifier, stageThreeTotalAccept, stageThreeTotalAcceptAt,
      hnone, dite_eq_right h]

/-- The totalized restricted acceptance probability: the uniform average over common questions
`x` of the product of the two conditional acceptance probabilities, with value `1` at questions
whose pair fiber is empty. -/
def stageThreeTotalRestrictedAcceptProb
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ := by
  classical
  exact Probability.avg fun x : Q =>
    if Nonempty (V.stageThreePair S₁ S₂ x) then
      condProbAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
        condProbAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))
    else 1

theorem stageThreeTotalBaseAcceptProb_eq_totalRestrictedAcceptProb
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    Probability.avg (fun p : V.stageThreeTotalCoins S₁ S₂ =>
      Probability.propIndicator (V.stageThreeTotalAccept S₁ S₂ P P₁ P₂ p)) =
      V.stageThreeTotalRestrictedAcceptProb S₁ S₂ P P₁ P₂ := by
  calc
    _ = Probability.avg (fun x : Q => Probability.avg (fun p : V.stageThreeTotalPair S₁ S₂ x =>
        Probability.propIndicator (V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p))) := by
      exact V.stageThreeTotal_uniformized_avg_eq_nested_avg S₁ S₂
        (fun x p => Probability.propIndicator (V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p))
    _ = Probability.avg (fun x : Q =>
        Probability.eventProb (fun p : V.stageThreeTotalPair S₁ S₂ x =>
          V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p)) := by
      apply congrArg Probability.avg
      funext x
      rfl
    _ = V.stageThreeTotalRestrictedAcceptProb S₁ S₂ P P₁ P₂ := by
      unfold stageThreeTotalRestrictedAcceptProb
      apply congrArg Probability.avg
      funext x
      classical
      by_cases h : Nonempty (V.stageThreePair S₁ S₂ x)
      · have hevent := Probability.eventProb_equiv
          (V.stageThreeTotalPairEquiv S₁ S₂ x h)
          (fun p : V.stageThreeTotalPair S₁ S₂ x =>
            V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p)
          (fun p : V.stageThreePair S₁ S₂ x =>
            V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂ p)
          (fun p => by
            unfold stageThreeTotalAcceptAt
            split
            · rename_i h'
              cases Subsingleton.elim h' h
              rfl
            · rename_i h'
              exact (h' h).elim)
        rw [hevent]
        simp only [ite_eq_left h]
        simpa [stageThreeAcceptAt, condProbAt] using
          (eventProb_and_prod_eq_mul
            (fun p : taggedCoinsAt V.q V.q₁ S₁ x =>
              V.V₁ p.val.2 (P x) (P₁ (V.q₁ p.val.2)))
            (fun p : taggedCoinsAt V.q V.q₂ S₂ x =>
              V.V₂ p.val.2 (P x) (P₂ (V.q₂ p.val.2))))
      · letI : Nonempty (V.stageThreeTotalPair S₁ S₂ x) := by
          apply Fintype.card_pos_iff.mp
          rw [V.stageThreeTotalPair_card]
          unfold stageThreeTotalPairCard
          split
          · rename_i h'
            exact (h h').elim
          · norm_num
        have htrue : ∀ p : V.stageThreeTotalPair S₁ S₂ x,
            V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p := by
          intro p
          simp [stageThreeTotalAcceptAt, h]
        have hconst :
            Probability.eventProb (fun p : V.stageThreeTotalPair S₁ S₂ x =>
              V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p) =
              Probability.eventProb (fun _ : V.stageThreeTotalPair S₁ S₂ x => True) := by
          apply congrArg (fun E : V.stageThreeTotalPair S₁ S₂ x → Prop => Probability.eventProb E)
          funext p
          apply propext
          exact ⟨fun _ => trivial, fun _ => htrue p⟩
        rw [hconst, Probability.eventProb_const]
        simp only [ite_eq_right h]
        simp [Probability.propIndicator]

/-! ### Agreement with the original sample space on good samples -/

/-- On samples whose two restricted fibers are nonempty at every common question, the
totalized sample space has the same uniformized average as the original Stage-III sample space.
The equivalence is applied only inside the fiber average, so the outer question average and the
paper's conditioning order are preserved. -/
theorem stageThreeTotal_uniformized_avg_eq_stageThree_uniformized_avg_of_nonempty
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (f : ∀ x : Q, V.stageThreePair S₁ S₂ x → ℝ) :
    Probability.avg (fun p : V.stageThreeTotalCoins S₁ S₂ =>
      f p.1 (V.stageThreeTotalPairEquiv S₁ S₂ p.1 (by
        obtain ⟨p₁⟩ := hne₁ p.1
        obtain ⟨p₂⟩ := hne₂ p.1
        exact ⟨p₁, p₂⟩) p.2.2)) =
      Probability.avg (fun p : V.stageThreeCoins S₁ S₂ => f p.1 p.2.2) := by
  have hpair : ∀ x : Q, Nonempty (V.stageThreePair S₁ S₂ x) := by
    intro x
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    exact ⟨p₁, p₂⟩
  let e : ∀ x : Q, V.stageThreeTotalPair S₁ S₂ x ≃ V.stageThreePair S₁ S₂ x :=
    fun x => V.stageThreeTotalPairEquiv S₁ S₂ x (hpair x)
  calc
    _ = Probability.avg (fun x : Q => Probability.avg (fun p : V.stageThreeTotalPair S₁ S₂ x =>
        f x (e x p))) := by
      exact V.stageThreeTotal_uniformized_avg_eq_nested_avg S₁ S₂
        (fun x p => f x (e x p))
    _ = Probability.avg (fun x : Q => Probability.avg (f x)) := by
      apply congrArg Probability.avg
      funext x
      unfold Probability.avg
      rw [(e x).sum_comp, Fintype.card_congr (e x)]
    _ = Probability.avg (fun p : V.stageThreeCoins S₁ S₂ => f p.1 p.2.2) := by
      symm
      exact V.stageThree_uniformized_avg_eq_nested_avg S₁ S₂ hne₁ hne₂ f

/-! ### Transport of a good sample into the totalized sample space -/

theorem stageThreeTotalCardMultiple_eq_stageThreeCardMultiple_of_nonempty
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) :
    V.stageThreeTotalCardMultiple S₁ S₂ = V.stageThreeCardMultiple S₁ S₂ := by
  unfold stageThreeTotalCardMultiple stageThreeCardMultiple
  apply Finset.prod_congr rfl
  intro x hx
  have hpair : Nonempty (V.stageThreePair S₁ S₂ x) := by
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    exact ⟨p₁, p₂⟩
  unfold stageThreeTotalPairCard
  simp only [dite_eq_left hpair]
  rfl

theorem stageThreeTotalMultiplicity_eq_stageThreeMultiplicity_of_nonempty
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) (x : Q) :
    V.stageThreeTotalMultiplicity S₁ S₂ x = V.stageThreeMultiplicity S₁ S₂ x := by
  have hpair : Nonempty (V.stageThreePair S₁ S₂ x) := by
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    exact ⟨p₁, p₂⟩
  have hmultiple := V.stageThreeTotalCardMultiple_eq_stageThreeCardMultiple_of_nonempty
    S₁ S₂ hne₁ hne₂
  unfold stageThreeTotalMultiplicity stageThreeMultiplicity
  rw [hmultiple]
  unfold stageThreeTotalPairCard stageThreePairCard
  simp only [dite_eq_left hpair]

/-- The map from the original Stage-III sample space into the totalized one, defined when both
restricted fibers are nonempty at every common question. -/
def stageThreeTotalCoinOfOld
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (p : V.stageThreeCoins S₁ S₂) : V.stageThreeTotalCoins S₁ S₂ := by
  let hpair : ∀ x : Q, Nonempty (V.stageThreePair S₁ S₂ x) := fun x => by
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    exact ⟨p₁, p₂⟩
  let hmult : ∀ x : Q,
      V.stageThreeTotalMultiplicity S₁ S₂ x =
        V.stageThreeMultiplicity S₁ S₂ x := fun x =>
    V.stageThreeTotalMultiplicity_eq_stageThreeMultiplicity_of_nonempty
      S₁ S₂ hne₁ hne₂ x
  exact ⟨p.1, ⟨Fin.cast (hmult p.1).symm p.2.1,
    (V.stageThreeTotalPairEquiv S₁ S₂ p.1 (hpair p.1)).symm p.2.2⟩⟩

theorem stageThreeTotalCoinOfOld_accept_iff
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (p : V.stageThreeCoins S₁ S₂) :
    V.stageThreeTotalAccept S₁ S₂ P P₁ P₂
        (V.stageThreeTotalCoinOfOld S₁ S₂ hne₁ hne₂ p) ↔
      V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ p := by
  let hpair : ∀ x : Q, Nonempty (V.stageThreePair S₁ S₂ x) := fun x => by
    obtain ⟨p₁⟩ := hne₁ x
    obtain ⟨p₂⟩ := hne₂ x
    exact ⟨p₁, p₂⟩
  unfold stageThreeTotalAccept uniformizedStageThreeAccept
  unfold stageThreeTotalCoinOfOld
  unfold stageThreeTotalAcceptAt
  split
  · rename_i h
    cases Subsingleton.elim h (hpair p.1)
    simp [stageThreeAcceptAt]
  · rename_i h
    exact (h (hpair p.1)).elim

theorem stageThreeTotalAcceptProb_of_old
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (T : Fin N → V.stageThreeCoins S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    V.stageThreeTotalAcceptProb S₁ S₂
        (fun i => V.stageThreeTotalCoinOfOld S₁ S₂ hne₁ hne₂ (T i)) P P₁ P₂ =
      V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂ := by
  unfold stageThreeTotalAcceptProb uniformizedStageThreeAcceptProb
  apply congrArg Probability.avg
  funext i
  apply congrArg Probability.propIndicator
  apply propext
  exact V.stageThreeTotalCoinOfOld_accept_iff S₁ S₂ hne₁ hne₂ P P₁ P₂ (T i)

/-! ### Perfect completeness for the totalized sampler -/

/-- The totalized Stage-III sampler preserves perfect completeness even when a restricted pair
fiber is empty: its dummy outcome is accepted by the paper's empty-fiber convention. -/
theorem stageThreeTotalAcceptProb_eq_one
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (hV : StructuralProperties V) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeTotalCoins S₁ S₂) (hN : 0 < N)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    V.stageThreeTotalAcceptProb S₁ S₂ T P P₁ P₂ = 1 := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpt : ∀ i : Fin N, V.stageThreeTotalAccept S₁ S₂ P P₁ P₂ (T i) := by
    intro i
    let x : Q := (T i).1
    let p : V.stageThreeTotalPair S₁ S₂ x := (T i).2.2
    classical
    by_cases h : Nonempty (V.stageThreePair S₁ S₂ x)
    · let p' : V.stageThreePair S₁ S₂ x := V.stageThreeTotalPairEquiv S₁ S₂ x h p
      have hq₁ : V.q p'.1.val.2 = x := p'.1.property.1
      have hq₂ : V.q p'.2.val.2 = x := p'.2.property.1
      have h₁ := ((hV.decomposes p'.1.val.2
          (P (V.q p'.1.val.2))
          (P₁ (V.q₁ p'.1.val.2))
          (P₂ (V.q₂ p'.1.val.2))).mp
          (hacc p'.1.val.2)).1
      have h₂ := ((hV.decomposes p'.2.val.2
          (P (V.q p'.2.val.2))
          (P₁ (V.q₁ p'.2.val.2))
          (P₂ (V.q₂ p'.2.val.2))).mp
          (hacc p'.2.val.2)).2
      rw [hq₁] at h₁
      rw [hq₂] at h₂
      change V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p
      unfold stageThreeTotalAcceptAt
      split
      · rename_i h'
        cases Subsingleton.elim h' h
        change V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂ p'
        exact ⟨h₁, h₂⟩
      · rename_i h'
        exact (h' h).elim
    · change V.stageThreeTotalAcceptAt S₁ S₂ x P P₁ P₂ p
      simp [stageThreeTotalAcceptAt, h]
  unfold stageThreeTotalAcceptProb
  simp [hpt, Nat.ne_of_gt hN, Probability.propIndicator, Probability.avg, Finset.sum_const,
    nsmul_eq_mul]

/-- Perfect completeness of the typed totalized Stage-III verifier. -/
theorem stageThreeTotalVerifier_perfectCompleteness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    [Nonempty Q₁] [Nonempty Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (hV : StructuralProperties V) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeTotalCoins S₁ S₂) (hN : 0 < N)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit (P, P₁, P₂) = 1 := by
  rw [stageThreeTotalVerifier_acceptanceProb_eq]
  exact V.stageThreeTotalAcceptProb_eq_one hV S₁ S₂ T hN P P₁ P₂ hacc

/-! ### The totalized finite NO verifier -/

/-- The finite Lemma-4.12 witness can be transported from the original sample space to the
totalized one without changing any strategy's acceptance probability. -/
theorem exists_stageThreeTotalVerifier_soundness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    [Nonempty Q₁] [Nonempty Q₂]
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
      (T : Fin N → V.stageThreeTotalCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ 7 * ε := by
  classical
  obtain ⟨S₁, S₂, T, hgood, hbound⟩ :=
    exists_stageThreeGoodSample (V := V) hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail
  refine ⟨S₁, S₂,
    (fun i => V.stageThreeTotalCoinOfOld S₁ S₂ hgood.1 hgood.2.1 (T i)), hgood, ?_⟩
  intro s
  rcases s with ⟨P, P₁, P₂⟩
  rw [stageThreeTotalVerifier_acceptanceProb_eq]
  rw [stageThreeTotalAcceptProb_of_old]
  exact hbound P P₁ P₂

/-- The totalized finite verifier simultaneously carries the perfect-completeness YES
strategy and the good-sample NO bound. -/
theorem exists_stageThreeTotalVerifier_completeness_soundness
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    [Nonempty Q₁] [Nonempty Q₂]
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
      (T : Fin N → V.stageThreeTotalCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        (∃ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s = 1) ∧
        ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ 7 * ε := by
  obtain ⟨S₁, S₂, T, hgood, hsound⟩ :=
    V.exists_stageThreeTotalVerifier_soundness hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail
  obtain ⟨P, P₁, P₂, hacc⟩ := hcomplete
  have hperfect := V.stageThreeTotalVerifier_perfectCompleteness hV.toStructuralProperties
    S₁ S₂ T hN P P₁ P₂ hacc
  refine ⟨S₁, S₂, T, hgood, ⟨(P, P₁, P₂), hperfect⟩, hsound⟩

/-! ### The final soundness inequality for Lemma 4.5 -/

/-- The totalized finite witness has soundness at most any requested target `εtarget ≥ 7ε`.

This is the final numerical step in the paper's use of Lemma 4.12 inside Lemma 4.5. The parameter
`ε` here is the one attached to `V.Properties ε`; a caller (such as the Lemma A.3 instantiation)
may therefore instantiate it with `C * α` and discharge `hendpoint` by `7 * C * α ≤ εtarget`. -/
theorem exists_stageThreeTotalVerifier_completeness_soundness_le
    [Fintype A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Nonempty Ω]
    [Nonempty Q₁] [Nonempty Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε εtarget : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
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
      ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r)))
    (hendpoint : 7 * ε ≤ εtarget) :
    ∃ (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
      (T : Fin N → V.stageThreeTotalCoins S₁ S₂),
      stageThreeGood (ε := ε) V (S₁, S₂) ∧
        (∃ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s = 1) ∧
        ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
          (A := A) (A₁ := A₁) (A₂ := A₂),
          (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ εtarget := by
  obtain ⟨S₁, S₂, T, hgood, hcomplete', hsound⟩ :=
    V.exists_stageThreeTotalVerifier_completeness_soundness hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail hcomplete
  refine ⟨S₁, S₂, T, hgood, hcomplete', ?_⟩
  intro s
  exact (hsound s).trans hendpoint

/-- Choose finite sample sizes from the exponential tails and then build the totalized typed
Lemma-4.5 witness. The theorem is finite: it does not assert the paper's asymptotic
sample-size or polynomial-time reduction bounds. -/
theorem exists_stageThreeTotalVerifier_completeness_soundness_le_of_some_tail_sizes
    [Fintype A] [Nonempty A] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    [Nonempty Ω] [Nonempty Q₁] [Nonempty Q₂]
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {ε εtarget : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hV : V.Properties ε)
    (hcomplete : ∃ (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂),
      ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r)))
    (hendpoint : 7 * ε ≤ εtarget) :
    ∃ (N₁ N₂ N : ℕ),
      0 < N₁ ∧ 0 < N₂ ∧ 0 < N ∧
        ∃ (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
          (T : Fin N → V.stageThreeTotalCoins S₁ S₂),
          stageThreeGood (ε := ε) V (S₁, S₂) ∧
            (∃ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
              (A := A) (A₁ := A₁) (A₂ := A₂),
              (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s = 1) ∧
            ∀ s : ThreeProverVerifier.Strategy (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂)
              (A := A) (A₁ := A₁) (A₂ := A₂),
              (V.stageThreeTotalVerifier S₁ S₂ T).acceptanceProb PUnit.unit s ≤ εtarget := by
  obtain ⟨N₁, N₂, N, hN₁, hN₂, hN, hstat₁, hstat₂, hBE3tail, hBE4tail, hTtail⟩ :=
    exists_stageThreeTailSizes (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂) (A := A) (A₁ := A₁)
      (A₂ := A₂) hε
  obtain ⟨S₁, S₂, T, hgood, hcomplete', hsound⟩ :=
    V.exists_stageThreeTotalVerifier_completeness_soundness_le hε hε1 hV hN₁ hN₂ hN
      hstat₁ hstat₂ hBE3tail hBE4tail hTtail hcomplete hendpoint
  exact ⟨N₁, N₂, N, hN₁, hN₂, hN, S₁, S₂, T, hgood, hcomplete', hsound⟩

end TotalizedSampler

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
