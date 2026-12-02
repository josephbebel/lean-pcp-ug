import PCP.GoldreichSudan.StageTwo

/-!
# Goldreich–Sudan §4.2.4 — the finite Stage-III sampler

This file sets up Stage III (GS §4.2.4) and Lemma 4.12. The paper's Stage-III random string is
sampled by first choosing the common question `q` uniformly and then choosing the two restricted
coins independently and uniformly in their `q`-fibers. A plain subtype of pairs is not uniform
for this distribution when the restricted fibers have different sizes.

The definitions below give an explicit finite uniform realization of that conditional sampler.
For each `q`, the pair fiber is replicated up to a common product cardinality. The resulting finite
type `stageThreeCoins` is sampled uniformly, and its induced pair distribution is exactly the
paper's nested distribution (`stageThree_uniformized_avg_eq_nested_avg`). This replaces the
paper's remark that the distribution can be sampled efficiently; no sampleability or mean
identity is assumed as a hypothesis.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

namespace AbstractedVerifier

variable {Q Q₁ Q₂ A A₁ A₂ Ω : Type*} [Fintype Ω] [Fintype Q] [Fintype Q₁] [Fintype Q₂]
  [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

section UniformizedSampler

variable [Nonempty Q]

/-! ### The common-cardinality realization of the Stage-III sample space -/

/-- The two restricted coins chosen after fixing the common question `x`. -/
abbrev stageThreePair (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : Type _ :=
  taggedCoinsAt V.q V.q₁ S₁ x × taggedCoinsAt V.q V.q₂ S₂ x

/-- The cardinality of one restricted pair fiber. -/
def stageThreePairCard (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : ℕ :=
  Fintype.card (V.stageThreePair S₁ S₂ x)

/-- The common replication cardinality used to make every `q`-fiber equally large. -/
def stageThreeCardMultiple (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) : ℕ :=
  ∏ x : Q, V.stageThreePairCard S₁ S₂ x

/-- The number of copies attached to each pair in the `x`-fiber. -/
def stageThreeMultiplicity (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) : ℕ :=
  V.stageThreeCardMultiple S₁ S₂ / V.stageThreePairCard S₁ S₂ x

/-- The uniformized Stage-III sample space: pairs in the `x`-fiber, each replicated
`stageThreeMultiplicity` times, so that every common question carries the same total mass. -/
abbrev stageThreeCoins (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) : Type _ :=
  Σ x : Q, Fin (V.stageThreeMultiplicity S₁ S₂ x) × V.stageThreePair S₁ S₂ x

theorem stageThreePairCard_eq (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    V.stageThreePairCard S₁ S₂ x =
      Fintype.card (taggedCoinsAt V.q V.q₁ S₁ x) *
        Fintype.card (taggedCoinsAt V.q V.q₂ S₂ x) := by
  simp [stageThreePairCard, stageThreePair, Fintype.card_prod]

theorem stageThreePairCard_dvd_multiple (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    V.stageThreePairCard S₁ S₂ x ∣ V.stageThreeCardMultiple S₁ S₂ := by
  classical
  exact Finset.dvd_prod_of_mem (fun y : Q => V.stageThreePairCard S₁ S₂ y)
    (Finset.mem_univ x)

theorem stageThreePair_card_fiber_eq_multiple
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q) :
    Fintype.card (Fin (V.stageThreeMultiplicity S₁ S₂ x) × V.stageThreePair S₁ S₂ x) =
      V.stageThreeCardMultiple S₁ S₂ := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.div_mul_cancel (V.stageThreePairCard_dvd_multiple S₁ S₂ x)

theorem stageThreeCoins_card (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) :
    Fintype.card (V.stageThreeCoins S₁ S₂) =
      Fintype.card Q * V.stageThreeCardMultiple S₁ S₂ := by
  rw [Fintype.card_sigma]
  simp_rw [V.stageThreePair_card_fiber_eq_multiple S₁ S₂]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem stageThreePairCard_pos
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) (x : Q) :
    0 < V.stageThreePairCard S₁ S₂ x := by
  rw [V.stageThreePairCard_eq S₁ S₂ x]
  exact Nat.mul_pos (Fintype.card_pos_iff.mpr (hne₁ x)) (Fintype.card_pos_iff.mpr (hne₂ x))

theorem stageThreeCardMultiple_pos
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x)) :
    0 < V.stageThreeCardMultiple S₁ S₂ := by
  unfold stageThreeCardMultiple
  exact Finset.prod_pos fun x _ => V.stageThreePairCard_pos S₁ S₂ hne₁ hne₂ x

/-! ### The Stage-III acceptance predicate -/

/-- Acceptance of a restricted pair after the common question `x` has been exposed. -/
def stageThreeAcceptAt (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂) (x : Q)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (p : V.stageThreePair S₁ S₂ x) : Prop :=
  V.V₁ p.1.val.2 (P x) (P₁ (V.q₁ p.1.val.2)) ∧
    V.V₂ p.2.val.2 (P x) (P₂ (V.q₂ p.2.val.2))

/-- The same predicate on the uniformized Stage-III coin type. -/
def uniformizedStageThreeAccept (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (p : V.stageThreeCoins S₁ S₂) : Prop :=
  V.stageThreeAcceptAt S₁ S₂ p.1 P P₁ P₂ p.2.2

/-- The acceptance average of a fixed indexed `T` (GS §4.2.4). -/
def uniformizedStageThreeAcceptProb (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    {N₁ N₂ N : ℕ} (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) : ℝ :=
  Probability.avg fun i : Fin N => Probability.propIndicator (V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ (T i))

/-! ### Conditional independence and the exact one-sample mean -/

/-- Product finite randomness factors for independent conjunctions. -/
theorem eventProb_and_prod_eq_mul {α β : Type*} [Fintype α] [Fintype β]
    (E : α → Prop) (F : β → Prop) :
    Probability.eventProb (fun p : α × β => E p.1 ∧ F p.2) =
      Probability.eventProb E * Probability.eventProb F := by
  rw [Probability.eventProb_prod_eq_avg_right]
  have hfiber : ∀ a : α,
      Probability.eventProb (fun b : β => E a ∧ F b) =
        Probability.propIndicator (E a) * Probability.eventProb F := by
    intro a
    by_cases hE : E a
    · simp [hE, Probability.propIndicator]
    · simp [hE, Probability.propIndicator]
  rw [funext hfiber]
  calc
    Probability.avg (fun x : α => Probability.propIndicator (E x) * Probability.eventProb F) =
        Probability.avg (fun x : α => Probability.eventProb F * Probability.propIndicator (E x)) := by
      apply congrArg Probability.avg
      funext x
      ring
    _ = Probability.eventProb F * Probability.avg (fun x : α => Probability.propIndicator (E x)) :=
      Probability.avg_mul_left _ _
    _ = Probability.eventProb E * Probability.eventProb F := by
      have hEavg : Probability.avg (fun x : α => Probability.propIndicator (E x)) = Probability.eventProb E := by
        unfold Probability.eventProb Probability.propIndicator
        rfl
      rw [hEavg]
      ring

/-- When all restricted fibers are nonempty, the uniform average over `stageThreeCoins` equals
the nested average: uniform over the common question `x`, then uniform over the `x`-pair fiber. -/
theorem stageThree_uniformized_avg_eq_nested_avg
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (f : ∀ x : Q, V.stageThreePair S₁ S₂ x → ℝ) :
    Probability.avg (fun p : V.stageThreeCoins S₁ S₂ => f p.1 p.2.2) =
      Probability.avg (fun x : Q => Probability.avg (f x)) := by
  classical
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (V.stageThreeCardMultiple S₁ S₂ : ℝ) ≠ 0 := by
    exact_mod_cast (V.stageThreeCardMultiple_pos S₁ S₂ hne₁ hne₂).ne'
  have hpair : ∀ x : Q, (V.stageThreePairCard S₁ S₂ x : ℝ) ≠ 0 := by
    intro x
    exact_mod_cast (V.stageThreePairCard_pos S₁ S₂ hne₁ hne₂ x).ne'
  have hfiber (x : Q) :
      (∑ p : Fin (V.stageThreeMultiplicity S₁ S₂ x) × V.stageThreePair S₁ S₂ x,
        f x p.2) =
        (V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
          ∑ p : V.stageThreePair S₁ S₂ x, f x p := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hmul (x : Q) :
      (V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
          (V.stageThreePairCard S₁ S₂ x : ℝ) =
        (V.stageThreeCardMultiple S₁ S₂ : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel (V.stageThreePairCard_dvd_multiple S₁ S₂ x))
  unfold Probability.avg
  rw [V.stageThreeCoins_card, Fintype.sum_sigma]
  simp_rw [hfiber]
  rw [Nat.cast_mul]
  calc
    (∑ x : Q, (V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
        ∑ p : V.stageThreePair S₁ S₂ x, f x p) /
        ((Fintype.card Q : ℝ) * V.stageThreeCardMultiple S₁ S₂) =
      ∑ x : Q,
        ((V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
          ∑ p : V.stageThreePair S₁ S₂ x, f x p) /
          ((Fintype.card Q : ℝ) * V.stageThreeCardMultiple S₁ S₂) := by
      rw [← Finset.sum_div]
    _ = ∑ x : Q,
        (∑ p : V.stageThreePair S₁ S₂ x, f x p) /
          (V.stageThreePairCard S₁ S₂ x : ℝ) /
            (Fintype.card Q : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      field_simp [hQ, hL, hpair x]
      calc
        ((V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
            ∑ p : V.stageThreePair S₁ S₂ x, f x p) *
            (V.stageThreePairCard S₁ S₂ x : ℝ) =
          (∑ p : V.stageThreePair S₁ S₂ x, f x p) *
            ((V.stageThreeMultiplicity S₁ S₂ x : ℝ) *
              (V.stageThreePairCard S₁ S₂ x : ℝ)) := by ring
        _ = (∑ p : V.stageThreePair S₁ S₂ x, f x p) *
            (V.stageThreeCardMultiple S₁ S₂ : ℝ) := by rw [hmul x]
    _ = (∑ x : Q, (∑ p : V.stageThreePair S₁ S₂ x, f x p) /
        (V.stageThreePairCard S₁ S₂ x : ℝ)) /
        (Fintype.card Q : ℝ) := by
      rw [Finset.sum_div]

/-- When all restricted fibers are nonempty, the one-sample mean of the uniformized Stage-III
acceptance is the restricted acceptance
probability `restrictedAcceptProb` of Stage II. -/
theorem stageThreeBaseAcceptProb_eq_restrictedAcceptProb
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂) :
    Probability.avg (fun p : V.stageThreeCoins S₁ S₂ =>
      Probability.propIndicator (V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ p)) =
      V.restrictedAcceptProb S₁ S₂ P P₁ P₂ := by
  calc
    _ = Probability.avg (fun x : Q => Probability.avg (fun p : V.stageThreePair S₁ S₂ x =>
        Probability.propIndicator (V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂ p))) := by
      exact V.stageThree_uniformized_avg_eq_nested_avg S₁ S₂ hne₁ hne₂
        (fun x p => Probability.propIndicator (V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂ p))
    _ = Probability.avg (fun x : Q =>
        Probability.eventProb (fun p : V.stageThreePair S₁ S₂ x =>
          V.stageThreeAcceptAt S₁ S₂ x P P₁ P₂ p)) := by
      apply congrArg Probability.avg
      funext x
      rfl
    _ = Probability.avg (fun x : Q =>
        condProbAt V.q V.q₁ S₁ x (fun r => V.V₁ r (P x) (P₁ (V.q₁ r))) *
          condProbAt V.q V.q₂ S₂ x (fun r => V.V₂ r (P x) (P₂ (V.q₂ r)))) := by
      apply congrArg Probability.avg
      funext x
      simpa [stageThreeAcceptAt, condProbAt] using
        (eventProb_and_prod_eq_mul
          (fun p : taggedCoinsAt V.q V.q₁ S₁ x =>
            V.V₁ p.val.2 (P x) (P₁ (V.q₁ p.val.2)))
          (fun p : taggedCoinsAt V.q V.q₂ S₂ x =>
            V.V₂ p.val.2 (P x) (P₂ (V.q₂ p.val.2))))
    _ = V.restrictedAcceptProb S₁ S₂ P P₁ P₂ := by
      unfold restrictedAcceptProb
      apply congrArg Probability.avg
      funext x
      rw [condAcceptAt_of_nonempty _ _ _ _ _ (hne₁ x),
        condAcceptAt_of_nonempty _ _ _ _ _ (hne₂ x)]

/-! ### Perfect completeness for every `T` -/

/-- **Stage III perfect completeness** (GS §4.2.4): if the original verifier accepts
every coin under a strategy triple, then every indexed Stage-III sample accepts. -/
theorem uniformizedStageThreeAcceptProb_eq_one
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω)
    (hV : StructuralProperties V) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (T : Fin N → V.stageThreeCoins S₁ S₂) (hN : 0 < N)
    (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    (hacc : ∀ r : Ω, V.accept r (P (V.q r)) (P₁ (V.q₁ r)) (P₂ (V.q₂ r))) :
    V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂ = 1 := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpt : ∀ i : Fin N, V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ (T i) := by
    intro i
    have hq₁ : V.q (T i).2.2.1.val.2 = (T i).1 := (T i).2.2.1.property.1
    have hq₂ : V.q (T i).2.2.2.val.2 = (T i).1 := (T i).2.2.2.property.1
    have h₁ := ((hV.decomposes (T i).2.2.1.val.2
      (P (V.q (T i).2.2.1.val.2))
      (P₁ (V.q₁ (T i).2.2.1.val.2))
      (P₂ (V.q₂ (T i).2.2.1.val.2))).mp
      (hacc (T i).2.2.1.val.2)).1
    have h₂ := ((hV.decomposes (T i).2.2.2.val.2
      (P (V.q (T i).2.2.2.val.2))
      (P₁ (V.q₁ (T i).2.2.2.val.2))
      (P₂ (V.q₂ (T i).2.2.2.val.2))).mp
      (hacc (T i).2.2.2.val.2)).2
    rw [hq₁] at h₁
    rw [hq₂] at h₂
    exact ⟨h₁, h₂⟩
  have hNne : N ≠ 0 := Nat.ne_of_gt hN
  unfold uniformizedStageThreeAcceptProb
  simp [hpt, hNne, Probability.propIndicator, Probability.avg, Finset.sum_const, nsmul_eq_mul]

/-! ### Fixed-strategy sampling concentration -/

/-- **Fixed-strategy Stage-III tail**: for a fixed strategy triple and a uniformly random indexed
`T` of size `N`, the acceptance probability exceeds the Stage-II acceptance probability by more
than `a` with probability at most `exp(−2a²N)` (the Hoeffding tail
`PCP.GoldreichSudan.eventProb_sampledAvg_gt_le_exp`). -/
theorem eventProb_stageThreeAccept_gt_restricted_add_le
    (V : AbstractedVerifier Q Q₁ Q₂ A A₁ A₂ Ω) {N₁ N₂ N : ℕ}
    (S₁ : Fin N₁ → Q₁) (S₂ : Fin N₂ → Q₂)
    (hne₁ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₁ S₁ x))
    (hne₂ : ∀ x : Q, Nonempty (taggedCoinsAt V.q V.q₂ S₂ x))
    (hN : 0 < N) (P : Q → A) (P₁ : Q₁ → A₁) (P₂ : Q₂ → A₂)
    {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun T : Fin N → V.stageThreeCoins S₁ S₂ =>
      V.restrictedAcceptProb S₁ S₂ P P₁ P₂ + a <
        V.uniformizedStageThreeAcceptProb S₁ S₂ T P P₁ P₂) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * (N : ℝ))) := by
  let f : V.stageThreeCoins S₁ S₂ → ℝ := fun p =>
    Probability.propIndicator (V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ p)
  have hf : ∀ p : V.stageThreeCoins S₁ S₂, f p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    unfold f
    by_cases h : V.uniformizedStageThreeAccept S₁ S₂ P P₁ P₂ p <;>
      simp [Probability.propIndicator, h]
  have hmean : Probability.avg f = V.restrictedAcceptProb S₁ S₂ P P₁ P₂ := by
    dsimp [f]
    exact V.stageThreeBaseAcceptProb_eq_restrictedAcceptProb S₁ S₂ hne₁ hne₂ P P₁ P₂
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
  have htail := PCP.GoldreichSudan.eventProb_sampledAvg_gt_le_exp
    (Q := V.stageThreeCoins S₁ S₂) hN f hf ha
  simpa [uniformizedStageThreeAcceptProb, f, hmean] using htail

end UniformizedSampler

end AbstractedVerifier

end

end
end PCP.GoldreichSudan
