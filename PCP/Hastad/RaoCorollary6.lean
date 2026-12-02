import PCP.Hastad.PCPTheorem
import Games.Projection.Completeness
import Games.Rao.General.AnswerSize
import Games.Rao.Soundness.Theorem4Sharp
import Games.Rao.Soundness.Theorem4

/-!
# Rao Corollary 6 for projection PCPs

Rao's Corollary 6 applies his Theorem 4 (parallel repetition of projection games) after the
standard conversion from a `q`-query PCP to a two-prover projection game.  The conversion has
projection-game soundness `1 - ε / q`, so Theorem 4 gives the printed base `1 - ε / (2q)` and
exponent proportional to `ε n / q`.

This file states that step for finite projection-game certificates and keeps the answer-alphabet
budgets explicit:

* Alice's repeated answers have budget `(c q) n`.
* Bob's repeated answers have budget `c n`.
-/

namespace PCP.Hastad

noncomputable section

section
open Games.Game Probability Games.Rao

/-- Answer-alphabet bounds are monotone in the logarithmic budget. -/
theorem _root_.Games.Game.answerAlphabetBound_mono {A : Type*} [Fintype A] {c d : ℝ}
    (hA : AnswerAlphabetBound A c) (hcd : c ≤ d) :
    AnswerAlphabetBound A d := by
  unfold AnswerAlphabetBound at *
  exact hA.trans (pow2_le_pow2 hcd)

/-- A repeated answer string has the expected multiplied logarithmic answer budget. -/
theorem _root_.Games.Game.answerAlphabetBound_fun
    {A : Type*} [Fintype A] (n : ℕ) {c : ℝ}
    (hA : AnswerAlphabetBound A c) :
    AnswerAlphabetBound (Fin n → A) (c * (n : ℝ)) := by
  classical
  unfold AnswerAlphabetBound at *
  rw [Fintype.card_fun]
  have hpow :
      ((Fintype.card A : ℝ) ^ Fintype.card (Fin n)) ≤
        (pow2 c) ^ Fintype.card (Fin n) := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA (Fintype.card (Fin n))
  calc
    ((Fintype.card A ^ Fintype.card (Fin n) : ℕ) : ℝ)
        = (Fintype.card A : ℝ) ^ Fintype.card (Fin n) := by
          norm_num
    _ ≤ (pow2 c) ^ Fintype.card (Fin n) := hpow
    _ = pow2 (c * (n : ℝ)) := by
          rw [← pow2_mul_natCast]
          simp

/-- A repeated answer string can be placed in any larger logarithmic answer budget. -/
theorem _root_.Games.Game.answerAlphabetBound_fun_mono
    {A : Type*} [Fintype A] (n : ℕ) {c d : ℝ}
    (hA : AnswerAlphabetBound A c) (hcd : c * (n : ℝ) ≤ d) :
    AnswerAlphabetBound (Fin n → A) d :=
  answerAlphabetBound_mono (answerAlphabetBound_fun n hA) hcd

end

end

end PCP.Hastad

namespace PCP.Hastad

noncomputable section

universe u w

section
namespace ProjectionGameBundle

/-- Coordinatewise parallel repetition of a bundled finite projection game. -/
def parallelRepeat (P : Hastad.ProjectionGameBundle.{u}) (n : ℕ) :
    Hastad.ProjectionGameBundle.{u} where
  X := Fin n → P.X
  Y := Fin n → P.Y
  A := Fin n → P.A
  B := Fin n → P.B
  xFintype := inferInstance
  yFintype := inferInstance
  aFintype := inferInstance
  bFintype := inferInstance
  xDecEq := inferInstance
  yDecEq := inferInstance
  aDecEq := inferInstance
  bDecEq := inferInstance
  aNonempty := inferInstance
  bNonempty := inferInstance
  G := P.G.parallelRepeat n

@[simp]
theorem parallelRepeat_value (P : Hastad.ProjectionGameBundle.{u}) (n : ℕ) :
    (P.parallelRepeat n).value = (P.G.parallelRepeat n).value :=
  rfl

end ProjectionGameBundle
end

namespace RaoCorollary6

open Games.Rao Games

/-- The base in Rao Corollary 6 after the `q`-query-to-projection conversion. -/
theorem soundnessBase_query_eq {ε q : ℝ} (hq : q ≠ 0) :
    1 - (ε / q) / 2 = 1 - ε / (2 * q) := by
  field_simp [hq]

/-- The real exponent in Rao Corollary 6 after the `q`-query-to-projection conversion. -/
theorem realExponent_query_eq {ε q : ℝ} (n : ℕ) (hq : q ≠ 0) :
    raoTheorem4RealAlpha * (ε / q) * (n : ℝ) =
      raoTheorem4RealAlpha * ε * (n : ℝ) / q := by
  field_simp [hq]

/-- The sharper real exponent in Rao Corollary 6 after the `q`-query-to-projection conversion. -/
theorem sharpRealExponent_query_eq {ε q : ℝ} (n : ℕ) (hq : q ≠ 0) :
    raoTheorem4SharpRealAlpha * (ε / q) * (n : ℝ) =
      raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q := by
  field_simp [hq]

/-- Rao's Corollary 6 soundness factor can be made smaller than any positive target. -/
theorem exists_repetition_count_for_query_soundness
    {ε q δ : ℝ}
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * q)) ^ (raoTheorem4RealAlpha * ε * (n : ℝ) / q) ≤ δ := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  rcases exists_raoTheorem4_real_pow_le hεq0 hεq1 hδ0 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa [soundnessBase_query_eq hqne, realExponent_query_eq n hqne] using hn

/-- Rao's Corollary 6 soundness factor using the sharper Theorem 4 constant. -/
theorem exists_repetition_count_for_query_soundness_sharp
    {ε q δ : ℝ}
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * q)) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q) ≤ δ := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hεq0 : 0 < ε / q := by
    positivity
  rcases exists_raoTheorem4Sharp_real_pow_le hεq0 hεq1 hδ0 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa [soundnessBase_query_eq hqne, sharpRealExponent_query_eq n hqne] using hn

/-- Nat-query version of Rao's Corollary 6 soundness-factor existence theorem. -/
theorem exists_repetition_count_for_nat_query_soundness
    {ε δ : ℝ} (q : ℕ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 ≤ q) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * (q : ℝ))) ^
          (raoTheorem4RealAlpha * ε * (n : ℝ) / (q : ℝ)) ≤ δ := by
  have hq_real_one : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq1
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_real_one
  have hεq1 : ε / (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  exact exists_repetition_count_for_query_soundness hε0 hq0 hεq1 hδ0

/-- Nat-query version of the sharper Corollary 6 soundness-factor existence theorem. -/
theorem exists_repetition_count_for_nat_query_soundness_sharp
    {ε δ : ℝ} (q : ℕ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 ≤ q) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / (2 * (q : ℝ))) ^
          (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / (q : ℝ)) ≤ δ := by
  have hq_real_one : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq1
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_real_one
  have hεq1 : ε / (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  exact exists_repetition_count_for_query_soundness_sharp hε0 hq0 hεq1 hδ0

/--
Source-level certificate matching the projection-game object in Rao Corollary 6.

The soundness hypothesis is already in the projection-game form obtained from a `q`-query PCP:
NO instances have value at most `1 - ε / q`.  The answer-size hypotheses record the usual
conversion budgets: Alice's label contains `q` answers of `c` bits, while Bob's label contains one.
-/
structure SourceProjectionPCPCorollary6Certificate
    (Source : Type w) (IsYes : Source → Prop) (β ε q c : ℝ) where
  reduce : Source → Hastad.ProjectionGameBundle.{u}
  completeness :
    ∀ φ : Source,
      IsYes φ → 1 - β ≤ (reduce φ).value
  soundness :
    ∀ φ : Source,
      ¬ IsYes φ → (reduce φ).value ≤ 1 - ε / q
  leftAnswerAlphabet :
    ∀ φ : Source,
      Game.AnswerAlphabetBound (reduce φ).A (c * q)
  rightAnswerAlphabet :
    ∀ φ : Source,
      Game.AnswerAlphabetBound (reduce φ).B c

/-- A repeated projection-PCP certificate with explicit value and alphabet budgets. -/
structure SourceRepeatedProjectionPCPCorollary6
    (Source : Type w) (IsYes : Source → Prop)
    (completenessThreshold soundnessThreshold leftBudget rightBudget : ℝ) where
  reduce : Source → Hastad.ProjectionGameBundle.{u}
  completenessValue :
    ∀ φ : Source,
      IsYes φ → completenessThreshold ≤ (reduce φ).value
  soundnessValue :
    ∀ φ : Source,
      ¬ IsYes φ → (reduce φ).value ≤ soundnessThreshold
  leftAnswerAlphabet :
    ∀ φ : Source,
      Game.AnswerAlphabetBound (reduce φ).A leftBudget
  rightAnswerAlphabet :
    ∀ φ : Source,
      Game.AnswerAlphabetBound (reduce φ).B rightBudget

namespace SourceProjectionPCPCorollary6Certificate

variable {Source : Type w} {IsYes : Source → Prop}

/--
Repeat a Corollary-6 projection-PCP certificate `n` times.

The soundness target is allowed to be any bound above Rao's displayed factor.  Taking `hsound` to
be `le_rfl` gives exactly the threshold printed in Corollary 6.
-/
def parallelRepeat
    (H : SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε q c)
    (n : ℕ)
    {soundnessThreshold : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hq0 : 0 < q)
    (hsound :
      (1 - ε / (2 * q)) ^ (raoTheorem4RealAlpha * ε * (n : ℝ) / q) ≤
        soundnessThreshold) :
    SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
      ((1 - β) ^ n) soundnessThreshold ((c * q) * (n : ℝ)) (c * (n : ℝ)) where
  reduce := fun φ => (H.reduce φ).parallelRepeat n
  completenessValue := by
    intro φ hyes
    let P := H.reduce φ
    change (1 - β) ^ n ≤ (P.G.parallelRepeat n).value
    have hyes_outer : 1 - β ≤ P.G.value := by
      simpa [Hastad.ProjectionGameBundle.value, P] using H.completeness φ hyes
    have hpow : (1 - β) ^ n ≤ P.G.value ^ n :=
      pow_le_pow_left₀ hβnonneg hyes_outer n
    exact hpow.trans (ProjectionGame.value_pow_le_parallelRepeat_value (G := P.G) n)
  soundnessValue := by
    intro φ hno
    let P := H.reduce φ
    change (P.G.parallelRepeat n).value ≤ soundnessThreshold
    have hqne : q ≠ 0 := ne_of_gt hq0
    have hεq0 : 0 < ε / q := by
      positivity
    have hno_outer : P.G.value ≤ 1 - ε / q := by
      simpa [Hastad.ProjectionGameBundle.value, P] using H.soundness φ hno
    have hrao :
        (P.G.parallelRepeat n).value ≤
          (1 - ε / (2 * q)) ^ (raoTheorem4RealAlpha * ε * (n : ℝ) / q) := by
      have hraw := P.G.parallel_repetition_theorem4_real_exp n hεq0 hno_outer
      simpa [soundnessBase_query_eq hqne, realExponent_query_eq n hqne] using hraw
    exact hrao.trans hsound
  leftAnswerAlphabet := by
    intro φ
    let P := H.reduce φ
    change Game.AnswerAlphabetBound (Fin n → P.A) ((c * q) * (n : ℝ))
    exact Game.answerAlphabetBound_fun n (by
      simpa [P] using H.leftAnswerAlphabet φ)
  rightAnswerAlphabet := by
    intro φ
    let P := H.reduce φ
    change Game.AnswerAlphabetBound (Fin n → P.B) (c * (n : ℝ))
    exact Game.answerAlphabetBound_fun n (by
      simpa [P] using H.rightAnswerAlphabet φ)

/--
Repeat a Corollary-6 projection-PCP certificate using the sharper Theorem 4 constant.

The value and alphabet bookkeeping is identical to `parallelRepeat`; only the soundness threshold
uses `raoTheorem4SharpRealAlpha`.
-/
def parallelRepeatSharp
    (H : SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε q c)
    (n : ℕ)
    {soundnessThreshold : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hq0 : 0 < q)
    (hsound :
      (1 - ε / (2 * q)) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q) ≤
        soundnessThreshold) :
    SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
      ((1 - β) ^ n) soundnessThreshold ((c * q) * (n : ℝ)) (c * (n : ℝ)) where
  reduce := fun φ => (H.reduce φ).parallelRepeat n
  completenessValue := by
    intro φ hyes
    let P := H.reduce φ
    change (1 - β) ^ n ≤ (P.G.parallelRepeat n).value
    have hyes_outer : 1 - β ≤ P.G.value := by
      simpa [Hastad.ProjectionGameBundle.value, P] using H.completeness φ hyes
    have hpow : (1 - β) ^ n ≤ P.G.value ^ n :=
      pow_le_pow_left₀ hβnonneg hyes_outer n
    exact hpow.trans (ProjectionGame.value_pow_le_parallelRepeat_value (G := P.G) n)
  soundnessValue := by
    intro φ hno
    let P := H.reduce φ
    change (P.G.parallelRepeat n).value ≤ soundnessThreshold
    have hqne : q ≠ 0 := ne_of_gt hq0
    have hεq0 : 0 < ε / q := by
      positivity
    have hno_outer : P.G.value ≤ 1 - ε / q := by
      simpa [Hastad.ProjectionGameBundle.value, P] using H.soundness φ hno
    have hrao :
        (P.G.parallelRepeat n).value ≤
          (1 - ε / (2 * q)) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ) / q) := by
      have hraw := P.G.parallel_repetition_theorem4_sharp_real_exp n hεq0 hno_outer
      simpa [soundnessBase_query_eq hqne, sharpRealExponent_query_eq n hqne] using hraw
    exact hrao.trans hsound
  leftAnswerAlphabet := by
    intro φ
    let P := H.reduce φ
    change Game.AnswerAlphabetBound (Fin n → P.A) ((c * q) * (n : ℝ))
    exact Game.answerAlphabetBound_fun n (by
      simpa [P] using H.leftAnswerAlphabet φ)
  rightAnswerAlphabet := by
    intro φ
    let P := H.reduce φ
    change Game.AnswerAlphabetBound (Fin n → P.B) (c * (n : ℝ))
    exact Game.answerAlphabetBound_fun n (by
      simpa [P] using H.rightAnswerAlphabet φ)

/--
For every positive target soundness, a Corollary-6 certificate has a repeated projection-PCP
certificate below that target.
-/
theorem exists_parallelRepeat_soundness
    (H : SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε q c)
    {δ : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      Nonempty
        (SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
          ((1 - β) ^ n) δ ((c * q) * (n : ℝ)) (c * (n : ℝ))) := by
  rcases exists_repetition_count_for_query_soundness hε0 hq0 hεq1 hδ0 with ⟨n, hn⟩
  exact ⟨n, ⟨H.parallelRepeat n hβnonneg hε0 hq0 hn⟩⟩

/--
For every positive target soundness, a Corollary-6 certificate has a repeated projection-PCP
certificate below that target using the sharper Theorem 4 constant.
-/
theorem exists_parallelRepeat_soundness_sharp
    (H : SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε q c)
    {δ : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hq0 : 0 < q) (hεq1 : ε / q ≤ 1) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      Nonempty
        (SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
          ((1 - β) ^ n) δ ((c * q) * (n : ℝ)) (c * (n : ℝ))) := by
  rcases exists_repetition_count_for_query_soundness_sharp hε0 hq0 hεq1 hδ0 with ⟨n, hn⟩
  exact ⟨n, ⟨H.parallelRepeatSharp n hβnonneg hε0 hq0 hn⟩⟩

/-- Nat-query-count version of `exists_parallelRepeat_soundness`, matching Rao's PCP parameter. -/
theorem exists_parallelRepeat_soundness_natQuery
    {q : ℕ}
    (H :
      SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε (q : ℝ) c)
    {δ : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 ≤ q) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      Nonempty
        (SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
          ((1 - β) ^ n) δ ((c * (q : ℝ)) * (n : ℝ)) (c * (n : ℝ))) := by
  have hq_real_one : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq1
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_real_one
  have hεq1 : ε / (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  exact H.exists_parallelRepeat_soundness hβnonneg hε0 hq0 hεq1 hδ0

/-- Nat-query-count version of `exists_parallelRepeat_soundness_sharp`. -/
theorem exists_parallelRepeat_soundness_natQuery_sharp
    {q : ℕ}
    (H :
      SourceProjectionPCPCorollary6Certificate.{u, w} Source IsYes β ε (q : ℝ) c)
    {δ : ℝ}
    (hβnonneg : 0 ≤ 1 - β)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 ≤ q) (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      Nonempty
        (SourceRepeatedProjectionPCPCorollary6.{u, w} Source IsYes
          ((1 - β) ^ n) δ ((c * (q : ℝ)) * (n : ℝ)) (c * (n : ℝ))) := by
  have hq_real_one : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq1
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_real_one
  have hεq1 : ε / (q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  exact H.exists_parallelRepeat_soundness_sharp hβnonneg hε0 hq0 hεq1 hδ0

end SourceProjectionPCPCorollary6Certificate

end RaoCorollary6

end

end PCP.Hastad
