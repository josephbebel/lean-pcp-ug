import Games.Rao.General.ARMinus.CondFiber
import Games.Rao.General.ARMinus.RawCondFiber

/-!
# The general-game conclusion under the paper's density hypothesis

Lemma 28 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, assumes
that the event has probability at least `2^{-γ²(n-k)+h}`, where `2^h` bounds the number of answers
per value of `R`; Claim 29 only uses the weaker bound `2^{-γ²(n-k)}`. This file states the
general-game bound `1 - ε + 25γ` under the hypothesis `2^{-γ²(n - |S|) + c·|S|} ≤ Pr[W_S]` (Alice's
alphabet having at most `2^c` elements) and derives it from the versions that assume only the
Claim 29 density.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty A]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] in
local instance _root_.Games.Game.localPaperDensitySelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [Nonempty A] in
local instance _root_.Games.Game.localPaperDensityGeneralRaoRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [DecidableEq A] in
/-- If a nonempty alphabet has at most `2^c` elements, then `0 ≤ c`. -/
theorem _root_.Games.Game.answerAlphabetBound_nonneg {c : ℝ}
    (hA : AnswerAlphabetBound A c) : 0 ≤ c := by
  classical
  have hcard_pos_nat : 0 < Fintype.card A :=
    Fintype.card_pos_iff.mpr ⟨Classical.choice inferInstance⟩
  have hcard_one_nat : 1 ≤ Fintype.card A :=
    Nat.succ_le_of_lt hcard_pos_nat
  have hcard_one : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast hcard_one_nat
  have hone_pow : (1 : ℝ) ≤ pow2 c := le_trans hcard_one hA
  have hlog := log2_le_log2 (by norm_num : (0 : ℝ) < 1) hone_pow
  simpa using hlog

/-- If `0 ≤ h` and `2^{-γ²(n - |S|) + h} ≤ p`, then `2^{-γ²(n - |S|)} ≤ p` (the density used in
Claim 29). -/
theorem _root_.Games.Game.pow2_claim29_density_le_of_smallSupport_density
    {n : ℕ} (S : Finset (Fin n)) {γ h p : ℝ}
    (hh : 0 ≤ h)
    (hdense : pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + h) ≤ p) :
    pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ p := by
  exact le_trans (pow2_le_pow2 (by linarith)) hdense

/-- The bound `1 - ε + 25γ` under the paper's density hypothesis
`2^{-γ²(n - |S|) + c·|S|} ≤ Pr[W_S]`, given `G.value ≤ 1 - ε`, `0 ≤ γ`, Alice's alphabet of size at
most `2^c`, `η > 0`, averaged conditional-fiber TV bounds `γ₁` and `γ₂` for `A R_{-i}` (between
`(X_i, Y_i)` and Alice's, respectively Bob's, question), and `2γ₁ + 2γ₂ + 2η ≤ 24γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusCondFiber_paperDensity
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hA : AnswerAlphabetBound A c)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hleftCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.fst
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ₁)
    (hrightCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            ((G.conditionedQuestionsOnWins n σ S hS).prod
              (FDist.iid generalRaoFairBool n))
            (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 j)
            Prod.snd
            (fun rv =>
              generalRaoARMinusOfSample (G.generalRaoSample n σ S j rv.1 rv.2)))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  have hsupport_nonneg : 0 ≤ c * (S.card : ℝ) := by
    exact mul_nonneg (answerAlphabetBound_nonneg hA) (Nat.cast_nonneg _)
  have hdense_claim29 :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S :=
    pow2_claim29_density_le_of_smallSupport_density
      S hsupport_nonneg hdense
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusCondFiber_density
      n σ S hval hγ hη hS hdense_claim29 hleftCond hrightCond hbudget

/-- Version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusCondFiber_paperDensity`
with the conditional-fiber TV bounds `γ₁`, `γ₂` stated for the whole question vector given `W_S`
instead of `A R_{-i}`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_condFiberTv_paperDensity
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hA : AnswerAlphabetBound A c)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (hleftCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.fst
            (fun q => q))
        ≤ γ₁)
    (hrightCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.snd
            (fun q => q))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  have hsupport_nonneg : 0 ≤ c * (S.card : ℝ) := by
    exact mul_nonneg (answerAlphabetBound_nonneg hA) (Nat.cast_nonneg _)
  have hdense_claim29 :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S :=
    pow2_claim29_density_le_of_smallSupport_density
      S hsupport_nonneg hdense
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_condFiberTv_density
      n σ S hval hγ hη hS hdense_claim29 hleftCond hrightCond hbudget

end

end

end Games.Rao
