import Games.Rao.ExponentBounds

/-!
# Answer-size bound for Rao's general-game Lemma 15

The general-game main lemma (Lemma 15) of Anup Rao, *Parallel Repetition in Projection Games and
a Concentration Bound*, assumes that one prover's answer alphabet has size at most `2^c`. Then the
answer strings on a set `S` of coordinates have at most `2^(c |S|)` possibilities. This file
proves that cardinality bound.
-/

namespace Games.Rao

noncomputable section

section
open Probability

/-- The one-player answer-size hypothesis of Rao's Lemma 15: the answer alphabet `A` has size at
most `2^c`. -/
def _root_.Games.Game.AnswerAlphabetBound (A : Type*) [Fintype A] (c : ℝ) : Prop :=
  (Fintype.card A : ℝ) ≤ pow2 c
open Games.Game

/-- Alice-answer strings on the selected coordinate set.  This is the finite object whose
cardinality contributes the `|S| * c` term in Rao Lemma 15. -/
abbrev _root_.Games.Game.SelectedAnswers {n : ℕ} (A : Type*) (S : Finset (Fin n)) :=
  {i : Fin n // i ∈ S} → A

theorem _root_.Games.Game.selectedAnswers_card_eq {A : Type*} [Fintype A] {n : ℕ}
    (S : Finset (Fin n)) :
    Fintype.card (SelectedAnswers A S) = Fintype.card A ^ S.card := by
  classical
  unfold SelectedAnswers
  rw [Fintype.card_fun]
  congr
  simp

/-- If one answer alphabet has size at most `2^c`, then the selected answer strings on `S` have
size at most `2^(c * |S|)`. -/
theorem _root_.Games.Game.selectedAnswers_card_le_pow2_card_mul
    {A : Type*} [Fintype A] {n : ℕ} (S : Finset (Fin n)) {c : ℝ}
    (hA : AnswerAlphabetBound A c) :
    (Fintype.card (SelectedAnswers A S) : ℝ) ≤ pow2 (c * (S.card : ℝ)) := by
  classical
  rw [selectedAnswers_card_eq]
  have hpow :
      ((Fintype.card A : ℝ) ^ S.card) ≤ (pow2 c) ^ S.card := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA S.card
  calc
    ((Fintype.card A ^ S.card : ℕ) : ℝ)
        = (Fintype.card A : ℝ) ^ S.card := by
          norm_num
    _ ≤ (pow2 c) ^ S.card := hpow
    _ = pow2 (c * (S.card : ℝ)) := by
          rw [pow2_mul_natCast]

/-- The bound `2^(|S| c)` of `selectedAnswers_card_le_pow2_card_mul`, with the product written as
in Rao's notation `h = k c`. -/
theorem _root_.Games.Game.selectedAnswers_card_le_pow2_card_mul_comm
    {A : Type*} [Fintype A] {n : ℕ} (S : Finset (Fin n)) {c : ℝ}
    (hA : AnswerAlphabetBound A c) :
    (Fintype.card (SelectedAnswers A S) : ℝ) ≤ pow2 ((S.card : ℝ) * c) := by
  simpa [mul_comm] using selectedAnswers_card_le_pow2_card_mul (A := A) S hA

end

end

end Games.Rao
