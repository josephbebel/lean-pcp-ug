import Games.General.Basic
import Games.Rao.General.AnswerSize

/-!
# Selected-answer support bounds for general Rao variables

The fixed-event small-support step of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, uses that the answer string on the selected set `S` takes at most
`2^(c |S|)` values when one answer alphabet has size at most `2^c`. This file defines Alice's and
Bob's selected answer strings under a repeated strategy and bounds the support of their law under
any distribution of the question vector, in the form used by the public-fiber tensorization
theorems.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Alice's answer string on the selected coordinates `S`, as a function of the raw repeated
question vector. -/
def _root_.Games.Game.selectedAliceAnswers {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (q : Fin n → X × Y) : SelectedAnswers A S :=
  fun i => σ.1 (qx q) i.1

/-- Bob's answer string on the selected coordinates `S`, as a function of the raw repeated
question vector. -/
def _root_.Games.Game.selectedBobAnswers {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (q : Fin n → X × Y) : SelectedAnswers B S :=
  fun i => σ.2 (qy q) i.1

/-- Every subtype of selected answer strings inherits the selected-answer cardinality bound. -/
theorem _root_.Games.Game.selectedAnswers_subtype_card_le_pow2_card_mul
    {A : Type*} [Fintype A] {n : ℕ} (S : Finset (Fin n)) {c : ℝ}
    (hA : AnswerAlphabetBound A c)
    (P : SelectedAnswers A S → Prop) [DecidablePred P] :
    (Fintype.card {a : SelectedAnswers A S // P a} : ℝ) ≤ pow2 (c * (S.card : ℝ)) := by
  have hsub :
      (Fintype.card {a : SelectedAnswers A S // P a} : ℝ) ≤
        (Fintype.card (SelectedAnswers A S) : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le P
  exact le_trans hsub (selectedAnswers_card_le_pow2_card_mul S hA)

omit [Fintype B] in
/-- Alice selected-answer support bound for any law on raw repeated question vectors. -/
theorem _root_.Games.Game.selectedAliceAnswers_support_card_le_pow2_card_mul {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (μ : FDist (Fin n → X × Y)) {c : ℝ}
    (hA : AnswerAlphabetBound A c) :
    (Fintype.card
      {a : SelectedAnswers A S //
        ((μ.map (selectedAliceAnswers σ S)).p a : NNReal) ≠ 0} : ℝ) ≤
      pow2 (c * (S.card : ℝ)) := by
  exact selectedAnswers_subtype_card_le_pow2_card_mul S hA _

omit [Fintype A] in
/-- Bob selected-answer support bound for any law on raw repeated question vectors. -/
theorem _root_.Games.Game.selectedBobAnswers_support_card_le_pow2_card_mul {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (μ : FDist (Fin n → X × Y)) {c : ℝ}
    (hB : AnswerAlphabetBound B c) :
    (Fintype.card
      {b : SelectedAnswers B S //
        ((μ.map (selectedBobAnswers σ S)).p b : NNReal) ≠ 0} : ℝ) ≤
      pow2 (c * (S.card : ℝ)) := by
  exact selectedAnswers_subtype_card_le_pow2_card_mul S hB _

end

end

end Games.Rao
