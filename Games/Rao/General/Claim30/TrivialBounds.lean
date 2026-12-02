import Games.Rao.General.Claim30.Final

/-!
# Trivial bounds for the Claim 30 error terms when `β ≥ 1/18` (general games)

The three total-variation error terms of Claim 30 in Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, are each at most `1`, so their averages over the coordinates
outside `S` are at most `18β` once `1/18 ≤ β`. The case `β < 1/18` is the substance of Claim 30.
The terms are Alice's endpoint-to-full-question-pair error (the expected TV distance between the
law of `(A_S, R_{-i})` given `W_S` and Alice's question `x_j`, and its law given `W_S` and the pair
`(x_j, y_j)`), Bob's analogous error, and the full-question-pair completion error (the TV distance
from the coordinate views obtained by sampling `(A_S, R_{-i})` given `(x_j, y_j)` and completing
the questions locally, to the conditioned coordinate views).
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Alice's endpoint-to-full-question-pair TV error at coordinate `j` is at most one. -/
theorem _root_.Games.Game.generalRaoARMinusLeftTrueReferenceTvError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j ≤ 1 := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let tvErr : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1).val
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
  have hpoint :
      ∀ xy : X × Y, (Pxy.p xy : ℝ) * tvErr xy ≤ (Pxy.p xy : ℝ) * 1 := by
    intro xy
    exact mul_le_mul_of_nonneg_left
      (FDist.tv_le_one
        (G.generalRaoARMinusTripleReferenceDA n σ S hS j xy.1).val
        (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val)
      (NNReal.coe_nonneg _)
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * tvErr xy) ≤
        ∑ xy, (Pxy.p xy : ℝ) * 1 :=
    Finset.sum_le_sum (by
      intro xy _hxy
      exact hpoint xy)
  have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
    exact_mod_cast Pxy.mass_one
  unfold generalRaoARMinusLeftTrueReferenceTvError
  change (∑ xy, (Pxy.p xy : ℝ) * tvErr xy) ≤ 1
  calc
    (∑ xy, (Pxy.p xy : ℝ) * tvErr xy)
        ≤ ∑ xy, (Pxy.p xy : ℝ) * 1 := hsum
    _ = ∑ xy, (Pxy.p xy : ℝ) := by simp
    _ = 1 := hmass

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob's endpoint-to-full-question-pair TV error at coordinate `j` is at most one. -/
theorem _root_.Games.Game.generalRaoARMinusRightTrueReferenceTvError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j ≤ 1 := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let tvErr : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
      (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val
  have hpoint :
      ∀ xy : X × Y, (Pxy.p xy : ℝ) * tvErr xy ≤ (Pxy.p xy : ℝ) * 1 := by
    intro xy
    exact mul_le_mul_of_nonneg_left
      (FDist.tv_le_one
        (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
        (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val)
      (NNReal.coe_nonneg _)
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * tvErr xy) ≤
        ∑ xy, (Pxy.p xy : ℝ) * 1 :=
    Finset.sum_le_sum (by
      intro xy _hxy
      exact hpoint xy)
  have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
    exact_mod_cast Pxy.mass_one
  unfold generalRaoARMinusRightTrueReferenceTvError
  change (∑ xy, (Pxy.p xy : ℝ) * tvErr xy) ≤ 1
  calc
    (∑ xy, (Pxy.p xy : ℝ) * tvErr xy)
        ≤ ∑ xy, (Pxy.p xy : ℝ) * 1 := hsum
    _ = ∑ xy, (Pxy.p xy : ℝ) := by simp
    _ = 1 := hmass

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The full-question-pair completion TV error at coordinate `j` is at most one. -/
theorem _root_.Games.Game.generalRaoARMinusTrueIdealError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusTrueIdealError n σ S hS j ≤ 1 := by
  unfold generalRaoARMinusTrueIdealError
  exact FDist.tv_le_one _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The average outside `S` of Alice's endpoint-to-full-question-pair TV error is at most one. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    avgOutside S (fun j =>
      G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ 1 := by
  exact avgOutside_le_of_forall_le S _ (by norm_num) (by
    intro j _hj
    exact G.generalRaoARMinusLeftTrueReferenceTvError_le_one n σ S hS j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The average outside `S` of Bob's endpoint-to-full-question-pair TV error is at most one. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    avgOutside S (fun j =>
      G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ 1 := by
  exact avgOutside_le_of_forall_le S _ (by norm_num) (by
    intro j _hj
    exact G.generalRaoARMinusRightTrueReferenceTvError_le_one n σ S hS j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The average outside `S` of the full-question-pair completion TV error is at most one. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTrueIdealError_le_one
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    avgOutside S (fun j => G.generalRaoARMinusTrueIdealError n σ S hS j) ≤ 1 := by
  exact avgOutside_le_of_forall_le S _ (by norm_num) (by
    intro j _hj
    exact G.generalRaoARMinusTrueIdealError_le_one n σ S hS j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If `1/18 ≤ β`, the average outside `S` of Alice's endpoint-to-full-question-pair TV error is at
most `18β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_large_beta
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ} (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S (fun j =>
      G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ 18 * β := by
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans (G.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_one n σ S hS)
    hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If `1/18 ≤ β`, the average outside `S` of Bob's endpoint-to-full-question-pair TV error is at
most `18β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_large_beta
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ} (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S (fun j =>
      G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ 18 * β := by
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans (G.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_one n σ S hS)
    hone

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If `1/18 ≤ β`, the average outside `S` of the full-question-pair completion TV error is at most
`18β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTrueIdealError_le_of_large_beta
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {β : ℝ} (hlarge : (1 : ℝ) / 18 ≤ β) :
    avgOutside S (fun j => G.generalRaoARMinusTrueIdealError n σ S hS j) ≤
      18 * β := by
  have hone : (1 : ℝ) ≤ 18 * β := by nlinarith
  exact le_trans (G.avgOutside_generalRaoARMinusTrueIdealError_le_one n σ S hS) hone

end

end

end Games.Rao
