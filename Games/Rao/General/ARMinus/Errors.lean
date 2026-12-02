import Games.Rao.General.ARMinus.Sampling

/-!
# Error terms of the general-game `A R_{-i}` construction

This file defines the per-coordinate error terms of the two-stage `A R_{-i}` correlated-sampling
construction for arbitrary games, in the argument of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, and proves the identities used in Claim 30: the
correlated-sampling mismatch sum is exactly twice the endpoint `A R_{-i}` TV plus the protocol
error, and by the triangle inequality each same-sample ideal error is at most the
endpoint-versus-true `A R_{-i}` TV plus the true local-completion ideal error.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

/-- Alice-reference ideal error for the general-game `A R_{-i}` construction: the TV distance from
`generalRaoARMinusAliceCompletionSameSampleOutput` to the conditioned coordinate views. -/
def _root_.Games.Game.generalRaoARMinusIdealErrorLeft
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    (G.generalRaoARMinusAliceCompletionSameSampleOutput n σ I hI j)
    (G.conditionedCoordinateViews n σ I hI j)

/-- Bob-reference ideal error for the general-game `A R_{-i}` construction: the TV distance from
`generalRaoARMinusBobCompletionSameSampleOutput` to the conditioned coordinate views. -/
def _root_.Games.Game.generalRaoARMinusIdealErrorRight
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    (G.generalRaoARMinusBobCompletionSameSampleOutput n σ I hI j)
    (G.conditionedCoordinateViews n σ I hI j)

/-- The true local-completion ideal error: the TV distance from the output obtained by sampling
`A R_{-i}` given the full question pair and completing locally, to the conditioned coordinate
views. In Rao's argument it is bounded by the fixed-event small-support estimate. -/
def _root_.Games.Game.generalRaoARMinusTrueIdealError
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  FDist.tv
    (G.generalRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
    (G.conditionedCoordinateViews n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusIdealErrorLeft_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.generalRaoARMinusIdealErrorLeft n σ I hI j := by
  unfold generalRaoARMinusIdealErrorLeft
  exact FDist.tv_nonneg _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusIdealErrorRight_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.generalRaoARMinusIdealErrorRight n σ I hI j := by
  unfold generalRaoARMinusIdealErrorRight
  exact FDist.tv_nonneg _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusTrueIdealError_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.generalRaoARMinusTrueIdealError n σ I hI j := by
  unfold generalRaoARMinusTrueIdealError
  exact FDist.tv_nonneg _ _

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice's same-sample ideal error is controlled by the endpoint-to-true `A R_{-i}` TV plus the
true local-completion ideal term. -/
theorem _root_.Games.Game.generalRaoARMinusIdealErrorLeft_le_endpoint_true_add_trueIdeal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusIdealErrorLeft n σ I hI j
      ≤
    (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)) +
      G.generalRaoARMinusTrueIdealError n σ I hI j := by
  unfold generalRaoARMinusIdealErrorLeft generalRaoARMinusTrueIdealError
  have htri :=
    FDist.tv_triangle
      (G.generalRaoARMinusAliceCompletionSameSampleOutput n σ I hI j)
      (G.generalRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
  have hdp :=
    G.generalRaoARMinusAliceCompletion_trueCompletion_tv_le_arMinus n σ I hI j
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob's same-sample ideal error is controlled by the endpoint-to-true `A R_{-i}` TV plus the
true local-completion ideal term. -/
theorem _root_.Games.Game.generalRaoARMinusIdealErrorRight_le_endpoint_true_add_trueIdeal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusIdealErrorRight n σ I hI j
      ≤
    (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)
        (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val) +
      G.generalRaoARMinusTrueIdealError n σ I hI j := by
  unfold generalRaoARMinusIdealErrorRight generalRaoARMinusTrueIdealError
  have htri :=
    FDist.tv_triangle
      (G.generalRaoARMinusBobCompletionSameSampleOutput n σ I hI j)
      (G.generalRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
  have hdp :=
    G.generalRaoARMinusBobCompletion_trueCompletion_tv_le_arMinus n σ I hI j
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- The correlated-sampling mismatch sum for the general-game `A R_{-i}` laws is exactly twice
the reference-TV error plus the protocol additive error. -/
theorem _root_.Games.Game.generalRaoARMinusMismatchSum_eq
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (η : ℝ) :
    (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
      (2 *
          FDist.tv
            (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
            (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val +
        η)) =
      2 * G.generalRaoARMinusReferenceTvError n σ I hI j + η := by
  let Pxy := (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j
  let tvRef : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
      (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val
  have hmass : (∑ xy, (Pxy.p xy : ℝ)) = 1 := by
    exact_mod_cast Pxy.mass_one
  unfold generalRaoARMinusReferenceTvError
  change (∑ xy, (Pxy.p xy : ℝ) * (2 * tvRef xy + η)) =
    2 * (∑ xy, (Pxy.p xy : ℝ) * tvRef xy) + η
  calc
    (∑ xy, (Pxy.p xy : ℝ) * (2 * tvRef xy + η))
        = ∑ xy, (2 * ((Pxy.p xy : ℝ) * tvRef xy) + η * (Pxy.p xy : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro xy _hxy
          ring
    _ = (∑ xy, 2 * ((Pxy.p xy : ℝ) * tvRef xy)) +
          ∑ xy, η * (Pxy.p xy : ℝ) := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (∑ xy, (Pxy.p xy : ℝ) * tvRef xy) + η * (∑ xy, (Pxy.p xy : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = 2 * (∑ xy, (Pxy.p xy : ℝ) * tvRef xy) + η := by
          rw [hmass, mul_one]

/-- The total Alice-reference error at coordinate `j` for the general-game `A R_{-i}`
construction: the TV distance from the conditioned question marginal to `G.q`, plus twice
`generalRaoARMinusReferenceTvError`, plus the protocol error `β`, plus
`generalRaoARMinusIdealErrorLeft`. -/
def _root_.Games.Game.generalRaoARMinusErrorLeft
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q +
    2 * G.generalRaoARMinusReferenceTvError n σ I hI j +
    β +
    G.generalRaoARMinusIdealErrorLeft n σ I hI j

/-- The total Bob-reference error at coordinate `j` for the general-game `A R_{-i}`
construction: the TV distance from the conditioned question marginal to `G.q`, plus twice
`generalRaoARMinusReferenceTvError`, plus the protocol error `β`, plus
`generalRaoARMinusIdealErrorRight`. -/
def _root_.Games.Game.generalRaoARMinusErrorRight
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (β : ℝ) (j : Fin n) : ℝ :=
  FDist.tv ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q +
    2 * G.generalRaoARMinusReferenceTvError n σ I hI j +
    β +
    G.generalRaoARMinusIdealErrorRight n σ I hI j

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusErrorLeft_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.generalRaoARMinusErrorLeft n σ I hI β j := by
  unfold generalRaoARMinusErrorLeft
  nlinarith [
    FDist.tv_nonneg ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q,
    G.generalRaoARMinusReferenceTvError_nonneg n σ I hI j,
    G.generalRaoARMinusIdealErrorLeft_nonneg n σ I hI j]

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusErrorRight_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin n) :
    0 ≤ G.generalRaoARMinusErrorRight n σ I hI β j := by
  unfold generalRaoARMinusErrorRight
  nlinarith [
    FDist.tv_nonneg ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q,
    G.generalRaoARMinusReferenceTvError_nonneg n σ I hI j,
    G.generalRaoARMinusIdealErrorRight_nonneg n σ I hI j]

end

end

end Games.Rao
