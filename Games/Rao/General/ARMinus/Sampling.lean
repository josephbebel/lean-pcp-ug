import Games.Rao.General.Variables.Basic

/-!
# General-game `A R_{-i}` sampling laws

This file defines, for an arbitrary two-player game, the analogue of the endpoint-conditioned
`A R_{-i}` laws of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*.
They are the sampling targets of the two-stage correlated-sampling step: Alice and Bob
correlated-sample the public value `A R_{-i}` (whose part `A` is Alice's answer string on the
selected coordinates, a small set under `AnswerAlphabetBound`), then each completes a
repeated-question view locally from the auxiliary sample law conditioned on their own
target-coordinate question. The file also defines the weighted endpoint mismatch and proves that
replacing an endpoint `A R_{-i}` law by the true law given the whole target pair changes the
completed output by at most the weighted endpoint-versus-true TV.

The definitions do not depend on the main value lemma, so the fixed-event TV theorem can be
stated about these laws directly.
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

/-- The conditioned raw repeated question vector, paired with the question pair in coordinate `j`.
Its conditional law given the pair is the true reference fiber for the general-game `A R_{-i}`
law. -/
def _root_.Games.Game.conditionedRawQuestionsWithCoordPair
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × Y) × (Fin n → X × Y)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q => (q j, q)

/-- Conditional law of the raw repeated question vector given the full coordinate question pair. -/
def _root_.Games.Game.conditionedRawQuestionsGivenCoordPair
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : X × Y → FDist (Fin n → X × Y) := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  letI : Nonempty (Fin n → X × Y) := hQ
  exact fun xy => (G.conditionedRawQuestionsWithCoordPair n σ I hI j).condFst xy

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.conditionedRawQuestionsWithCoordPair_map_coord
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawQuestionsWithCoordPair n σ I hI j).map Prod.fst =
      (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j := by
  classical
  unfold conditionedRawQuestionsWithCoordPair
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] in
/-- Disintegration of the conditioned raw question vector over the full coordinate question pair. -/
theorem _root_.Games.Game.conditionedRawQuestionsWithCoordPair_bind_kernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (fun xy =>
          (G.conditionedRawQuestionsGivenCoordPair n σ I hI j xy).map fun q => (xy, q)) =
      G.conditionedRawQuestionsWithCoordPair n σ I hI j := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  let : Nonempty (Fin n → X × Y) := hQ
  rw [← G.conditionedRawQuestionsWithCoordPair_map_coord n σ I hI j]
  unfold conditionedRawQuestionsGivenCoordPair
  exact FDist.bind_fst_condFst (G.conditionedRawQuestionsWithCoordPair n σ I hI j)

/-- Rao auxiliary sample law seen from Alice's target-coordinate question `x`: the conditioned
question vector given Alice's question `x` in coordinate `j`, with an independent fair mask, mapped
to `GeneralRaoSample`. -/
def _root_.Games.Game.generalRaoSampleGivenAliceCoord
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    FDist (GeneralRaoSample X Y A n I) :=
  ((G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x).prod
      (FDist.iid generalRaoFairBool n)).map fun qv =>
    G.generalRaoSample n σ I j qv.1 qv.2

/-- Rao auxiliary sample law seen from Bob's target-coordinate question `y`: the conditioned
question vector given Bob's question `y` in coordinate `j`, with an independent fair mask, mapped
to `GeneralRaoSample`. -/
def _root_.Games.Game.generalRaoSampleGivenBobCoord
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    FDist (GeneralRaoSample X Y A n I) :=
  ((G.conditionedRawQuestionsGivenBobCoord n σ I hI j y).prod
      (FDist.iid generalRaoFairBool n)).map fun qv =>
    G.generalRaoSample n σ I j qv.1 qv.2

/-- Rao auxiliary sample law conditioned on the full target-coordinate question pair. -/
def _root_.Games.Game.generalRaoSampleGivenCoordPair
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist (GeneralRaoSample X Y A n I) :=
  ((G.conditionedRawQuestionsGivenCoordPair n σ I hI j xy).prod
      (FDist.iid generalRaoFairBool n)).map fun qv =>
    G.generalRaoSample n σ I j qv.1 qv.2

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice's endpoint law for Rao's variable `A R_{-i}`: the image of
`generalRaoSampleGivenAliceCoord` under `generalRaoARMinusOfSample`. -/
def _root_.Games.Game.generalRaoARMinusGivenAliceCoord
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    FDist (SelectedAnswers A I × GeneralRaoR X Y n) :=
  (G.generalRaoSampleGivenAliceCoord n σ I hI j x).map generalRaoARMinusOfSample

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob's endpoint law for Rao's variable `A R_{-i}`: the image of
`generalRaoSampleGivenBobCoord` under `generalRaoARMinusOfSample`. -/
def _root_.Games.Game.generalRaoARMinusGivenBobCoord
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    FDist (SelectedAnswers A I × GeneralRaoR X Y n) :=
  (G.generalRaoSampleGivenBobCoord n σ I hI j y).map generalRaoARMinusOfSample

omit [DecidableEq X] [DecidableEq Y] in
/-- The true law of Rao's variable `A R_{-i}` given the full question pair `xy` in coordinate
`j`. -/
def _root_.Games.Game.generalRaoARMinusTrueReferenceLaw
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist (SelectedAnswers A I × GeneralRaoR X Y n) :=
  (G.generalRaoSampleGivenCoordPair n σ I hI j xy).map generalRaoARMinusOfSample

omit [DecidableEq X] [DecidableEq Y] in
/-- The finite family of endpoint-local `A R_{-i}` laws for one target coordinate. -/
def _root_.Games.Game.generalRaoARMinusReferenceDistributions
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Finset (FDist (SelectedAnswers A I × GeneralRaoR X Y n)) := by
  classical
  exact
    (Finset.univ.image fun x : X => G.generalRaoARMinusGivenAliceCoord n σ I hI j x) ∪
      (Finset.univ.image fun y : Y => G.generalRaoARMinusGivenBobCoord n σ I hI j y)

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice's endpoint-indexed `A R_{-i}` law as a member of the finite reference family. -/
def _root_.Games.Game.generalRaoARMinusReferenceDA
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist (SelectedAnswers A I × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.generalRaoARMinusGivenAliceCoord n σ I hI j x, ?_⟩
  simp [generalRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob's endpoint-indexed `A R_{-i}` law as a member of the finite reference family. -/
def _root_.Games.Game.generalRaoARMinusReferenceDB
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist (SelectedAnswers A I × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusReferenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.generalRaoARMinusGivenBobCoord n σ I hI j y, ?_⟩
  simp [generalRaoARMinusReferenceDistributions]

omit [DecidableEq X] [DecidableEq Y] in
/-- Weighted endpoint mismatch: the TV distance between Alice's and Bob's endpoint `A R_{-i}`
laws, averaged over the conditioned question pair in coordinate `j`. -/
def _root_.Games.Game.generalRaoARMinusReferenceTvError
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : ℝ :=
  ∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
    FDist.tv
      (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
      (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.generalRaoARMinusReferenceTvError_nonneg
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    0 ≤ G.generalRaoARMinusReferenceTvError n σ I hI j := by
  unfold generalRaoARMinusReferenceTvError
  exact Finset.sum_nonneg (by
    intro xy _hxy
    exact mul_nonneg (NNReal.coe_nonneg _)
      (FDist.tv_nonneg
        (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
        (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val))

/-- Alice's local completion kernel after the value `ζ` of `A R_{-i}` has been
correlated-sampled: the conditional law, given `ζ`, of Alice's completed repeated question view
under `generalRaoSampleGivenAliceCoord`. -/
def _root_.Games.Game.generalRaoARMinusLeftViewKernel
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X)
    (ζ : SelectedAnswers A I × GeneralRaoR X Y n) : FDist (Fin n → X) := by
  classical
  let sample := G.generalRaoSampleGivenAliceCoord n σ I hI j x
  letI : Nonempty (Fin n → X) :=
    FDist.nonempty_of_fdist (sample.map fun ω => G.generalRaoPhi n j x ω)
  exact
    (sample.map fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPhi n j x ω)).condFst ζ

/-- Bob's local completion kernel after the value `ζ` of `A R_{-i}` has been
correlated-sampled: the conditional law, given `ζ`, of Bob's completed repeated question view
under `generalRaoSampleGivenBobCoord`. -/
def _root_.Games.Game.generalRaoARMinusRightViewKernel
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y)
    (ζ : SelectedAnswers A I × GeneralRaoR X Y n) : FDist (Fin n → Y) := by
  classical
  let sample := G.generalRaoSampleGivenBobCoord n σ I hI j y
  letI : Nonempty (Fin n → Y) :=
    FDist.nonempty_of_fdist (sample.map fun ω => G.generalRaoPsi n j y ω)
  exact
    (sample.map fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPsi n j y ω)).condFst ζ

/-- Alice-reference same-sample output for the `A R_{-i}` law followed by local completions. -/
def _root_.Games.Game.generalRaoARMinusAliceCompletionSameSampleOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind fun xy =>
    (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val.bind fun ζ =>
      ((G.generalRaoARMinusLeftViewKernel n σ I hI j xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ I hI j xy.2 ζ)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))

/-- Bob-reference same-sample output for the `A R_{-i}` law followed by local completions. -/
def _root_.Games.Game.generalRaoARMinusBobCompletionSameSampleOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind fun xy =>
    (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val.bind fun ζ =>
      ((G.generalRaoARMinusLeftViewKernel n σ I hI j xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ I hI j xy.2 ζ)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))

/-- The true full-question-pair `A R_{-i}` law followed by the same local completion kernels. -/
def _root_.Games.Game.generalRaoARMinusTrueCompletionSameSampleOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind fun xy =>
    (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy).bind fun ζ =>
      ((G.generalRaoARMinusLeftViewKernel n σ I hI j xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ I hI j xy.2 ζ)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))

omit [DecidableEq X] [DecidableEq Y] in
/-- Replacing Alice's endpoint `A R_{-i}` law by the true full-question-pair law before the local
completions changes the output by at most the weighted Alice endpoint-versus-true `A R_{-i}` TV. -/
theorem _root_.Games.Game.generalRaoARMinusAliceCompletion_trueCompletion_tv_le_arMinus
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.generalRaoARMinusAliceCompletionSameSampleOutput n σ I hI j)
        (G.generalRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      ≤
    ∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy) := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j
  let H : X × Y → SelectedAnswers A I × GeneralRaoR X Y n →
      FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy ζ =>
    ((G.generalRaoARMinusLeftViewKernel n σ I hI j xy.1 ζ).prod
      (G.generalRaoARMinusRightViewKernel n σ I hI j xy.2 ζ)).map fun views =>
        ((xy.1, views.1), (xy.2, views.2))
  let Kleft : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val.bind (H xy)
  let Ktrue : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy).bind (H xy)
  have hbind :
      FDist.tv (Pxy.bind Kleft) (Pxy.bind Ktrue) ≤
        ∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kleft xy) (Ktrue xy) :=
    FDist.tv_bind_kernels_le_sum_tv Pxy Kleft Ktrue
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kleft xy) (Ktrue xy)) ≤
      ∑ xy, (Pxy.p xy : ℝ) *
        FDist.tv
          (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
          (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy) := by
    refine Finset.sum_le_sum ?_
    intro xy _hxy
    exact mul_le_mul_of_nonneg_left
      (FDist.tv_bind_le
        (G.generalRaoARMinusReferenceDA n σ I hI j xy.1).val
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)
        (H xy))
      (NNReal.coe_nonneg _)
  exact le_trans hbind hsum

omit [DecidableEq X] [DecidableEq Y] in
/-- Replacing Bob's endpoint `A R_{-i}` law by the true full-question-pair law before the local
completions changes the output by at most the weighted Bob endpoint-versus-true `A R_{-i}` TV. -/
theorem _root_.Games.Game.generalRaoARMinusBobCompletion_trueCompletion_tv_le_arMinus
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist.tv
        (G.generalRaoARMinusBobCompletionSameSampleOutput n σ I hI j)
        (G.generalRaoARMinusTrueCompletionSameSampleOutput n σ I hI j)
      ≤
    ∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)
        (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j
  let H : X × Y → SelectedAnswers A I × GeneralRaoR X Y n →
      FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy ζ =>
    ((G.generalRaoARMinusLeftViewKernel n σ I hI j xy.1 ζ).prod
      (G.generalRaoARMinusRightViewKernel n σ I hI j xy.2 ζ)).map fun views =>
        ((xy.1, views.1), (xy.2, views.2))
  let Kright : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val.bind (H xy)
  let Ktrue : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy).bind (H xy)
  have hbind :
      FDist.tv (Pxy.bind Kright) (Pxy.bind Ktrue) ≤
        ∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kright xy) (Ktrue xy) :=
    FDist.tv_bind_kernels_le_sum_tv Pxy Kright Ktrue
  have hsum :
      (∑ xy, (Pxy.p xy : ℝ) * FDist.tv (Kright xy) (Ktrue xy)) ≤
      ∑ xy, (Pxy.p xy : ℝ) *
        FDist.tv
          (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)
          (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val := by
    refine Finset.sum_le_sum ?_
    intro xy _hxy
    have htv :=
      FDist.tv_bind_le
        (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val
        (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)
        (H xy)
    rw [FDist.tv_comm
      (G.generalRaoARMinusReferenceDB n σ I hI j xy.2).val
      (G.generalRaoARMinusTrueReferenceLaw n σ I hI j xy)] at htv
    exact mul_le_mul_of_nonneg_left htv (NNReal.coe_nonneg _)
  exact le_trans hbind hsum

end

end

end Games.Rao
