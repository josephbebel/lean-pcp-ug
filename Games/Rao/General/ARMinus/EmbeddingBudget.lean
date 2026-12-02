import Games.Rao.General.EmbeddingBudget
import Games.Rao.General.ARMinus.Embedding

/-!
# Lemma 15 for general games from `A R_{-i}` correlated sampling

This file applies the two-stage `A R_{-i}` correlated-sampling construction of
`Games.Rao.General.ARMinus.Embedding` to the value step for arbitrary games, giving forms of
Lemma 15 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*: if `G`
has value at most `1 - ε` and the winning probability on `S` is at least `2^(-γ² (n - |S|))`, then
the average over `i ∉ S` of the conditional winning probability in coordinate `i` is at most
`1 - ε + 25γ`. Claim 29 bounds the change of question distribution by `γ`; the remaining `24γ`,
for the averaged `A R_{-i}` mismatch and ideal errors, is a hypothesis, which Rao's argument
supplies through the fixed-event estimates of Claim 30.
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

/-- Changes the source of the conditioned-marginal embedding given by an `A R_{-i}`
correlated-sampling protocol back to the base question law `G.q`, adding the TV distance between
the conditioned question marginal in coordinate `i` and `G.q` to the error. -/
def _root_.Games.Game.viewEmbedding_of_generalRaoARMinusProtocol_sameSample
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {η δ ideal : ℝ}
    (P :
      FDist.CorrProtocolApprox
        (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusReferenceDistributions n σ S hS i) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
              (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val +
          η)) ≤ δ)
    (hideal :
      G.generalRaoARMinusIdealErrorLeft n σ S hS i ≤ ideal) :
    Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
        (δ + ideal)) :=
  G.conditionedCoordinateViews_embedding_changeSource n σ S hS i
    (G.embedding_of_generalRaoARMinusProtocol_sameSample n σ S hS i P hmismatch hideal)

/-- Bob-reference source-changed version of
`viewEmbedding_of_generalRaoARMinusProtocol_sameSample`. -/
def _root_.Games.Game.viewEmbedding_of_generalRaoARMinusProtocol_sameSampleRight
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {η δ ideal : ℝ}
    (P :
      FDist.CorrProtocolApprox
        (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusReferenceDistributions n σ S hS i) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
              (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val +
          η)) ≤ δ)
    (hideal :
      G.generalRaoARMinusIdealErrorRight n σ S hS i ≤ ideal) :
    Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
        (δ + ideal)) :=
  G.conditionedCoordinateViews_embedding_changeSource n σ S hS i
    (G.embedding_of_generalRaoARMinusProtocol_sameSampleRight n σ S hS i P hmismatch hideal)

/-- Lemma 15 for general games, Alice reference, with correlated-sampling protocols given for
every coordinate `i ∉ S`: if each protocol's averaged mismatch is at most `δ i`, each
Alice-reference ideal error is at most `ideal i`, and the average of `δ i + ideal i` over `i ∉ S`
is at most `24γ`, then the averaged conditional winning probability is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusProtocols_density
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η δ ideal : Fin n → ℝ)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i) (η i))
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
                (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        G.generalRaoARMinusIdealErrorLeft n σ S hS i ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  let errors : Fin n → ℝ := fun i =>
    FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
      (δ i + ideal i)
  have havg : avgOutside S errors ≤ 25 * γ := by
    exact
      G.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
        n σ S hγ hS hdense (fun i => δ i + ideal i) hcorr
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
      n σ S hval hS errors havg
      (fun i hi =>
        G.viewEmbedding_of_generalRaoARMinusProtocol_sameSample n σ S hS i
          (P i hi) (hmismatch i hi) (hideal i hi))

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusProtocols_density`.
-/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusProtocols_density
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η δ ideal : Fin n → ℝ)
    (P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i) (η i))
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
                (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        G.generalRaoARMinusIdealErrorRight n σ S hS i ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  let errors : Fin n → ℝ := fun i =>
    FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
      (δ i + ideal i)
  have havg : avgOutside S errors ≤ 25 * γ := by
    exact
      G.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
        n σ S hγ hS hdense (fun i => δ i + ideal i) hcorr
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
      n σ S hval hS errors havg
      (fun i hi =>
        G.viewEmbedding_of_generalRaoARMinusProtocol_sameSampleRight n σ S hS i
          (P i hi) (hmismatch i hi) (hideal i hi))

/-- Lemma 15 for general games, Alice reference, with the protocols obtained from the finite
correlated-sampling theorem: if `2 * generalRaoARMinusReferenceTvError + η i ≤ δ i` with
`η i > 0`, the Alice-reference ideal error is at most `ideal i`, and the average of
`δ i + ideal i` over `i ∉ S` is at most `24γ`, then the averaged conditional winning probability is
at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusReferenceEstimates_density
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η δ ideal : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        2 * G.generalRaoARMinusReferenceTvError n σ S hS i + η i ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        G.generalRaoARMinusIdealErrorLeft n σ S hS i ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  classical
  let P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i) (η i) :=
    fun i hi =>
      Classical.choice
        (FDist.CorrProtocolApprox.exists_corrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i)
          (hη i hi))
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusProtocols_density
      n σ S hval hγ hS hdense η δ ideal P
      (fun i hi => by
        rw [G.generalRaoARMinusMismatchSum_eq n σ S hS i (η i)]
        exact hmismatch i hi)
      hideal hcorr

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusReferenceEstimates_density`.
-/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusReferenceEstimates_density
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η δ ideal : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        2 * G.generalRaoARMinusReferenceTvError n σ S hS i + η i ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        G.generalRaoARMinusIdealErrorRight n σ S hS i ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  classical
  let P :
      ∀ i : Fin n, i ∉ S →
        FDist.CorrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i) (η i) :=
    fun i hi =>
      Classical.choice
        (FDist.CorrProtocolApprox.exists_corrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusReferenceDistributions n σ S hS i)
          (hη i hi))
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusProtocols_density
      n σ S hval hγ hS hdense η δ ideal P
      (fun i hi => by
        rw [G.generalRaoARMinusMismatchSum_eq n σ S hS i (η i)]
        exact hmismatch i hi)
      hideal hcorr

end

end

end Games.Rao
