import Games.Rao.General.EmbeddingBudget
import Games.Rao.General.ARMinus.Errors
import Games.Rao.General.Claim30.Embedding
import Games.Rao.General.Variables.LocalProduct

/-!
# Lemma 15 for general games from the three-player Claim 30 sampler

This file derives Lemma 15 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, for arbitrary games from the Claim 30 estimates. If the averaged Alice and
Bob endpoint-versus-true `A R_{-i}` errors are at most `γ₁` and `γ₂` and each protocol has error
`η` with `2γ₁ + 2γ₂ + 2η ≤ 24γ`, then the completed output of the three-player correlated sampler
is within `24γ` of the conditioned view law on average; the true local completion contributes no
error (`generalRaoARMinusTrueIdealError_eq_zero`). Claim 29 adds the remaining `γ` for the change
of question distribution, giving the bound `1 - ε + 25γ` on the averaged conditional winning
probability.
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

/-- If the averaged Alice and Bob endpoint-versus-true `A R_{-i}` errors are at most `γ₁` and `γ₂`
and each protocol has error `η ≥ 0`, then the completed Alice/Bob output of the three-player
Claim 30 sampler is within `2γ₁ + 2γ₂ + 2η` of the conditioned coordinate-view law on average.
The proof compares it with the completed diagonal output, which equals the true
full-question-pair completion and hence the conditioned view law. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTriplePairCompletionOutput_views_tv_le_of_trueReference_bounds
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
            (G.conditionedCoordinateViews n σ S hS j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  let pairClose : Fin n → ℝ := fun j =>
    FDist.tv
      (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
      (G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j))
  let trueIdeal : Fin n → ℝ := fun j =>
    G.generalRaoARMinusTrueIdealError n σ S hS j
  let target : Fin n → ℝ := fun j =>
    FDist.tv
      (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
      (G.conditionedCoordinateViews n σ S hS j)
  have hpoint : ∀ j : Fin n, j ∉ S → target j ≤ pairClose j + trueIdeal j := by
    intro j _hj
    have htri :=
      FDist.tv_triangle
        (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
        (G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j))
        (G.conditionedCoordinateViews n σ S hS j)
    have hdiag :=
      G.generalRaoARMinusTripleTrueDiagonalCompletionOutput_eq_trueCompletion n σ S hS j (P j)
    dsimp [target, pairClose, trueIdeal, generalRaoARMinusTrueIdealError]
    rw [← hdiag]
    exact htri
  have hdom :
      avgOutside S target ≤ avgOutside S (fun j => pairClose j + trueIdeal j) :=
    avgOutside_le_avgOutside_of_forall_le S target (fun j => pairClose j + trueIdeal j)
      hpoint
  have hpair :
      avgOutside S pairClose ≤ 2 * γ₁ + 2 * γ₂ + 2 * η :=
    G.avgOutside_generalRaoARMinusTriplePairCompletionOutput_trueDiagonalCompletion_tv_le_of_trueReference_bounds
      n σ S hS hη P hleft hright
  have htrueAvg : avgOutside S trueIdeal ≤ 0 := by
    exact avgOutside_le_of_forall_le S trueIdeal (by norm_num) (by
      intro j _hj
      dsimp [trueIdeal]
      rw [G.generalRaoARMinusTrueIdealError_eq_zero n σ S hS j])
  have hsum :
      avgOutside S (fun j => pairClose j + trueIdeal j)
        ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
    rw [avgOutside_add]
    nlinarith
  exact le_trans hdom hsum

/-- If `G` has value at most `1 - ε`, the winning probability on `S` is at least
`2^(-γ² (n - |S|))`, and the completed three-player Claim 30 output is within `24γ` of the
conditioned view law on average, then the averaged conditional winning probability over the
coordinates outside `S` is at most `1 - ε + 25γ` (Claim 29 bounds the change of question
distribution by `γ`). -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleCompletion_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hclose :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
              (G.conditionedCoordinateViews n σ S hS j))
        ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  let closeErr : Fin n → ℝ := fun j =>
    FDist.tv
      (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
      (G.conditionedCoordinateViews n σ S hS j)
  let errors : Fin n → ℝ := fun j =>
    FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j) G.q +
      closeErr j
  have havg : avgOutside S errors ≤ 25 * γ :=
    G.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
      n σ S hγ hS hdense closeErr hclose
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
      n σ S hval hS errors havg
      (fun j hj =>
        G.viewEmbedding_of_generalRaoARMinusTripleCompletion n σ S hS j (P j)
          (le_rfl : closeErr j ≤ closeErr j))

/-- Lemma 15 for general games from the Claim 30 components: if `G` has value at most `1 - ε`, the
winning probability on `S` is at least `2^(-γ² (n - |S|))`, the averaged Alice and Bob
endpoint-versus-true `A R_{-i}` errors are at most `γ₁` and `γ₂`, and the protocols have error
`η ≥ 0` with `2γ₁ + 2γ₂ + 2η ≤ 24γ`, then the averaged conditional winning probability is at most
`1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  have hclose :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
              (G.conditionedCoordinateViews n σ S hS j))
        ≤ 24 * γ :=
    le_trans
      (G.avgOutside_generalRaoARMinusTriplePairCompletionOutput_views_tv_le_of_trueReference_bounds
        n σ S hS hη P hleft hright)
      hbudget
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleCompletion_density
      n σ S hval hγ hS hdense P hclose

/-- The statement of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density`
for any `η > 0`, with the three-family correlated-sampling protocols obtained from
`FDist.CorrProtocolApprox.exists_corrProtocolApprox`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density_existsProtocol
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  classical
  let P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η :=
    fun j =>
      Classical.choice
        (FDist.CorrProtocolApprox.exists_corrProtocolApprox
          (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j)
          hη)
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density
      n σ S hval hγ (le_of_lt hη) hS hdense P hleft hright hbudget

end

end

end Games.Rao
