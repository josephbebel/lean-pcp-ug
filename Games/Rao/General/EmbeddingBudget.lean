import Games.Rao.General.EmbeddingConstruction
import Games.Rao.General.QuestionMovement

/-!
# The `25γ` error bound in the general-game main lemma

In the proof of Lemma 28 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound* (page 19), Claim 30 and the correlated-sampling step give an average error of `24γ` for the
jointly sampled coordinate views, and Claim 29 adds `γ` for changing the question law from
`(X_i, Y_i) | W_S` back to the base law `XY`. This file adds the two estimates, under the density
hypothesis `2^{-γ²(n - |S|)} ≤ Pr[W_S]`, and combines the sum with the embedding construction of
`Games.Rao.General.EmbeddingConstruction`: if `G.value ≤ 1 - ε`, the average outside `S` of the
probability of winning coordinate `i` given `W_S` is at most `1 - ε + 25γ`, as in Lemma 15.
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

omit [DecidableEq X] [DecidableEq Y] in
/-- If `0 ≤ γ`, `2^{-γ²(n - |S|)} ≤ Pr[W_S]` and `corrErrors` averages to at most `24γ` outside
`S`, then `TV((X_i, Y_i) | W_S, G.q) + corrErrors i` averages to at most `25γ` outside `S`; the
TV term contributes `γ` by Claim 29. -/
theorem _root_.Games.Game.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (corrErrors : Fin n → ℝ)
    (hcorr : avgOutside S corrErrors ≤ 24 * γ) :
    avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i)
      ≤ 25 * γ := by
  have htv :
      avgOutside S
          (fun i =>
            FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q)
        ≤ γ := by
    exact G.avgOutside_conditionedQuestionCoordTv_le_beta n σ S hγ hS hdense
  rw [avgOutside_add]
  linarith

/-- Alice-reference form of the bound in Lemma 15: if `G.value ≤ 1 - ε`, `0 ≤ γ`,
`2^{-γ²(n - |S|)} ≤ Pr[W_S]`, and for each `i ∉ S` the mismatch bound `δ i` (with protocol error
`η i > 0`) and the Alice-reference ideal bound `ideal i` satisfy `δ i + ideal i ≤ corrErrors i`,
where `corrErrors` averages to at most `24γ` outside `S`, then the average outside `S` of the
probability of winning coordinate `i` given `W_S` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density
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
    (η δ ideal corrErrors : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.referenceDA n σ S hS i xy.1).val
                (G.referenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        FDist.tv
          (G.conditionedAliceReferenceSameSampleOutput n σ S hS i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i) ≤ ideal i)
    (htotal : ∀ i : Fin n, i ∉ S → δ i + ideal i ≤ corrErrors i)
    (hcorr : avgOutside S corrErrors ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  have havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ :=
    G.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
      n σ S hγ hS hdense corrErrors hcorr
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates
      n σ S hval hS η δ ideal corrErrors hη hmismatch hideal htotal havg

/-- Version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density`
with `corrErrors i = δ i + ideal i`: the hypothesis is that `δ i + ideal i` averages to at most
`24γ` outside `S`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density_total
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
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.referenceDA n σ S hS i xy.1).val
                (G.referenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        FDist.tv
          (G.conditionedAliceReferenceSameSampleOutput n σ S hS i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i) ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ :=
  G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density
    n σ S hval hγ hS hdense η δ ideal (fun i => δ i + ideal i) hη hmismatch hideal
    (fun _ _ => le_rfl)
    hcorr

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density`.
-/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightReferenceEstimates_density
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
    (η δ ideal corrErrors : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hmismatch :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.referenceDA n σ S hS i xy.1).val
                (G.referenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        FDist.tv
          (G.conditionedBobReferenceSameSampleOutput n σ S hS i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i) ≤ ideal i)
    (htotal : ∀ i : Fin n, i ∉ S → δ i + ideal i ≤ corrErrors i)
    (hcorr : avgOutside S corrErrors ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  have havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ :=
    G.avgOutside_sourceChange_plus_corrErrors_le_25gamma_of_density
      n σ S hγ hS hdense corrErrors hcorr
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightReferenceEstimates
      n σ S hval hS η δ ideal corrErrors hη hmismatch hideal htotal havg

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates_density_total`.
-/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightReferenceEstimates_density_total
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
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          (2 *
              FDist.tv
                (G.referenceDA n σ S hS i xy.1).val
                (G.referenceDB n σ S hS i xy.2).val +
            η i)) ≤ δ i)
    (hideal :
      ∀ i : Fin n, i ∉ S →
        FDist.tv
          (G.conditionedBobReferenceSameSampleOutput n σ S hS i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i) ≤ ideal i)
    (hcorr : avgOutside S (fun i => δ i + ideal i) ≤ 24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ :=
  G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightReferenceEstimates_density
    n σ S hval hγ hS hdense η δ ideal (fun i => δ i + ideal i) hη hmismatch hideal
    (fun _ _ => le_rfl)
    hcorr

end

end

end Games.Rao
