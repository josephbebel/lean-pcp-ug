import Games.Strategy.CorrelatedSampling
import Games.General.CoordinateKernel
import Games.Rao.General.MainLemma

/-!
# Coordinate-view embeddings from correlated sampling (general games)

This file carries out, for an arbitrary game, the step in the proof of Lemma 28 of Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, where the players use the
correlated-sampling protocol of Lemma 19 to sample a common question vector. For a coordinate `i`
outside `S`, Alice samples from the law of the question vector given winning on `S` and her
question `x_i`, Bob from the law given `y_i`, and each keeps the questions of her or his own side.

Given the protocol, a bound on the expected mismatch probability, and a bound on the distance
between the resulting same-sample output and the exact coordinate-view law, we obtain an embedding
of the conditioned coordinate views (`CorrLocalEmbeddingData`, then `Embedding`). Changing the
source from `(X_i, Y_i) | W_S` to the base question law `XY` adds the TV distance bounded by Claim
29. The resulting embeddings feed the value step of `Games.Rao.General.MainLemma`, giving an
average winning probability of at most `1 - ε + 25γ` outside `S`.

Each construction comes in an Alice-reference and a Bob-reference version, according to whether
the ideal same-sample kernel samples the question vector from Alice's or from Bob's conditional
law.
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

/-- The finite family of distributions used for correlated sampling at coordinate `j`: the laws of
the question vector conditioned on winning on `I` and on Alice's coordinate-`j` question being
`x`, for each `x`, together with the laws conditioned on Bob's coordinate-`j` question being `y`. -/
def _root_.Games.Game.referenceDistributions
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Finset (FDist (Fin n → X × Y)) := by
  classical
  exact
    (Finset.univ.image fun x : X => G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x) ∪
      (Finset.univ.image fun y : Y => G.conditionedRawQuestionsGivenBobCoord n σ I hI j y)

/-- The law of the question vector conditioned on winning on `I` and on Alice's coordinate-`j`
question being `x`, as a member of `referenceDistributions`. -/
def _root_.Games.Game.referenceDA
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (x : X) :
    {D : FDist (Fin n → X × Y) // D ∈ G.referenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x, ?_⟩
  simp [referenceDistributions]

/-- The law of the question vector conditioned on winning on `I` and on Bob's coordinate-`j`
question being `y`, as a member of `referenceDistributions`. -/
def _root_.Games.Game.referenceDB
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (y : Y) :
    {D : FDist (Fin n → X × Y) // D ∈ G.referenceDistributions n σ I hI j} := by
  classical
  refine ⟨G.conditionedRawQuestionsGivenBobCoord n σ I hI j y, ?_⟩
  simp [referenceDistributions]

/-- Alice's view of a sampled question vector: its Alice components (her own question `x` is not
used). -/
def _root_.Games.Game.referencePhi
    (_G : Game X Y A B) (n : ℕ)
    (_x : X) (q : Fin n → X × Y) : Fin n → X :=
  qx q

/-- Bob's view of a sampled question vector: its Bob components (his own question `y` is not
used). -/
def _root_.Games.Game.referencePsi
    (_G : Game X Y A B) (n : ℕ)
    (_y : Y) (q : Fin n → X × Y) : Fin n → Y :=
  qy q

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.sameSampleKernel_reference_eq_alice
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    LocalKernel.sameSampleKernel
        (G.referenceDA n σ I hI j)
        (G.referencePhi n)
        (G.referencePsi n) xy =
      G.conditionedAliceReferenceSameSampleKernel n σ I hI j xy := by
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.sameSampleKernelRight_reference_eq_bob
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    LocalKernel.sameSampleKernelRight
        (G.referenceDB n σ I hI j)
        (G.referencePhi n)
        (G.referencePsi n) xy =
      G.conditionedBobReferenceSameSampleKernel n σ I hI j xy := by
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.sameSampleOutput_reference_eq_alice
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (LocalKernel.sameSampleKernel
          (G.referenceDA n σ I hI j)
          (G.referencePhi n)
          (G.referencePsi n)) =
      G.conditionedAliceReferenceSameSampleOutput n σ I hI j := by
  classical
  unfold conditionedAliceReferenceSameSampleOutput
  congr

omit [DecidableEq X] [DecidableEq Y] in
theorem _root_.Games.Game.sameSampleOutput_reference_eq_bob
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (LocalKernel.sameSampleKernelRight
          (G.referenceDB n σ I hI j)
          (G.referencePhi n)
          (G.referencePsi n)) =
      G.conditionedBobReferenceSameSampleOutput n σ I hI j := by
  classical
  unfold conditionedBobReferenceSameSampleOutput
  congr

/-- Alice-reference `CorrLocalEmbeddingData` at coordinate `j`, built from a correlated-sampling
protocol `P` with error `η` on `referenceDistributions`, a bound `δ` on the expectation over
`(x_j, y_j)` of `2 · TV(D_A(x_j), D_B(y_j)) + η`, a bound `ideal` on the TV distance between the
Alice-reference same-sample output and the exact coordinate-view law, and `δ + ideal ≤ ε`. -/
def _root_.Games.Game.correlatedLocalEmbeddingData_of_referenceProtocol
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (Fin n → X × Y)
        (G.referenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedAliceReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε where
  Ω := Fin n → X × Y
  Ds := G.referenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.referenceDA n σ I hI j
  DB := G.referenceDB n σ I hI j
  φ := G.referencePhi n
  ψ := G.referencePsi n
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    rw [G.sameSampleOutput_reference_eq_alice n σ I hI j]
    exact hideal
  total_le := htotal

/-- Bob-reference version of `correlatedLocalEmbeddingData_of_referenceProtocol`: the `ideal`
bound is for the Bob-reference same-sample output. -/
def _root_.Games.Game.correlatedLocalEmbeddingDataRight_of_referenceProtocol
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (P :
      FDist.CorrProtocolApprox.{_, _} (Fin n → X × Y)
        (G.referenceDistributions n σ I hI j) η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedBobReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε where
  Ω := Fin n → X × Y
  Ds := G.referenceDistributions n σ I hI j
  η := η
  P := P
  DA := G.referenceDA n σ I hI j
  DB := G.referenceDB n σ I hI j
  φ := G.referencePhi n
  ψ := G.referencePsi n
  delta := δ
  ideal := ideal
  mismatch_le := hmismatch
  ideal_le := by
    rw [G.sameSampleOutput_reference_eq_bob n σ I hI j]
    exact hideal
  total_le := htotal

/-- Alice-reference `CorrLocalEmbeddingData` at coordinate `j` from the mismatch and ideal bounds
alone, for any `η > 0`: the protocol is the one given by the correlated-sampling theorem
`FDist.CorrProtocolApprox.exists_corrProtocolApprox`. This is the step in the proof of Lemma 28
where Lemma 19 is applied to the finite family `referenceDistributions`. -/
def _root_.Games.Game.correlatedLocalEmbeddingData_of_referenceEstimates
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (hη : 0 < η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedAliceReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε := by
  classical
  let P : FDist.CorrProtocolApprox (Fin n → X × Y)
      (G.referenceDistributions n σ I hI j) η :=
    Classical.choice
      (FDist.CorrProtocolApprox.exists_corrProtocolApprox
        (Fin n → X × Y) (G.referenceDistributions n σ I hI j) hη)
  exact
    G.correlatedLocalEmbeddingData_of_referenceProtocol n σ I hI j P
      hmismatch hideal htotal

/-- Bob-reference version of `correlatedLocalEmbeddingData_of_referenceEstimates`. -/
def _root_.Games.Game.correlatedLocalEmbeddingDataRight_of_referenceEstimates
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    {η δ ideal ε : ℝ}
    (hη : 0 < η)
    (hmismatch :
      (∑ xy, (((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).p xy : ℝ) *
        (2 *
            FDist.tv
              (G.referenceDA n σ I hI j xy.1).val
              (G.referenceDB n σ I hI j xy.2).val +
          η)) ≤ δ)
    (hideal :
      FDist.tv
        (G.conditionedBobReferenceSameSampleOutput n σ I hI j)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ideal)
    (htotal : δ + ideal ≤ ε) :
    LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
      X Y (Fin n → X) (Fin n → Y)
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViewKernelOutput n σ I hI j) ε := by
  classical
  let P : FDist.CorrProtocolApprox (Fin n → X × Y)
      (G.referenceDistributions n σ I hI j) η :=
    Classical.choice
      (FDist.CorrProtocolApprox.exists_corrProtocolApprox
        (Fin n → X × Y) (G.referenceDistributions n σ I hI j) hη)
  exact
    G.correlatedLocalEmbeddingDataRight_of_referenceProtocol n σ I hI j P
      hmismatch hideal htotal

/-- Alice-reference data with error `ε` gives an embedding, over the coordinate-`i` question law
conditioned on winning on `S`, of the conditioned coordinate views with error `ε`. -/
def _root_.Games.Game.conditionedMarginalViewEmbedding_of_corrLocalEmbeddingData
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {ε : ℝ}
    (D :
      LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
        X Y (Fin n → X) (Fin n → Y)
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViewKernelOutput n σ S hS i) ε) :
    Embedding
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      (G.conditionedCoordinateViews n σ S hS i) ε := by
  let K := D.toKernel
  exact G.conditionedCoordinateViews_embedding_of_kernelOutput_close n σ S hS i
    K.val K.property

/-- Bob-reference data with error `ε` gives an embedding, over the coordinate-`i` question law
conditioned on winning on `S`, of the conditioned coordinate views with error `ε`. -/
def _root_.Games.Game.conditionedMarginalViewEmbedding_of_rightCorrLocalEmbeddingData
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {ε : ℝ}
    (D :
      LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
        X Y (Fin n → X) (Fin n → Y)
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViewKernelOutput n σ S hS i) ε) :
    Embedding
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
      (G.conditionedCoordinateViews n σ S hS i) ε := by
  let K := D.toKernel
  exact G.conditionedCoordinateViews_embedding_of_kernelOutput_close n σ S hS i
    K.val K.property

/-- Alice-reference data with error `ε` gives an embedding of the conditioned coordinate views over
the base question law `G.q`, with error `TV((X_i, Y_i) | W_S, G.q) + ε`. Claim 29 bounds the first
term on average over `i ∉ S`. -/
def _root_.Games.Game.viewEmbedding_of_corrLocalEmbeddingData
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {ε : ℝ}
    (D :
      LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
        X Y (Fin n → X) (Fin n → Y)
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViewKernelOutput n σ S hS i) ε) :
    Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q + ε) :=
  G.conditionedCoordinateViews_embedding_changeSource n σ S hS i
    (G.conditionedMarginalViewEmbedding_of_corrLocalEmbeddingData n σ S hS i D)

/-- Bob-reference version of `viewEmbedding_of_corrLocalEmbeddingData`. -/
def _root_.Games.Game.viewEmbedding_of_rightCorrLocalEmbeddingData
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {ε : ℝ}
    (D :
      LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
        X Y (Fin n → X) (Fin n → Y)
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        (G.conditionedCoordinateViewKernelOutput n σ S hS i) ε) :
    Embedding G.q (G.conditionedCoordinateViews n σ S hS i)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q + ε) :=
  G.conditionedCoordinateViews_embedding_changeSource n σ S hS i
    (G.conditionedMarginalViewEmbedding_of_rightCorrLocalEmbeddingData n σ S hS i D)

/-- If `G.value ≤ 1 - ε`, every coordinate `i ∉ S` has Alice-reference data with error
`corrErrors i`, and the average outside `S` of `TV((X_i, Y_i) | W_S, G.q) + corrErrors i` is at
most `25γ`, then the average outside `S` of the probability of winning coordinate `i` given
winning on `S` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_corrLocalEmbeddingData
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (corrErrors : Fin n → ℝ)
    (havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingData.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (corrErrors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  let totalErrors : Fin n → ℝ := fun i =>
    FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
      corrErrors i
  have havg' : avgOutside S totalErrors ≤ 25 * γ := by
    simpa [totalErrors] using havg
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
      n σ S hval hS totalErrors havg'
      (fun i hi => G.viewEmbedding_of_corrLocalEmbeddingData n σ S hS i (hdata i hi))

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_corrLocalEmbeddingData`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightCorrLocalEmbeddingData
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (corrErrors : Fin n → ℝ)
    (havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ)
    (hdata :
      ∀ i : Fin n, i ∉ S →
        LocalKernel.CorrLocalEmbeddingDataRight.{max uX uY, max uX uY}
          X Y (Fin n → X) (Fin n → Y)
          ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
          (G.conditionedCoordinateViewKernelOutput n σ S hS i)
          (corrErrors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  let totalErrors : Fin n → ℝ := fun i =>
    FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
      corrErrors i
  have havg' : avgOutside S totalErrors ≤ 25 * γ := by
    simpa [totalErrors] using havg
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
      n σ S hval hS totalErrors havg'
      (fun i hi => G.viewEmbedding_of_rightCorrLocalEmbeddingData n σ S hS i (hdata i hi))

/-- The bound `1 - ε + 25γ` on the average outside `S` of the probability of winning coordinate `i`
given winning on `S`, from per-coordinate mismatch bounds `δ i` (with protocol errors `η i > 0`),
Alice-reference ideal bounds `ideal i`, `δ i + ideal i ≤ corrErrors i`, and the averaged bound
`25γ` on `TV((X_i, Y_i) | W_S, G.q) + corrErrors i`. The protocols come from the correlated-sampling
theorem. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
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
    (havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ :=
  G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_corrLocalEmbeddingData
    n σ S hval hS corrErrors havg
    (fun i hi =>
      G.correlatedLocalEmbeddingData_of_referenceEstimates n σ S hS i
        (hη i hi) (hmismatch i hi) (hideal i hi) (htotal i hi))

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_referenceEstimates`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightReferenceEstimates
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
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
    (havg :
      avgOutside S
        (fun i =>
          FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q +
            corrErrors i) ≤
        25 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ :=
  G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightCorrLocalEmbeddingData
    n σ S hval hS corrErrors havg
    (fun i hi =>
      G.correlatedLocalEmbeddingDataRight_of_referenceEstimates n σ S hS i
        (hη i hi) (hmismatch i hi) (hideal i hi) (htotal i hi))

end

end

end Games.Rao
