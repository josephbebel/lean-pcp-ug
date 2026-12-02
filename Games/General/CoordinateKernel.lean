import Probability.FDist.Disintegration
import Games.General.CoordinateEmbedding

/-!
# Coordinate-view kernels for arbitrary games

Rao's embedding construction first compares local ways to sample the repeated-question views,
then turns those comparisons into embeddings of the conditioned coordinate-view distribution.
This file provides, for arbitrary finite games, the disintegrations this needs: the exact
conditional law of the full views given the coordinate-`j` question pair
(`conditionedCoordinateViewKernel`), the Alice- and Bob-reference kernels that resample the
repeated questions from one prover's conditional law, the fact that a local kernel close to the
exact one gives an embedding, and the change of base distribution from the conditioned
coordinate-question marginal back to the original question law
(`conditionedCoordinateViews_embedding_changeSource`).
-/

namespace Games

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

/-- The conditioned coordinate-view distribution, arranged as the coordinate-`j` question pair
together with the full Alice/Bob views. -/
def conditionedCoordinateViewPayload
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, qy q j), (qx q, qy q))

/-- The conditioned raw question vector, paired with Alice's coordinate-`j` question. -/
def conditionedRawQuestionsWithAliceCoord
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (X × (Fin n → X × Y)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q => (qx q j, q)

/-- The conditioned raw question vector, paired with Bob's coordinate-`j` question. -/
def conditionedRawQuestionsWithBobCoord
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (Y × (Fin n → X × Y)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q => (qy q j, q)

/-- Conditional law of the raw question vector given Alice's coordinate-`j` question. -/
def conditionedRawQuestionsGivenAliceCoord
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : X → FDist (Fin n → X × Y) := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  letI : Nonempty (Fin n → X × Y) := hQ
  exact fun x => (G.conditionedRawQuestionsWithAliceCoord n σ I hI j).condFst x

/-- Conditional law of the raw question vector given Bob's coordinate-`j` question. -/
def conditionedRawQuestionsGivenBobCoord
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Y → FDist (Fin n → X × Y) := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  letI : Nonempty (Fin n → X × Y) := hQ
  exact fun y => (G.conditionedRawQuestionsWithBobCoord n σ I hI j).condFst y

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateViewPayload_map_questions
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViewPayload n σ I hI j).map Prod.fst =
      (G.conditionedQuestionsOnWins n σ I hI).map (fun q => q j) := by
  classical
  unfold conditionedCoordinateViewPayload
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateViews_eq_payload_map
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateViews n σ I hI j =
      (G.conditionedCoordinateViewPayload n σ I hI j).map
        (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateViewPayload
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] in
/-- Alice-reference same-sample ideal kernel: after seeing `(x, y)`, sample a raw repeated
question vector from Alice's conditional law given `x`, then reveal both local views. -/
def conditionedAliceReferenceSameSampleKernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedRawQuestionsGivenAliceCoord n σ I hI j xy.1).map fun q =>
    ((xy.1, qx q), (xy.2, qy q))

omit [DecidableEq X] [DecidableEq Y] in
/-- Bob-reference same-sample ideal kernel: after seeing `(x, y)`, sample a raw repeated question
vector from Bob's conditional law given `y`, then reveal both local views. -/
def conditionedBobReferenceSameSampleKernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedRawQuestionsGivenBobCoord n σ I hI j xy.2).map fun q =>
    ((xy.1, qx q), (xy.2, qy q))

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedAliceReferenceSameSampleKernel_map_questions
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    (G.conditionedAliceReferenceSameSampleKernel n σ I hI j xy).map
        (fun z => (z.1.1, z.2.1)) =
      FDist.pure xy := by
  classical
  unfold conditionedAliceReferenceSameSampleKernel
  rw [FDist.map_map]
  exact FDist.map_const _ xy

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedBobReferenceSameSampleKernel_map_questions
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    (G.conditionedBobReferenceSameSampleKernel n σ I hI j xy).map
        (fun z => (z.1.1, z.2.1)) =
      FDist.pure xy := by
  classical
  unfold conditionedBobReferenceSameSampleKernel
  rw [FDist.map_map]
  exact FDist.map_const _ xy

/-- Output distribution obtained by first sampling the conditioned coordinate question pair and
then the Alice-reference same-sample ideal kernel. -/
def conditionedAliceReferenceSameSampleOutput
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (G.conditionedAliceReferenceSameSampleKernel n σ I hI j)

/-- Output distribution obtained by first sampling the conditioned coordinate question pair and
then the Bob-reference same-sample ideal kernel. -/
def conditionedBobReferenceSameSampleOutput
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (G.conditionedBobReferenceSameSampleKernel n σ I hI j)

/-- Conditional law of the full Alice/Bob views given the coordinate question pair.  This is a
global Markov kernel; the local embedding construction approximates it by shared randomness. -/
def conditionedCoordinateViewKernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : X × Y → FDist ((Fin n → X) × (Fin n → Y)) := by
  classical
  have hXY : Nonempty (X × Y) := FDist.nonempty_of_fdist G.q
  letI : Nonempty X := ⟨hXY.some.1⟩
  letI : Nonempty Y := ⟨hXY.some.2⟩
  exact fun xy => (G.conditionedCoordinateViewPayload n σ I hI j).condFst xy

/-- Output distribution of the exact global conditional coordinate-view kernel. -/
def conditionedCoordinateViewKernelOutput
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (fun xy =>
      (G.conditionedCoordinateViewKernel n σ I hI j xy).map
        fun views => ((xy.1, views.1), (xy.2, views.2)))

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateViewPayload_bind_kernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedCoordinateViewPayload n σ I hI j).map Prod.fst).bind
        (fun xy =>
          (G.conditionedCoordinateViewKernel n σ I hI j xy).map fun views => (xy, views)) =
      G.conditionedCoordinateViewPayload n σ I hI j := by
  classical
  have hXY : Nonempty (X × Y) := FDist.nonempty_of_fdist G.q
  let : Nonempty X := ⟨hXY.some.1⟩
  let : Nonempty Y := ⟨hXY.some.2⟩
  unfold conditionedCoordinateViewKernel
  exact FDist.bind_fst_condFst (G.conditionedCoordinateViewPayload n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateViews_bind_kernel
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
        (fun xy =>
          (G.conditionedCoordinateViewKernel n σ I hI j xy).map
            fun views => ((xy.1, views.1), (xy.2, views.2))) =
      G.conditionedCoordinateViews n σ I hI j := by
  classical
  let payload := G.conditionedCoordinateViewPayload n σ I hI j
  let pack : (X × Y) × ((Fin n → X) × (Fin n → Y)) →
      (X × (Fin n → X)) × (Y × (Fin n → Y)) :=
    fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hpayload := G.conditionedCoordinateViewPayload_bind_kernel n σ I hI j
  have hmap := congrArg (fun μ : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y))) =>
    μ.map pack) hpayload
  change (((G.conditionedCoordinateViewPayload n σ I hI j).map Prod.fst).bind
      (fun xy =>
        (G.conditionedCoordinateViewKernel n σ I hI j xy).map fun views => (xy, views))).map
        pack =
      (G.conditionedCoordinateViewPayload n σ I hI j).map pack at hmap
  rw [FDist.map_bind] at hmap
  have hleft :
      ((G.conditionedCoordinateViewPayload n σ I hI j).map Prod.fst).bind
          (fun xy =>
            ((G.conditionedCoordinateViewKernel n σ I hI j xy).map fun views => (xy, views)).map
              pack) =
        ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
          (fun xy =>
            (G.conditionedCoordinateViewKernel n σ I hI j xy).map
              fun views => ((xy.1, views.1), (xy.2, views.2))) := by
    rw [G.conditionedCoordinateViewPayload_map_questions n σ I hI j]
    congr
    funext xy
    rw [FDist.map_map]
  have hright :
      (G.conditionedCoordinateViewPayload n σ I hI j).map pack =
        G.conditionedCoordinateViews n σ I hI j := by
    rw [← G.conditionedCoordinateViews_eq_payload_map n σ I hI j]
  rw [hleft, hright] at hmap
  exact hmap

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateViewKernelOutput_eq_views
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateViewKernelOutput n σ I hI j =
      G.conditionedCoordinateViews n σ I hI j := by
  exact G.conditionedCoordinateViews_bind_kernel n σ I hI j

/-- A local kernel whose output (from the conditioned coordinate-question marginal) is within
total variation `ε` of the exact conditional coordinate-view kernel's output gives an embedding of
the conditioned coordinate views over that marginal, with error `ε`. -/
def conditionedCoordinateViews_embedding_of_kernelOutput_close
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    {ε : ℝ}
    (hclose :
      FDist.tv
        (LocalKernel.output
          ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) K)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ε) :
    Embedding
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViews n σ I hI j) ε := by
  refine Embedding.of_kernel K ?_
  rw [← G.conditionedCoordinateViewKernelOutput_eq_views n σ I hI j]
  exact hclose

/-- If the coordinate-view distribution embeds over its own conditioned coordinate-question
marginal, it embeds over the original game question distribution with the marginal TV distance
added to the error. -/
def conditionedCoordinateViews_embedding_changeSource
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h :
      Embedding
        ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
        (G.conditionedCoordinateViews n σ I hI j) ε) :
    Embedding G.q (G.conditionedCoordinateViews n σ I hI j)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q + ε) := by
  exact h.changeSource (by rw [FDist.tv_comm])

end Game

end

end Games
