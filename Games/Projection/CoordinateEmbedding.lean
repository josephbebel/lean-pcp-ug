import Probability.FDist.Iid
import Probability.FDist.Disintegration
import Games.Projection.Conditioned
import Games.Projection.EmbeddingValue

/-!
# Coordinate transcript embeddings

For a strategy `σ` of the repeated projection game `G^n`, a set `I` of coordinates and a
coordinate `j`, this file defines the single-game transcript of coordinate `j` (questions and
answers) under the question law conditioned on winning `I`, and the richer distribution of the
coordinate-`j` questions together with the provers' full question tuples.

An `Embedding` of a target distribution over the base question law `G.q` with error `ε` is a
local shared-randomness kernel whose output is `ε`-close in total variation to the target.  If
the coordinate transcript (or the coordinate views) embeds with error `ε`, then
`Pr[win j | win I] ≤ value(G) + ε` (`conditionedCoordinateWinProb_le_value_add_error`), and
hence `Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]`
(`rawWinsOnProb_insert_le_value_add_error_mul`), the inductive step of the Rao/Holenstein
parallel repetition argument.  The file also gives the disintegrations of the conditioned
question law over one prover's coordinate question, which define the reference kernels used to
construct such embeddings.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

local instance coordinateTranscriptWinsDecidable (G : ProjectionGame X Y A B) :
    DecidablePred G.transcriptWins := by
  classical
  exact Classical.decPred G.transcriptWins

/-- The `j`th single-game transcript induced by a repeated strategy under conditioning. -/
def conditionedCoordinateTranscript
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × A) × (Y × B)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, σ.1 (qx q) j), (qy q j, σ.2 (qy q) j))

/-- The `j`th coordinate question together with the full local views induced by conditioning on
already-won coordinates.  This is the richer distribution Rao embeds before postprocessing the
local views through the repeated strategy. -/
def conditionedCoordinateViews
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, qx q), (qy q j, qy q))

/-- The same coordinate-view target, arranged as a coordinate question pair together with the
full Alice/Bob views.  This product form is convenient for finite disintegration over the
coordinate question pair. -/
def conditionedCoordinateViewPayload
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, qy q j), (qx q, qy q))

/-- The conditioned raw question vector, paired with Alice's coordinate-`j` question. -/
def conditionedRawQuestionsWithAliceCoord
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (X × (Fin n → X × Y)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q => (qx q j, q)

/-- The conditioned raw question vector, paired with Bob's coordinate-`j` question. -/
def conditionedRawQuestionsWithBobCoord
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (Y × (Fin n → X × Y)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q => (qy q j, q)

/-- Conditional law of the raw question vector given Alice's coordinate-`j` question. -/
def conditionedRawQuestionsGivenAliceCoord
    (G : ProjectionGame X Y A B) (n : ℕ)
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
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Y → FDist (Fin n → X × Y) := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  letI : Nonempty (Fin n → X × Y) := hQ
  exact fun y => (G.conditionedRawQuestionsWithBobCoord n σ I hI j).condFst y

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViewPayload_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViewPayload n σ I hI j).map Prod.fst =
      (G.conditionedQuestionsOnWins n σ I hI).map (fun q => q j) := by
  classical
  unfold conditionedCoordinateViewPayload
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViews_eq_payload_map
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateViews n σ I hI j =
      (G.conditionedCoordinateViewPayload n σ I hI j).map
        (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateViewPayload
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedRawQuestionsWithAliceCoord_map_coord
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawQuestionsWithAliceCoord n σ I hI j).map Prod.fst =
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).map Prod.fst := by
  classical
  unfold conditionedRawQuestionsWithAliceCoord qx
  rw [FDist.map_map, FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedRawQuestionsWithBobCoord_map_coord
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawQuestionsWithBobCoord n σ I hI j).map Prod.fst =
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).map Prod.snd := by
  classical
  unfold conditionedRawQuestionsWithBobCoord qy
  rw [FDist.map_map, FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Disintegration of the conditioned raw question vector over Alice's coordinate question. -/
theorem conditionedRawQuestionsWithAliceCoord_bind_kernel
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedRawQuestionsWithAliceCoord n σ I hI j).map Prod.fst).bind
        (fun x =>
          (G.conditionedRawQuestionsGivenAliceCoord n σ I hI j x).map fun q => (x, q)) =
      G.conditionedRawQuestionsWithAliceCoord n σ I hI j := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  let : Nonempty (Fin n → X × Y) := hQ
  unfold conditionedRawQuestionsGivenAliceCoord
  exact FDist.bind_fst_condFst (G.conditionedRawQuestionsWithAliceCoord n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Disintegration of the conditioned raw question vector over Bob's coordinate question. -/
theorem conditionedRawQuestionsWithBobCoord_bind_kernel
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedRawQuestionsWithBobCoord n σ I hI j).map Prod.fst).bind
        (fun y =>
          (G.conditionedRawQuestionsGivenBobCoord n σ I hI j y).map fun q => (y, q)) =
      G.conditionedRawQuestionsWithBobCoord n σ I hI j := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ I hI)
  let : Nonempty (Fin n → X × Y) := hQ
  unfold conditionedRawQuestionsGivenBobCoord
  exact FDist.bind_fst_condFst (G.conditionedRawQuestionsWithBobCoord n σ I hI j)

/-- Alice-reference same-sample ideal kernel: after seeing `(x, y)`, sample a raw repeated
question vector from Alice's conditional law given `x`, then give both provers the corresponding
local views. -/
def conditionedAliceReferenceSameSampleKernel
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedRawQuestionsGivenAliceCoord n σ I hI j xy.1).map fun q =>
    ((xy.1, qx q), (xy.2, qy q))

/-- Bob-reference same-sample ideal kernel: after seeing `(x, y)`, sample a raw repeated question
vector from Bob's conditional law given `y`, then give both provers the corresponding local views.
-/
def conditionedBobReferenceSameSampleKernel
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedRawQuestionsGivenBobCoord n σ I hI j xy.2).map fun q =>
    ((xy.1, qx q), (xy.2, qy q))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedAliceReferenceSameSampleKernel_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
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

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedBobReferenceSameSampleKernel_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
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
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (G.conditionedAliceReferenceSameSampleKernel n σ I hI j)

/-- Output distribution obtained by first sampling the conditioned coordinate question pair and
then the Bob-reference same-sample ideal kernel. -/
def conditionedBobReferenceSameSampleOutput
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (G.conditionedBobReferenceSameSampleKernel n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedAliceReferenceSameSampleOutput_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedAliceReferenceSameSampleOutput n σ I hI j).map
        (fun z => (z.1.1, z.2.1)) =
      (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j := by
  classical
  unfold conditionedAliceReferenceSameSampleOutput
  rw [FDist.map_bind]
  have hkernel :
      (fun xy : X × Y =>
        (G.conditionedAliceReferenceSameSampleKernel n σ I hI j xy).map
          (fun z => (z.1.1, z.2.1))) = fun xy => FDist.pure xy := by
    funext xy
    exact G.conditionedAliceReferenceSameSampleKernel_map_questions n σ I hI j xy
  rw [hkernel]
  rw [FDist.bind_pure]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedBobReferenceSameSampleOutput_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedBobReferenceSameSampleOutput n σ I hI j).map
        (fun z => (z.1.1, z.2.1)) =
      (G.conditionedQuestionsOnWins n σ I hI).map fun q => q j := by
  classical
  unfold conditionedBobReferenceSameSampleOutput
  rw [FDist.map_bind]
  have hkernel :
      (fun xy : X × Y =>
        (G.conditionedBobReferenceSameSampleKernel n σ I hI j xy).map
          (fun z => (z.1.1, z.2.1))) = fun xy => FDist.pure xy := by
    funext xy
    exact G.conditionedBobReferenceSameSampleKernel_map_questions n σ I hI j xy
  rw [hkernel]
  rw [FDist.bind_pure]

/-- Conditional law of the full Alice/Bob views given the coordinate question pair.  This is a
global Markov kernel serving as a comparison target for approximately local shared-randomness
kernels. -/
def conditionedCoordinateViewKernel
    (G : ProjectionGame X Y A B) (n : ℕ)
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
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j).bind
    (fun xy =>
      (G.conditionedCoordinateViewKernel n σ I hI j xy).map
        fun views => ((xy.1, views.1), (xy.2, views.2)))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViewPayload_bind_kernel
    (G : ProjectionGame X Y A B) (n : ℕ)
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

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViews_bind_kernel
    (G : ProjectionGame X Y A B) (n : ℕ)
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

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViewKernelOutput_eq_views
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateViewKernelOutput n σ I hI j =
      G.conditionedCoordinateViews n σ I hI j := by
  exact G.conditionedCoordinateViews_bind_kernel n σ I hI j

omit [DecidableEq A] in
/-- A local kernel whose output is close to the exact global conditional coordinate-view kernel
witnesses a conditioned-marginal coordinate-view embedding. -/
def conditionedCoordinateViews_embedding_of_kernelOutput_close
    (G : ProjectionGame X Y A B) (n : ℕ)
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

omit [DecidableEq A] in
/-- `conditionedCoordinateViews_embedding_of_kernelOutput_close` with error `19·tv + 80β`, where
`tv` is the total-variation distance between the conditioned coordinate-`j` question marginal
and `G.q`; this is the form of the error in Rao's main lemma. -/
def conditionedCoordinateViews_embedding_of_kernelOutput_close_linear
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    {β : ℝ}
    (hclose :
      FDist.tv
        (LocalKernel.output
          ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) K)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j)
        ≤
          19 *
              FDist.tv
                ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
                G.q +
            80 * β) :
    Embedding
      ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
      (G.conditionedCoordinateViews n σ I hI j)
      (19 *
          FDist.tv
            ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
            G.q +
        80 * β) :=
  G.conditionedCoordinateViews_embedding_of_kernelOutput_close n σ I hI j K hclose

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateTranscript_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateTranscript n σ I hI j).map
        (fun z => (z.1.1, z.2.1)) =
      (G.conditionedQuestionsOnWins n σ I hI).map (fun q => q j) := by
  classical
  unfold conditionedCoordinateTranscript
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViews_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViews n σ I hI j).map
        (fun z => (z.1.1, z.2.1)) =
      (G.conditionedQuestionsOnWins n σ I hI).map (fun q => q j) := by
  classical
  unfold conditionedCoordinateViews
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Postprocessing embedded local views by the repeated strategy gives the coordinate transcript. -/
theorem conditionedCoordinateViews_map_strategy_eq_transcript
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViews n σ I hI j).map
        (fun z => ((z.1.1, σ.1 z.1.2 j), (z.2.1, σ.2 z.2.2 j))) =
      G.conditionedCoordinateTranscript n σ I hI j := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateTranscript
  rw [FDist.map_map]

omit [DecidableEq A] in
/-- If the coordinate-view distribution embeds over its own conditioned coordinate-question
marginal, it embeds over the original game question distribution with the marginal TV distance
added to the error. -/
def conditionedCoordinateViews_embedding_changeSource
    (G : ProjectionGame X Y A B) (n : ℕ)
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

omit [DecidableEq A] in
/-- `conditionedCoordinateViews_embedding_changeSource` with linear errors: an embedding with
error `19·tv + 80β` over the conditioned coordinate-`j` question marginal gives an embedding over
`G.q` with error `20·tv + 80β`, where `tv` is the total-variation distance between the two
question laws. -/
def conditionedCoordinateViews_embedding_changeSource_linear
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {β : ℝ}
    (h :
      Embedding
        ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
        (G.conditionedCoordinateViews n σ I hI j)
        (19 *
            FDist.tv
              ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
              G.q +
          80 * β)) :
    Embedding G.q (G.conditionedCoordinateViews n σ I hI j)
      (20 *
          FDist.tv
            ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j)
            G.q +
        80 * β) := by
  let tvErr : ℝ :=
    FDist.tv ((G.conditionedQuestionsOnWins n σ I hI).map fun q => q j) G.q
  have hsrc :=
    G.conditionedCoordinateViews_embedding_changeSource n σ I hI j h
  exact hsrc.weaken (by
    change tvErr + (19 * tvErr + 80 * β) ≤ 20 * tvErr + 80 * β
    ring_nf
    exact le_rfl)

omit [DecidableEq A] in
/-- An embedding of the richer coordinate-view distribution postprocesses to an embedding of the
coordinate answer transcript. -/
def conditionedCoordinateTranscript_embedding_of_view_embedding
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε) :
    Embedding G.q (G.conditionedCoordinateTranscript n σ I hI j) ε := by
  let hpost := h.postprocess (fun xs : Fin n → X => σ.1 xs j)
    (fun ys : Fin n → Y => σ.2 ys j)
  rw [G.conditionedCoordinateViews_map_strategy_eq_transcript n σ I hI j] at hpost
  exact hpost

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateTranscript_empty_map_questions
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : G.rawWinsOnProbNNReal n σ ∅ ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateTranscript n σ ∅ h j).map
        (fun z => (z.1.1, z.2.1)) =
      G.q := by
  rw [G.conditionedCoordinateTranscript_map_questions n σ ∅ h j]
  rw [G.conditionedQuestionsOnWins_empty n σ h]
  exact FDist.iid_map_coord G.q j

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- For one repeated coordinate and no conditioning, the coordinate transcript is just the base
question distribution pushed through the deterministic local one-coordinate responses. -/
theorem conditionedCoordinateTranscript_one_empty_eq
    (G : ProjectionGame X Y A B)
    (σ : Strategy (Fin 1 → X) (Fin 1 → Y) (Fin 1 → A) (Fin 1 → B))
    (h : G.rawWinsOnProbNNReal 1 σ ∅ ≠ 0)
    (j : Fin 1) :
    G.conditionedCoordinateTranscript 1 σ ∅ h j =
      G.q.map
        (fun xy : X × Y =>
          ((xy.1, σ.1 (fun _ : Fin 1 => xy.1) j),
            (xy.2, σ.2 (fun _ : Fin 1 => xy.2) j))) := by
  classical
  let H : X × Y → (X × A) × (Y × B) := fun xy =>
    ((xy.1, σ.1 (fun _ : Fin 1 => xy.1) j),
      (xy.2, σ.2 (fun _ : Fin 1 => xy.2) j))
  have htranscript :
      (fun q : Fin 1 → X × Y =>
        ((qx q j, σ.1 (qx q) j), (qy q j, σ.2 (qy q) j))) =
        fun q : Fin 1 → X × Y => H (q j) := by
    funext q
    have hqx : qx q = fun _ : Fin 1 => (q j).1 := by
      funext i
      have hij : i = j := Subsingleton.elim i j
      simp [qx, hij]
    have hqy : qy q = fun _ : Fin 1 => (q j).2 := by
      funext i
      have hij : i = j := Subsingleton.elim i j
      simp [qy, hij]
    simp [H, qx, qy, hqx, hqy]
  unfold conditionedCoordinateTranscript
  rw [G.conditionedQuestionsOnWins_empty 1 σ h]
  rw [htranscript]
  rw [← FDist.map_map]
  rw [FDist.iid_map_coord G.q j]

omit [DecidableEq A] in
/-- The one-coordinate unconditioned repeated transcript embeds exactly by the deterministic local
responses induced by the repeated strategy. -/
def conditionedCoordinateTranscript_one_empty_embedding
    (G : ProjectionGame X Y A B)
    (σ : Strategy (Fin 1 → X) (Fin 1 → Y) (Fin 1 → A) (Fin 1 → B))
    (h : G.rawWinsOnProbNNReal 1 σ ∅ ≠ 0)
    (j : Fin 1) :
    Embedding G.q (G.conditionedCoordinateTranscript 1 σ ∅ h j) 0 := by
  let sa : X → A := fun x => σ.1 (fun _ : Fin 1 => x) j
  let sb : Y → B := fun y => σ.2 (fun _ : Fin 1 => y) j
  have htarget :
      G.conditionedCoordinateTranscript 1 σ ∅ h j =
        G.q.map fun xy : X × Y => ((xy.1, sa xy.1), (xy.2, sb xy.2)) := by
    simpa [sa, sb] using G.conditionedCoordinateTranscript_one_empty_eq σ h j
  rw [htarget]
  exact Embedding.deterministic G.q sa sb

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateTranscript n σ I hI j).prob G.transcriptWins =
      G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateTranscript conditionedCoordinateWinProb
  rw [FDist.prob_map_preimage]
  rfl

omit [DecidableEq A] in
/-- The Rao/Holenstein coordinate bound: if the conditioned coordinate-`j` transcript embeds over
`G.q` with error `ε`, then `Pr[win j | win I] ≤ value(G) + ε`. -/
theorem conditionedCoordinateWinProb_le_value_add_error
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateTranscript n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε := by
  rw [← G.conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb n σ I hI j]
  exact G.target_winProb_le_value_add_error h

omit [DecidableEq A] in
/-- If the conditioned coordinate views embed over `G.q` with error `ε`, then
`Pr[win j | win I] ≤ value(G) + ε`; the views are postprocessed through `σ` into the
transcript. -/
theorem conditionedCoordinateWinProb_le_value_add_error_of_view_embedding
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε :=
  G.conditionedCoordinateWinProb_le_value_add_error n σ I hI j
    (G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ I hI j h)

omit [DecidableEq A] in
/-- One-step induction inequality: if the conditioned coordinate-`j` transcript embeds over `G.q`
with error `ε`, then `Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]`. -/
theorem rawWinsOnProb_insert_le_value_add_error_mul
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateTranscript n σ I hI j) ε) :
    G.rawWinsOnProb n σ (insert j I) ≤
      (G.value + ε) * G.rawWinsOnProb n σ I := by
  rw [G.rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul n σ I hI j]
  exact mul_le_mul_of_nonneg_right
    (G.conditionedCoordinateWinProb_le_value_add_error n σ I hI j h)
    (G.rawWinsOnProb_nonneg n σ I)

omit [DecidableEq A] in
/-- One-step induction inequality from an embedding of the conditioned coordinate views:
`Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]`. -/
theorem rawWinsOnProb_insert_le_value_add_error_mul_of_view_embedding
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε) :
    G.rawWinsOnProb n σ (insert j I) ≤
      (G.value + ε) * G.rawWinsOnProb n σ I :=
  G.rawWinsOnProb_insert_le_value_add_error_mul n σ I hI j
    (G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ I hI j h)

omit [DecidableEq A] in
/-- In the one-coordinate unconditioned case, the repeated strategy's coordinate win probability
is bounded by the base-game value. -/
theorem conditionedCoordinateWinProb_one_empty_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (σ : Strategy (Fin 1 → X) (Fin 1 → Y) (Fin 1 → A) (Fin 1 → B))
    (h : G.rawWinsOnProbNNReal 1 σ ∅ ≠ 0)
    (j : Fin 1) :
    G.conditionedCoordinateWinProb 1 σ ∅ h j ≤ G.value := by
  have hle :=
    G.conditionedCoordinateWinProb_le_value_add_error 1 σ ∅ h j
      (G.conditionedCoordinateTranscript_one_empty_embedding σ h j)
  simpa using hle

omit [DecidableEq A] in
/-- For `n = 1`, the probability of winning the single coordinate is at most `value(G)`. -/
theorem rawWinsOnProb_singleton_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (σ : Strategy (Fin 1 → X) (Fin 1 → Y) (Fin 1 → A) (Fin 1 → B))
    (h : G.rawWinsOnProbNNReal 1 σ ∅ ≠ 0)
    (j : Fin 1) :
    G.rawWinsOnProb 1 σ ({j} : Finset (Fin 1)) ≤ G.value := by
  have hle :=
    G.rawWinsOnProb_insert_le_value_add_error_mul 1 σ ∅ h j
      (G.conditionedCoordinateTranscript_one_empty_embedding σ h j)
  simpa using hle

end ProjectionGame

end

end Games
