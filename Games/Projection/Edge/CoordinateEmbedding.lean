import Probability.FDist.Disintegration
import Games.Projection.Edge.Conditioned
import Games.Projection.Edge.EmbeddingValue

/-!
# Edge-sampled coordinate transcript embeddings

The edge-sampled analogue of `Games.Projection.CoordinateEmbedding`.  For a strategy `σ` of the
repeated edge-sampled game `G^n`, a set `I` of coordinates and a coordinate `j`, this file
defines the coordinate-`j` transcript (hidden edge and answers) under the edge law conditioned
on winning `I`, and the richer distribution of the coordinate-`j` hidden edge together with the
provers' full question tuples.  The transcript retains the hidden edge so that the projection
predicate can be evaluated.

`EdgeViewEmbedding` and `EdgeViewSourceEmbedding` are local shared-randomness kernels, fed only
the visible endpoints of an edge, whose output is close in total variation to a target
coordinate-view distribution.  If the transcript or the views embed with error `ε`, then
`Pr[win j | win I] ≤ value(G) + ε` (`conditionedCoordinateWinProb_le_value_add_error`) and
`Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]`
(`rawWinsOnProb_insert_le_value_add_error_mul`), the inductive step of the Rao/Holenstein
parallel repetition argument.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

local instance edgeCoordinateTranscriptWinsDecidable (G : EdgeProjectionGame X Y A B E) :
    DecidablePred G.edgeTranscriptWins := by
  classical
  exact Classical.decPred G.edgeTranscriptWins

/-- The `j`th hidden-edge transcript induced by a repeated strategy under conditioning. -/
def conditionedCoordinateTranscript
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (E × (A × B)) :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es =>
    (es j,
      (σ.1 ((G.parallelRepeat n).left es) j,
        σ.2 ((G.parallelRepeat n).right es) j))

/-- The `j`th hidden edge together with the full local views induced by conditioning on
already-won coordinates.  This distribution retains the hidden edge and full repeated views for
local-embedding arguments before postprocessing through the repeated strategy. -/
def conditionedCoordinateViews
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es =>
    (es j, ((G.parallelRepeat n).left es, (G.parallelRepeat n).right es))

/-- The conditioned marginal law of the hidden edge in coordinate `j`. -/
def conditionedCoordinateEdgeMarginal
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist E :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es => es j

/-- The conditioned raw edge vector, paired with Alice's visible coordinate question. -/
def conditionedRawEdgesWithLeftCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (X × (Fin n → E)) :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es => (G.left (es j), es)

/-- The conditioned raw edge vector, paired with Bob's visible coordinate question. -/
def conditionedRawEdgesWithRightCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (Y × (Fin n → E)) :=
  (G.conditionedEdgesOnWins n σ I hI).map fun es => (G.right (es j), es)

/-- Conditional law of the raw edge vector given Alice's coordinate endpoint. -/
def conditionedRawEdgesGivenLeftCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : X → FDist (Fin n → E) := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  letI : Nonempty (Fin n → E) := hEdges
  exact fun x => (G.conditionedRawEdgesWithLeftCoord n σ I hI j).condFst x

/-- Conditional law of the raw edge vector given Bob's coordinate endpoint. -/
def conditionedRawEdgesGivenRightCoord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : Y → FDist (Fin n → E) := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  letI : Nonempty (Fin n → E) := hEdges
  exact fun y => (G.conditionedRawEdgesWithRightCoord n σ I hI j).condFst y

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateViews_map_edge
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViews n σ I hI j).map Prod.fst =
      G.conditionedCoordinateEdgeMarginal n σ I hI j := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateEdgeMarginal
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedRawEdgesWithLeftCoord_map_coord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawEdgesWithLeftCoord n σ I hI j).map Prod.fst =
      (G.conditionedCoordinateEdgeMarginal n σ I hI j).map G.left := by
  classical
  unfold conditionedRawEdgesWithLeftCoord conditionedCoordinateEdgeMarginal
  rw [FDist.map_map, FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedRawEdgesWithRightCoord_map_coord
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedRawEdgesWithRightCoord n σ I hI j).map Prod.fst =
      (G.conditionedCoordinateEdgeMarginal n σ I hI j).map G.right := by
  classical
  unfold conditionedRawEdgesWithRightCoord conditionedCoordinateEdgeMarginal
  rw [FDist.map_map, FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Disintegration of the conditioned raw edge vector over Alice's coordinate endpoint. -/
theorem conditionedRawEdgesWithLeftCoord_bind_kernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedRawEdgesWithLeftCoord n σ I hI j).map Prod.fst).bind
        (fun x =>
          (G.conditionedRawEdgesGivenLeftCoord n σ I hI j x).map fun es => (x, es)) =
      G.conditionedRawEdgesWithLeftCoord n σ I hI j := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  let : Nonempty (Fin n → E) := hEdges
  unfold conditionedRawEdgesGivenLeftCoord
  exact FDist.bind_fst_condFst (G.conditionedRawEdgesWithLeftCoord n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Disintegration of the conditioned raw edge vector over Bob's coordinate endpoint. -/
theorem conditionedRawEdgesWithRightCoord_bind_kernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.conditionedRawEdgesWithRightCoord n σ I hI j).map Prod.fst).bind
        (fun y =>
          (G.conditionedRawEdgesGivenRightCoord n σ I hI j y).map fun es => (y, es)) =
      G.conditionedRawEdgesWithRightCoord n σ I hI j := by
  classical
  have hEdges : Nonempty (Fin n → E) :=
    FDist.nonempty_of_fdist (G.conditionedEdgesOnWins n σ I hI)
  let : Nonempty (Fin n → E) := hEdges
  unfold conditionedRawEdgesGivenRightCoord
  exact FDist.bind_fst_condFst (G.conditionedRawEdgesWithRightCoord n σ I hI j)

/-- Alice-reference same-sample ideal edge kernel: after seeing a hidden coordinate edge `e`,
sample a raw repeated edge vector from Alice's conditional law given the visible endpoint
`G.left e`, then give both provers the corresponding endpoint views. -/
def conditionedAliceReferenceEdgeSameSampleKernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedRawEdgesGivenLeftCoord n σ I hI j (G.left e)).map fun es =>
    (e, ((G.parallelRepeat n).left es, (G.parallelRepeat n).right es))

/-- Bob-reference same-sample ideal edge kernel: after seeing a hidden coordinate edge `e`, sample
a raw repeated edge vector from Bob's conditional law given the visible endpoint `G.right e`. -/
def conditionedBobReferenceEdgeSameSampleKernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedRawEdgesGivenRightCoord n σ I hI j (G.right e)).map fun es =>
    (e, ((G.parallelRepeat n).left es, (G.parallelRepeat n).right es))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedAliceReferenceEdgeSameSampleKernel_map_edge
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    (G.conditionedAliceReferenceEdgeSameSampleKernel n σ I hI j e).map Prod.fst =
      FDist.pure e := by
  classical
  unfold conditionedAliceReferenceEdgeSameSampleKernel
  rw [FDist.map_map]
  exact FDist.map_const _ e

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedBobReferenceEdgeSameSampleKernel_map_edge
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) (e : E) :
    (G.conditionedBobReferenceEdgeSameSampleKernel n σ I hI j e).map Prod.fst =
      FDist.pure e := by
  classical
  unfold conditionedBobReferenceEdgeSameSampleKernel
  rw [FDist.map_map]
  exact FDist.map_const _ e

/-- Output distribution obtained by first sampling the conditioned hidden coordinate edge and then
the Alice-reference same-sample ideal edge kernel. -/
def conditionedAliceReferenceEdgeSameSampleOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (G.conditionedAliceReferenceEdgeSameSampleKernel n σ I hI j)

/-- Output distribution obtained by first sampling the conditioned hidden coordinate edge and then
the Bob-reference same-sample ideal edge kernel. -/
def conditionedBobReferenceEdgeSameSampleOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (G.conditionedBobReferenceEdgeSameSampleKernel n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedAliceReferenceEdgeSameSampleOutput_map_edge
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedAliceReferenceEdgeSameSampleOutput n σ I hI j).map Prod.fst =
      G.conditionedCoordinateEdgeMarginal n σ I hI j := by
  classical
  unfold conditionedAliceReferenceEdgeSameSampleOutput
  rw [FDist.map_bind]
  have hkernel :
      (fun e : E =>
        (G.conditionedAliceReferenceEdgeSameSampleKernel n σ I hI j e).map Prod.fst) =
        fun e => FDist.pure e := by
    funext e
    exact G.conditionedAliceReferenceEdgeSameSampleKernel_map_edge n σ I hI j e
  rw [hkernel]
  rw [FDist.bind_pure]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedBobReferenceEdgeSameSampleOutput_map_edge
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedBobReferenceEdgeSameSampleOutput n σ I hI j).map Prod.fst =
      G.conditionedCoordinateEdgeMarginal n σ I hI j := by
  classical
  unfold conditionedBobReferenceEdgeSameSampleOutput
  rw [FDist.map_bind]
  have hkernel :
      (fun e : E =>
        (G.conditionedBobReferenceEdgeSameSampleKernel n σ I hI j e).map Prod.fst) =
        fun e => FDist.pure e := by
    funext e
    exact G.conditionedBobReferenceEdgeSameSampleKernel_map_edge n σ I hI j e
  rw [hkernel]
  rw [FDist.bind_pure]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Conditional law of the full endpoint views given the hidden edge in coordinate `j`.  This is
the exact global Markov kernel; the Rao correlated-sampling step replaces it by an approximately
local shared-randomness kernel. -/
def conditionedCoordinateViewKernel
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : E → FDist ((Fin n → X) × (Fin n → Y)) := by
  classical
  have hViews :
      Nonempty (E × ((Fin n → X) × (Fin n → Y))) :=
    FDist.nonempty_of_fdist (G.conditionedCoordinateViews n σ I hI j)
  letI : Nonempty ((Fin n → X) × (Fin n → Y)) := ⟨hViews.some.2⟩
  exact fun e => (G.conditionedCoordinateViews n σ I hI j).condFst e

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Output distribution of the exact global conditional edge-coordinate-view kernel. -/
def conditionedCoordinateViewKernelOutput
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.conditionedCoordinateEdgeMarginal n σ I hI j).bind
    (fun e =>
      (G.conditionedCoordinateViewKernel n σ I hI j e).map
        fun views => (e, views))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The exact global edge-coordinate-view kernel reconstructs the conditioned coordinate-view
distribution from its hidden-edge marginal. -/
theorem conditionedCoordinateViewKernelOutput_eq_views
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateViewKernelOutput n σ I hI j =
      G.conditionedCoordinateViews n σ I hI j := by
  classical
  have hViews :
      Nonempty (E × ((Fin n → X) × (Fin n → Y))) :=
    FDist.nonempty_of_fdist (G.conditionedCoordinateViews n σ I hI j)
  let : Nonempty ((Fin n → X) × (Fin n → Y)) := ⟨hViews.some.2⟩
  unfold conditionedCoordinateViewKernelOutput conditionedCoordinateViewKernel
  rw [← G.conditionedCoordinateViews_map_edge n σ I hI j]
  exact FDist.bind_fst_condFst (G.conditionedCoordinateViews n σ I hI j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Postprocessing conditioned local views by the repeated strategy gives the hidden-edge
coordinate answer transcript. -/
theorem conditionedCoordinateViews_map_strategy_eq_transcript
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViews n σ I hI j).map
        (fun z => (z.1, (σ.1 z.2.1 j, σ.2 z.2.2 j))) =
      G.conditionedCoordinateTranscript n σ I hI j := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateTranscript
  rw [FDist.map_map]

/-- A finite local embedding of an edge coordinate-view target.  The hidden edge is retained, and
the local kernel receives only visible endpoint questions before outputting full repeated views. -/
structure EdgeViewEmbedding
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (Target : FDist (E × ((Fin n → X) × (Fin n → Y)))) (ε : ℝ) where
  K : LocalKernel X Y (Fin n → X) (Fin n → Y)
  close : FDist.tv (G.edgeLocalKernelOutputGeneric K) Target ≤ ε

/-- A finite local embedding of an edge coordinate-view target over an arbitrary edge source
distribution `P`: a local kernel whose output, when the edge is drawn from `P`, is `ε`-close to
`Target`.  `changeSource` moves it to another source at the cost of their total variation. -/
structure EdgeViewSourceEmbedding
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) (P : FDist E)
    (Target : FDist (E × ((Fin n → X) × (Fin n → Y)))) (ε : ℝ) where
  K : LocalKernel X Y (Fin n → X) (Fin n → Y)
  close : FDist.tv (G.edgeLocalKernelOutputFrom P K) Target ≤ ε

namespace EdgeViewEmbedding

variable {G : EdgeProjectionGame X Y A B E}
variable {n : ℕ}
variable {Target : FDist (E × ((Fin n → X) × (Fin n → Y)))}
variable {ε : ℝ}

/-- Build an edge coordinate-view embedding from an explicit local kernel and a TV estimate. -/
def of_kernel
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    (hclose : FDist.tv (G.edgeLocalKernelOutputGeneric K) Target ≤ ε) :
    EdgeViewEmbedding G n Target ε :=
  { K := K
    close := hclose }

/-- Edge coordinate-view embeddings remain valid after weakening the error parameter. -/
def weaken {ε' : ℝ} (h : EdgeViewEmbedding G n Target ε) (hle : ε ≤ ε') :
    EdgeViewEmbedding G n Target ε' :=
  { K := h.K
    close := le_trans h.close hle }

end EdgeViewEmbedding

namespace EdgeViewSourceEmbedding

variable {G : EdgeProjectionGame X Y A B E}
variable {n : ℕ}
variable {P : FDist E}
variable {Target : FDist (E × ((Fin n → X) × (Fin n → Y)))}
variable {ε : ℝ}

/-- Build a source-specific edge coordinate-view embedding from an explicit local kernel and TV
estimate. -/
def of_kernel
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    (hclose : FDist.tv (G.edgeLocalKernelOutputFrom P K) Target ≤ ε) :
    EdgeViewSourceEmbedding G n P Target ε :=
  { K := K
    close := hclose }

/-- Source-specific edge coordinate-view embeddings remain valid after weakening the error
parameter. -/
def weaken {ε' : ℝ} (h : EdgeViewSourceEmbedding G n P Target ε) (hle : ε ≤ ε') :
    EdgeViewSourceEmbedding G n P Target ε' :=
  { K := h.K
    close := le_trans h.close hle }

/-- Changing the edge source distribution adds at most the source total variation. -/
def changeSource
    {P' : FDist E} {δ : ℝ}
    (h : EdgeViewSourceEmbedding G n P Target ε)
    (hSource : FDist.tv P' P ≤ δ) :
    EdgeViewSourceEmbedding G n P' Target (δ + ε) :=
  { K := h.K
    close := by
      exact le_trans
        (FDist.tv_triangle (G.edgeLocalKernelOutputFrom P' h.K)
          (G.edgeLocalKernelOutputFrom P h.K) Target)
        (add_le_add
          (le_trans (G.edgeLocalKernelOutputFrom_tv_le P' P h.K) hSource)
          h.close) }

end EdgeViewSourceEmbedding

omit [DecidableEq A] in
/-- If the edge coordinate-view distribution embeds over its own conditioned hidden-edge marginal,
it embeds over the original edge distribution with the marginal TV distance added to the error. -/
def conditionedCoordinateViews_embedding_changeSource
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h :
      EdgeViewSourceEmbedding G n
        (G.conditionedCoordinateEdgeMarginal n σ I hI j)
        (G.conditionedCoordinateViews n σ I hI j) ε) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q + ε) := by
  have hsrc :=
    h.changeSource
      (P' := G.q)
      (δ := FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q)
      (by rw [FDist.tv_comm])
  exact
    { K := hsrc.K
      close := hsrc.close }

omit [DecidableEq A] in
/-- A local kernel whose edge-source output is close to the exact global conditional
edge-coordinate-view kernel witnesses a conditioned-marginal edge-coordinate-view embedding. -/
def conditionedCoordinateViews_embedding_of_kernelOutput_close
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    {ε : ℝ}
    (hclose :
      FDist.tv
        (G.edgeLocalKernelOutputFrom (G.conditionedCoordinateEdgeMarginal n σ I hI j) K)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j) ≤ ε) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j) ε := by
  refine EdgeViewSourceEmbedding.of_kernel K ?_
  rw [← G.conditionedCoordinateViewKernelOutput_eq_views n σ I hI j]
  exact hclose

omit [DecidableEq A] in
/-- A kernel-output TV bound yields a conditioned coordinate-view source embedding with error
`19 * tv + 80β`, where `tv` compares the conditioned edge marginal with the base distribution. -/
def conditionedCoordinateViews_embedding_of_kernelOutput_close_linear
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n)
    (K : LocalKernel X Y (Fin n → X) (Fin n → Y))
    {β : ℝ}
    (hclose :
      FDist.tv
        (G.edgeLocalKernelOutputFrom (G.conditionedCoordinateEdgeMarginal n σ I hI j) K)
        (G.conditionedCoordinateViewKernelOutput n σ I hI j)
        ≤
          19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q +
            80 * β) :
    EdgeViewSourceEmbedding G n
      (G.conditionedCoordinateEdgeMarginal n σ I hI j)
      (G.conditionedCoordinateViews n σ I hI j)
      (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q + 80 * β) :=
  G.conditionedCoordinateViews_embedding_of_kernelOutput_close n σ I hI j K hclose

omit [DecidableEq A] in
/-- `conditionedCoordinateViews_embedding_changeSource` with linear errors: changing the source
from the conditioned coordinate-`j` edge marginal to the base edge distribution turns error
`19·tv + 80β` into `20·tv + 80β`, where `tv` is the total-variation distance between the two edge
laws. -/
def conditionedCoordinateViews_embedding_changeSource_linear
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {β : ℝ}
    (h :
      EdgeViewSourceEmbedding G n
        (G.conditionedCoordinateEdgeMarginal n σ I hI j)
        (G.conditionedCoordinateViews n σ I hI j)
        (19 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q + 80 * β)) :
    EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j)
      (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q + 80 * β) := by
  let tvErr : ℝ := FDist.tv (G.conditionedCoordinateEdgeMarginal n σ I hI j) G.q
  have hsrc := G.conditionedCoordinateViews_embedding_changeSource n σ I hI j h
  exact hsrc.weaken (by
    change tvErr + (19 * tvErr + 80 * β) ≤ 20 * tvErr + 80 * β
    ring_nf
    exact le_rfl)

omit [DecidableEq A] in
/-- An embedding of the richer edge coordinate-view distribution postprocesses to an embedding of
the hidden-edge coordinate answer transcript. -/
def conditionedCoordinateTranscript_embedding_of_view_embedding
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j) ε) :
    EdgeEmbedding G (G.conditionedCoordinateTranscript n σ I hI j) ε := by
  refine EdgeEmbedding.of_kernel
    (G := G)
    (h.K.postprocess (fun xs : Fin n → X => σ.1 xs j)
      (fun ys : Fin n → Y => σ.2 ys j)) ?_
  unfold EdgeProjectionGame.edgeLocalKernelOutput
  rw [edgeLocalKernelOutputGeneric_postprocess]
  rw [← G.conditionedCoordinateViews_map_strategy_eq_transcript n σ I hI j]
  exact le_trans
    (FDist.tv_map_le (G.edgeLocalKernelOutputGeneric h.K)
      (G.conditionedCoordinateViews n σ I hI j)
      (fun z => (z.1, (σ.1 z.2.1 j, σ.2 z.2.2 j))))
    h.close

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
theorem conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateTranscript n σ I hI j).prob G.edgeTranscriptWins =
      G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateTranscript conditionedCoordinateWinProb
  rw [FDist.prob_map_preimage]
  rfl

omit [DecidableEq A] in
/-- The Rao/Holenstein coordinate bound for edge-sampled games: if the conditioned
coordinate-`j` transcript embeds with error `ε`, then `Pr[win j | win I] ≤ value(G) + ε`. -/
theorem conditionedCoordinateWinProb_le_value_add_error
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeEmbedding G (G.conditionedCoordinateTranscript n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε := by
  rw [← G.conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb n σ I hI j]
  exact G.edgeTarget_winProb_le_value_add_error h

omit [DecidableEq A] in
/-- If the conditioned coordinate views embed with error `ε`, then
`Pr[win j | win I] ≤ value(G) + ε`; the views are postprocessed through `σ` into the
transcript. -/
theorem conditionedCoordinateWinProb_le_value_add_error_of_view_embedding
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε :=
  G.conditionedCoordinateWinProb_le_value_add_error n σ I hI j
    (G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ I hI j h)

omit [DecidableEq A] in
/-- One-step induction inequality: if the conditioned coordinate-`j` transcript embeds with error
`ε`, then `Pr[win insert j I] ≤ (value(G) + ε) · Pr[win I]`. -/
theorem rawWinsOnProb_insert_le_value_add_error_mul
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeEmbedding G (G.conditionedCoordinateTranscript n σ I hI j) ε) :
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
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ I hI j) ε) :
    G.rawWinsOnProb n σ (insert j I) ≤
      (G.value + ε) * G.rawWinsOnProb n σ I :=
  G.rawWinsOnProb_insert_le_value_add_error_mul n σ I hI j
    (G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ I hI j h)

end EdgeProjectionGame

end

end Games
