import Games.Projection.ToEdge
import Games.Projection.Edge.CoordinateEmbedding
import Games.Projection.CoordinateEmbedding
import Games.Projection.Edge.CorrelatedSamplingKernel

/-!
# Embeddings for the canonical edge presentation

Relates embeddings for a projection game `G` and for its canonical edge-sampled presentation
`G.toEdge`, whose hidden edge is the question pair.  After repacking `((x, y), (s, t))` as
`((x, s), (y, t))` (`edgeOutputPack`), local-kernel outputs, coordinate-view targets and the
reference same-sample kernels of the two games coincide, so edge coordinate-view embeddings and
edge correlated-sampling data for `G.toEdge` give the corresponding objects for `G`.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B S T : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype S] [Fintype T]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- Repack an output `((x, y), (s, t))` of the canonical edge game as `((x, s), (y, t))`, the
shape of a local-kernel output for the projection game. -/
def edgeOutputPack :
    (X × Y) × (S × T) → (X × S) × (Y × T) :=
  fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))

omit [DecidableEq A] in
/-- Local-kernel output is unchanged, up to repacking, by viewing a projection game as its
canonical edge game. -/
theorem toEdge_edgeLocalKernelOutputGeneric_map_pack
    (G : ProjectionGame X Y A B)
    (K : LocalKernel X Y S T) :
    (G.toEdge.edgeLocalKernelOutputGeneric K).map edgeOutputPack =
      LocalKernel.output G.q K := by
  classical
  unfold EdgeProjectionGame.edgeLocalKernelOutputGeneric EdgeProjectionGame.edgeLocalKernelOutputFrom
    LocalKernel.output ProjectionGame.toEdge edgeOutputPack
  rw [FDist.map_bind]
  congr
  funext xy
  rw [FDist.map_map]

omit [DecidableEq A] in
/-- An edge coordinate-view embedding for the canonical edge game gives, after repacking, an
embedding of the repacked target over `G.q` with the same error. -/
def embedding_of_toEdgeViewEmbedding
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    {Target : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y)))}
    {ε : ℝ}
    (h : EdgeProjectionGame.EdgeViewEmbedding G.toEdge n Target ε) :
    Embedding G.q (Target.map edgeOutputPack) ε := by
  refine Embedding.of_kernel h.K ?_
  rw [← G.toEdge_edgeLocalKernelOutputGeneric_map_pack h.K]
  exact le_trans
    (FDist.tv_map_le (G.toEdge.edgeLocalKernelOutputGeneric h.K) Target edgeOutputPack)
    h.close

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
@[simp]
theorem toEdge_rawWinsOnProbNNReal
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.toEdge.rawWinsOnProbNNReal n σ I = G.rawWinsOnProbNNReal n σ I := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
@[simp]
theorem toEdge_rawWinsOnProb
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.toEdge.rawWinsOnProb n σ I = G.rawWinsOnProb n σ I := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
@[simp]
theorem toEdge_conditionedEdgesOnWins
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) :
    G.toEdge.conditionedEdgesOnWins n σ I hI = G.conditionedQuestionsOnWins n σ I hI := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The edge coordinate-view target of the canonical edge game, repacked, is the coordinate-view
target of the projection game. -/
theorem toEdge_conditionedCoordinateViews_map_pack
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    ((G.toEdge.conditionedCoordinateViews n σ I hI j).map
        (edgeOutputPack (S := Fin n → X) (T := Fin n → Y))) =
      G.conditionedCoordinateViews n σ I hI j := by
  classical
  unfold EdgeProjectionGame.conditionedCoordinateViews ProjectionGame.conditionedCoordinateViews
    edgeOutputPack
  rw [FDist.map_map]
  rfl

omit [DecidableEq A] in
/-- Edge coordinate-view embeddings for the canonical edge game give coordinate-view embeddings
for the projection game with the same error. -/
def conditionedCoordinateViews_embedding_of_toEdgeViewEmbedding
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : EdgeProjectionGame.EdgeViewEmbedding G.toEdge n
      (G.toEdge.conditionedCoordinateViews n σ I hI j) ε) :
    Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε := by
  have hpack := G.embedding_of_toEdgeViewEmbedding n h
  rw [G.toEdge_conditionedCoordinateViews_map_pack n σ I hI j] at hpack
  exact hpack

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Alice-reference same-sample kernels are preserved by the canonical edge repacking. -/
theorem toEdge_edgeSameSampleKernel_map_pack
    (G : ProjectionGame X Y A B)
    {Ω : Type*} [Fintype Ω]
    {Ds : Finset (FDist Ω)}
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) :
    (G.toEdge.edgeSameSampleKernel DA φ ψ xy).map edgeOutputPack =
      LocalKernel.sameSampleKernel DA φ ψ xy := by
  unfold EdgeProjectionGame.edgeSameSampleKernel LocalKernel.sameSampleKernel edgeOutputPack
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference same-sample kernels are preserved by the canonical edge repacking. -/
theorem toEdge_edgeSameSampleKernelRight_map_pack
    (G : ProjectionGame X Y A B)
    {Ω : Type*} [Fintype Ω]
    {Ds : Finset (FDist Ω)}
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T)
    (xy : X × Y) :
    (G.toEdge.edgeSameSampleKernelRight DB φ ψ xy).map edgeOutputPack =
      LocalKernel.sameSampleKernelRight DB φ ψ xy := by
  unfold EdgeProjectionGame.edgeSameSampleKernelRight LocalKernel.sameSampleKernelRight
    edgeOutputPack
  rw [FDist.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Alice-reference same-sample outputs are preserved by the canonical edge repacking. -/
theorem toEdge_edgeSameSampleOutput_map_pack
    (G : ProjectionGame X Y A B)
    {Ω : Type*} [Fintype Ω]
    {Ds : Finset (FDist Ω)}
    (Pxy : FDist (X × Y))
    (DA : X → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    (Pxy.bind (G.toEdge.edgeSameSampleKernel DA φ ψ)).map edgeOutputPack =
      Pxy.bind (LocalKernel.sameSampleKernel DA φ ψ) := by
  classical
  rw [FDist.map_bind]
  congr
  funext xy
  exact G.toEdge_edgeSameSampleKernel_map_pack DA φ ψ xy

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Bob-reference same-sample outputs are preserved by the canonical edge repacking. -/
theorem toEdge_edgeSameSampleRightOutput_map_pack
    (G : ProjectionGame X Y A B)
    {Ω : Type*} [Fintype Ω]
    {Ds : Finset (FDist Ω)}
    (Pxy : FDist (X × Y))
    (DB : Y → {D : FDist Ω // D ∈ Ds})
    (φ : X → Ω → S) (ψ : Y → Ω → T) :
    (Pxy.bind (G.toEdge.edgeSameSampleKernelRight DB φ ψ)).map edgeOutputPack =
      Pxy.bind (LocalKernel.sameSampleKernelRight DB φ ψ) := by
  classical
  rw [FDist.map_bind]
  congr
  funext xy
  exact G.toEdge_edgeSameSampleKernelRight_map_pack DB φ ψ xy

omit [DecidableEq A] in
/-- Edge correlated-local data for the canonical edge game postprocesses to ordinary
Alice-reference correlated-local data. -/
def corrLocalEmbeddingData_of_toEdge
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    {Pxy : FDist (X × Y)}
    {Target : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y)))}
    {ε : ℝ}
    (D : EdgeProjectionGame.EdgeCorrLocalEmbeddingData G.toEdge n Pxy Target ε) :
    LocalKernel.CorrLocalEmbeddingData X Y (Fin n → X) (Fin n → Y)
      Pxy (Target.map edgeOutputPack) ε where
  Ω := D.Ω
  Ds := D.Ds
  η := D.η
  P := D.P
  DA := D.DA
  DB := D.DB
  φ := D.φ
  ψ := D.ψ
  delta := D.delta
  ideal := D.ideal
  mismatch_le := D.mismatch_le
  ideal_le := by
    have hmap :
        FDist.tv
            ((Pxy.bind (G.toEdge.edgeSameSampleKernel D.DA D.φ D.ψ)).map
              (edgeOutputPack (S := Fin n → X) (T := Fin n → Y)))
            (Target.map (edgeOutputPack (S := Fin n → X) (T := Fin n → Y)))
          ≤
            FDist.tv
              (Pxy.bind (G.toEdge.edgeSameSampleKernel D.DA D.φ D.ψ))
              Target :=
      FDist.tv_map_le
        (Pxy.bind (G.toEdge.edgeSameSampleKernel D.DA D.φ D.ψ))
        Target (edgeOutputPack (S := Fin n → X) (T := Fin n → Y))
    rw [G.toEdge_edgeSameSampleOutput_map_pack Pxy D.DA D.φ D.ψ] at hmap
    exact le_trans hmap D.ideal_le
  total_le := D.total_le

omit [DecidableEq A] in
/-- Edge correlated-local data for the canonical edge game postprocesses to ordinary
Bob-reference correlated-local data. -/
def corrLocalEmbeddingDataRight_of_toEdge
    (G : ProjectionGame X Y A B)
    (n : ℕ)
    {Pxy : FDist (X × Y)}
    {Target : FDist ((X × Y) × ((Fin n → X) × (Fin n → Y)))}
    {ε : ℝ}
    (D : EdgeProjectionGame.EdgeCorrLocalEmbeddingDataRight G.toEdge n Pxy Target ε) :
    LocalKernel.CorrLocalEmbeddingDataRight X Y (Fin n → X) (Fin n → Y)
      Pxy (Target.map edgeOutputPack) ε where
  Ω := D.Ω
  Ds := D.Ds
  η := D.η
  P := D.P
  DA := D.DA
  DB := D.DB
  φ := D.φ
  ψ := D.ψ
  delta := D.delta
  ideal := D.ideal
  mismatch_le := D.mismatch_le
  ideal_le := by
    have hmap :
        FDist.tv
            ((Pxy.bind (G.toEdge.edgeSameSampleKernelRight D.DB D.φ D.ψ)).map
              (edgeOutputPack (S := Fin n → X) (T := Fin n → Y)))
            (Target.map (edgeOutputPack (S := Fin n → X) (T := Fin n → Y)))
          ≤
            FDist.tv
              (Pxy.bind (G.toEdge.edgeSameSampleKernelRight D.DB D.φ D.ψ))
              Target :=
      FDist.tv_map_le
        (Pxy.bind (G.toEdge.edgeSameSampleKernelRight D.DB D.φ D.ψ))
        Target (edgeOutputPack (S := Fin n → X) (T := Fin n → Y))
    rw [G.toEdge_edgeSameSampleRightOutput_map_pack Pxy D.DB D.φ D.ψ] at hmap
    exact le_trans hmap D.ideal_le
  total_le := D.total_le

end ProjectionGame

end

end Games
