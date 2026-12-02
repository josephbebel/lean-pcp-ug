import Games.General.Basic
import Games.General.Biregular
import Games.General.BlockRepetition
import Games.General.Conditioned
import Games.General.CoordinateEmbedding
import Games.General.CoordinateKernel
import Games.General.Edge
import Games.General.EdgeRepetition
import Games.General.EmbeddingValue
import Games.General.Monotonicity
import Games.General.ProjectionLike
import Games.General.Rectangle
import Games.General.Relabel
import Games.General.Robust
import Games.General.SubBlock
import Games.General.Tensor
import Games.LabelCover.Basic
import Games.LabelCover.ThreeSATReduction
import Games.LabelCover.Transport
import Games.Projection.Basic
import Games.Projection.BlockRepetition
import Games.Projection.Completeness
import Games.Projection.Conditioned
import Games.Projection.CoordinateEmbedding
import Games.Projection.Edge.Basic
import Games.Projection.Edge.BlockRepetition
import Games.Projection.Edge.Completeness
import Games.Projection.Edge.Conditioned
import Games.Projection.Edge.ConstantStrategy
import Games.Projection.Edge.CoordinateEmbedding
import Games.Projection.Edge.CorrelatedSamplingKernel
import Games.Projection.Edge.EmbeddingInduction
import Games.Projection.Edge.EmbeddingValue
import Games.Projection.Edge.IndependentRounding
import Games.Projection.Edge.Monotonicity
import Games.Projection.Edge.RawRepetition
import Games.Projection.Edge.SplitView
import Games.Projection.EmbeddingInduction
import Games.Projection.EmbeddingValue
import Games.Projection.QuestionMarginals
import Games.Projection.RawRepetition
import Games.Projection.ToEdge
import Games.Projection.ToEdgeEmbedding
import Games.Projection.ToGeneral
import Games.Strategy.Basic
import Games.Strategy.CorrelatedSampling
import Games.Strategy.Embedding
import Games.Unique.Basic
import Games.Unique.ConstraintList
import Games.Unique.OverlapRounding
import Games.Unique.ZeroIdentityLoops
import Games.Weighted.Core
import Games.Weighted.EdgeGameBridge
import Games.Weighted.EdgeSampling
import Games.Weighted.LabelCoverBridge
import Games.Weighted.LeftDisintegration
import Games.Weighted.ListRounding
import Games.Weighted.Sanity

/-!
# Two-prover games toolkit

This file imports every module of the `Games` toolkit: `General` (games, hidden-edge games,
tensor products and the repetition API), `Projection` (projection games), `Unique` (unique games as
projection games), `Strategy` (strategies, kernels and embeddings), `Weighted` (weighted label
cover and its relation to edge games and label cover) and `LabelCover` (Label Cover instances,
`d`-to-1 and unique constraints, and the finite 3SAT reduction).
-/
