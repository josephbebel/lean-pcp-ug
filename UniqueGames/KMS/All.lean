import UniqueGames.KMS.BiasedLongCode.Basic
import UniqueGames.KMS.BiasedLongCode.ConstraintAssembly
import UniqueGames.KMS.BiasedLongCode.FriedgutRounding
import UniqueGames.KMS.BiasedLongCode.GlobalColoring
import UniqueGames.KMS.BiasedLongCode.Graph
import UniqueGames.KMS.BiasedLongCode.GraphColoring
import UniqueGames.KMS.BiasedLongCode.OuterConstraint
import UniqueGames.KMS.BiasedLongCode.OuterSelection
import UniqueGames.KMS.BiasedLongCode.PBiasedFriedgutRounding
import UniqueGames.KMS.BiasedLongCode.Promise
import UniqueGames.KMS.BiasedLongCode.Reduction
import UniqueGames.KMS.BiasedLongCode.Transport
import UniqueGames.KMS.Block.Assignment
import UniqueGames.KMS.Block.Coloring
import UniqueGames.KMS.Block.Completeness
import UniqueGames.KMS.Block.CompletenessColoring
import UniqueGames.KMS.Block.Constraint
import UniqueGames.KMS.Block.Game
import UniqueGames.KMS.Block.GameRealization
import UniqueGames.KMS.Block.OrderedTuples
import UniqueGames.KMS.Block.Realization
import UniqueGames.KMS.Block.SourceCompleteness
import UniqueGames.KMS.Candidate.Enumeration
import UniqueGames.KMS.Encoding.Basic
import UniqueGames.KMS.Encoding.Color
import UniqueGames.KMS.Encoding.CopySource
import UniqueGames.KMS.Encoding.Enumeration
import UniqueGames.KMS.Encoding.GameOutput
import UniqueGames.KMS.Encoding.ReductionMap
import UniqueGames.KMS.Encoding.FrontierSourceParser
import UniqueGames.KMS.Encoding.FrontierSourceChecks
import UniqueGames.KMS.Encoding.FrontierCopySource
import UniqueGames.KMS.Encoding.FrontierOutput
import UniqueGames.KMS.Encoding.FrontierHeaders
import UniqueGames.KMS.Encoding.FrontierLocalSupport
import UniqueGames.KMS.Encoding.FrontierCatalogue
import UniqueGames.KMS.Encoding.FrontierEdgeRank
import UniqueGames.KMS.Encoding.FrontierEdgeColor
import UniqueGames.KMS.Encoding.FrontierEdgeTable
import UniqueGames.KMS.Encoding.FrontierRowReduction
import UniqueGames.KMS.Encoding.ReductionMapLength
import UniqueGames.KMS.Encoding.ReductionOutput
import UniqueGames.KMS.Encoding.RelationWire
import UniqueGames.KMS.Encoding.RowReduction
import UniqueGames.KMS.Encoding.Runtime
import UniqueGames.KMS.Encoding.Source
import UniqueGames.KMS.Encoding.ThreeLin
import UniqueGames.KMS.Encoding.VariableMajorReduction
import UniqueGames.KMS.ExplicitGame.Basic
import UniqueGames.KMS.ExplicitGame.CatalogueData
import UniqueGames.KMS.ExplicitGame.CopiedSoundness
import UniqueGames.KMS.ExplicitGame.Data
import UniqueGames.KMS.ExplicitGame.Promises
import UniqueGames.KMS.ExplicitGame.RawData
import UniqueGames.KMS.Grassmann.Agreement
import UniqueGames.KMS.Grassmann.Auxiliary
import UniqueGames.KMS.Grassmann.ListDecoding
import UniqueGames.KMS.Grassmann.NoZoomOut
import UniqueGames.KMS.Grassmann.NoZoomOutRefutation
import UniqueGames.KMS.Grassmann.TransverseFibers
import UniqueGames.KMS.HardnessPoly
import UniqueGames.KMS.ExplicitGame.ReductionTargets
import UniqueGames.KMS.IndependentSetChain
import UniqueGames.KMS.JointParameters
import UniqueGames.KMS.Outer.BaseGame
import UniqueGames.KMS.Outer.BaseProduct
import UniqueGames.KMS.Outer.Completeness
import UniqueGames.KMS.Outer.HardCoordinate
import UniqueGames.KMS.Outer.LegitimateMass
import UniqueGames.KMS.Outer.OneShot
import UniqueGames.KMS.Outer.Points
import UniqueGames.KMS.Outer.Projection
import UniqueGames.KMS.Outer.Repetition
import UniqueGames.KMS.Outer.Soundness
import UniqueGames.KMS.Outer.ValueComparison
import UniqueGames.KMS.Raw.CloudFold
import UniqueGames.KMS.Raw.CloudMachine
import UniqueGames.KMS.Raw.CloudRuntime
import UniqueGames.KMS.Raw.Conflict
import UniqueGames.KMS.Raw.EncodedInput
import UniqueGames.KMS.Raw.EncodedMap
import UniqueGames.KMS.Raw.Machine
import UniqueGames.KMS.Raw.Physical.CanonicalEndpoint
import UniqueGames.KMS.Raw.Physical.CanonicalOutput
import UniqueGames.KMS.Raw.Physical.Finite
import UniqueGames.KMS.Raw.Physical.FiniteInput
import UniqueGames.KMS.Raw.Physical.Runtime
import UniqueGames.KMS.Raw.Physical.UniversalInput
import UniqueGames.KMS.Raw.RelationOutput
import UniqueGames.KMS.Raw.RelationTableCarrier
import UniqueGames.KMS.Raw.Slot.Canonical
import UniqueGames.KMS.Raw.Slot.CanonicalRuntime
import UniqueGames.KMS.Raw.Slot.Evaluator
import UniqueGames.KMS.Raw.Slot.Runtime
import UniqueGames.KMS.Raw.Slot.Wire
import UniqueGames.KMS.Raw.Slot.Words
import UniqueGames.KMS.Raw.SourceRuntime
import UniqueGames.KMS.Raw.Transport.FramedTerminal
import UniqueGames.KMS.Reduction
import UniqueGames.KMS.ReductionPoly
import UniqueGames.KMS.SourceGap
import UniqueGames.KMS.SharedReduction
import UniqueGames.KMS.Soundness.BlockStrategy
import UniqueGames.KMS.Soundness.ColoringBridge
import UniqueGames.KMS.Soundness.Final
import UniqueGames.KMS.Soundness.FixedQuestion
import UniqueGames.KMS.Soundness.GenericSource
import UniqueGames.KMS.Soundness.Parameters
import UniqueGames.KMS.Soundness.RestrictedLists
import UniqueGames.KMS.Soundness.SecondProver
import UniqueGames.KMS.Soundness.SourceFamily
import UniqueGames.KMS.SourceBlowup
import UniqueGames.KMS.SourceCheck.Card.Machine
import UniqueGames.KMS.SourceCheck.Card.StreamRuntime
import UniqueGames.KMS.SourceCheck.Card.Universal
import UniqueGames.KMS.SourceCheck.Degree.Counter
import UniqueGames.KMS.SourceCheck.Degree.FiveFold
import UniqueGames.KMS.SourceCheck.Degree.Machine
import UniqueGames.KMS.SourceCheck.Degree.StreamRuntime
import UniqueGames.KMS.SourceCheck.FrontierCopyStream
import UniqueGames.KMS.SourceCheck.FrontierMaterialization
import UniqueGames.KMS.SourceCheck.FrontierValidation
import UniqueGames.KMS.SourceCheck.Materialization
import UniqueGames.KMS.SourceCheck.Thinness.Cursor
import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairConsumer
import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairRecord
import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairStream
import UniqueGames.KMS.SourceCheck.Thinness.Handoff
import UniqueGames.KMS.SourceCheck.Thinness.Machine
import UniqueGames.KMS.SourceCheck.Thinness.RowCopy
import UniqueGames.KMS.SourceCheck.Thinness.RowLookup
import UniqueGames.KMS.SourceCheck.Thinness.Stream
import UniqueGames.KMS.SourceCheck.Thinness.StreamRuntime
import UniqueGames.KMS.SourceCheck.Thinness.Wire
import UniqueGames.KMS.SourceCheck.TupleSchedule
import UniqueGames.KMS.Transitive.Bundled
import UniqueGames.KMS.Transitive.Coloring
import UniqueGames.KMS.Transitive.Duplicate
import UniqueGames.KMS.Transitive.Encoding
import UniqueGames.KMS.Transitive.EncodingLength
import UniqueGames.KMS.Transitive.Family
import UniqueGames.KMS.Transitive.Game
import UniqueGames.KMS.Transitive.Relabeling

/-!
# Khot–Minzer–Safra, On Independent Sets, 2-to-2 Games and Grassmann Graphs (TR16-124)

This module imports every module of the `UniqueGames/KMS` component: the formalization of
Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*, together with
the executable polynomial-time form of its reduction. The main declarations are:

* `UniqueGames.KMS.ComputationalEncoding.frontierKmsEncodedReductionMap_computableInPolyTime`: the
  encoded reduction map is computable in polynomial time;
* `UniqueGames.KMS.ComputationalEncoding.explicitKmsEncodedReductionMapVariableMajor_computableInPolyTime`:
  the exact variable-major wire is also computable in polynomial time;
* `UniqueGames.KMS.Reduction.kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly`: 2-to-2 hardness,
  assuming regular `Gap3Lin` hardness and `UniqueGames.KMS.OuterPoints.GrassmannMain2` (the
  main Grassmann hypothesis of Section 2.3 of the paper, Hypothesis 2.5, which KMS state as a
  hypothesis and do not prove);
* `UniqueGames.KMS.independentSetStatement_of_gap3Lin` and
  `UniqueGames.KMS.vertexCoverStatement_of_gap3Lin`: the Independent Set and Vertex Cover
  corollaries, under the same two hypotheses.
-/
