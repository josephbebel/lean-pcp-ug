import PCP.Composition.DecoderAsPCP
import PCP.Composition.DistributionalSoundness
import PCP.Composition.PaperSoundness
import PCP.Composition.Soundness
import PCP.EncodedLabelCover.FrontierGame
import PCP.EncodedLabelCover.Projection
import PCP.EncodedLabelCover.Succinct.CircuitParser
import PCP.EncodedLabelCover.Succinct.CircuitWriter
import PCP.EncodedLabelCover.Succinct.Codec
import PCP.EncodedLabelCover.Succinct.Gap
import PCP.EncodedLabelCover.Succinct.SizeGap
import PCP.EncodedLabelCover.Succinct.Tables
import PCP.EncodedLabelCover.Succinct.Verifier
import PCP.LDT.Fourier.Indicator
import PCP.LDT.Fourier.IndicatorEnergy
import PCP.LDT.Fourier.LineAverage
import PCP.LDT.Fourier.LineExpansion
import PCP.LDT.Fourier.LineVariance
import PCP.LDT.Fourier.Variance
import PCP.LDT.Graph.AlmostTransitive
import PCP.LDT.Graph.ComponentPartition
import PCP.LDT.Graph.ConcretePartitionResult
import PCP.LDT.Graph.FinalFailure
import PCP.LDT.Graph.FiniteTracePartitionResult
import PCP.LDT.Graph.Partition
import PCP.LDT.Graph.PartitionResult
import PCP.LDT.Graph.StablePartition
import PCP.LDT.GraphDeletion.Accounting
import PCP.LDT.GraphDeletion.AlmostTransitiveBounds
import PCP.LDT.GraphDeletion.ConcreteProcess
import PCP.LDT.GraphDeletion.FiniteTrace
import PCP.LDT.GraphDeletion.FiniteTraceStageAccounting
import PCP.LDT.GraphDeletion.OperationData
import PCP.LDT.GraphDeletion.OperationTrace
import PCP.LDT.GraphDeletion.OperationTwoCharge
import PCP.LDT.GraphDeletion.Process
import PCP.LDT.GraphDeletion.Separation
import PCP.LDT.GraphDeletion.SeparationInvariant
import PCP.LDT.GraphDeletion.StepCounting
import PCP.LDT.GraphDeletion.TraceCoverage
import PCP.LDT.GraphDeletion.TraceInvariant
import PCP.LDT.GraphDeletion.TraceStageUniqueness
import PCP.LDT.IncidenceSampler
import PCP.LDT.OracleCover
import PCP.LDT.PatchedWord
import PCP.LDT.PointCover
import PCP.LDT.SamplerVariance
import PCP.LDT.Sampling
import PCP.LDT.SubspaceListDecoding
import PCP.LinearAlgebra.AffineFunctionalCounting
import PCP.LinearAlgebra.DualCounting
import PCP.LinearAlgebra.InnerReadoutEquiv
import PCP.LinearAlgebra.LinearFunctionalAgreement
import PCP.LinearAlgebra.SpanProbability
import PCP.Max3Lin.Basic
import PCP.Max3Lin.Bit
import PCP.Max3Lin.UniformCover
import PCP.Polynomial.AffineSubstitution
import PCP.Polynomial.Arithmetization
import PCP.Polynomial.RootUniqueness
import PCP.Polynomial.SchwartzZippel
import PCP.Polynomial.SchwartzZippelGrid
import PCP.Polynomial.SubspaceSchwartzZippel
import PCP.QueryReduction.AlmostLinearSource
import PCP.QueryReduction.Basic
import PCP.QueryReduction.MainFromLDRC
import PCP.QueryReduction.ReaderConstruction
import PCP.Repetition.ExpanderWalkHitter
import PCP.Repetition.Independent
import PCP.Repetition.Sequential
import PCP.Sumcheck.Basic
import PCP.Sumcheck.Completeness
import PCP.Sumcheck.GridSoundness
import PCP.Sumcheck.Soundness
import PCP.Verifier.AsymptoticScale
import PCP.Verifier.Basic
import PCP.Verifier.GapReduction
import PCP.Verifier.InputPullback
import PCP.Verifier.Query
import PCP.Verifier.QueryFamily
import PCP.Verifier.QueryPadding
import PCP.Verifier.ThreeSAT

/-!
# PCP toolkit

Imports every module of the shared PCP toolkit: query-bounded verifiers, gap problems and 3SAT
sizes (`Verifier`); projection label cover and the encoded 3SAT-to-Label-Cover reduction
(`EncodedLabelCover`); Max-3Lin; decodable PCPs and their composition (`Composition`); query
reduction; repetition; sumcheck; polynomial and linear-algebra lemmas; and the low-degree-testing
infrastructure (`LDT`), including the finite-graph deletion machinery for almost-transitive graphs
used by the Raz–Safra and Moshkovitz–Raz arguments.
-/
