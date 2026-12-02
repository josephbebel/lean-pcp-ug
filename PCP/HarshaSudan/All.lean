import PCP.HarshaSudan.AP.Basic
import PCP.HarshaSudan.AnswerEncoding
import PCP.HarshaSudan.FrontierTableCircuit
import PCP.HarshaSudan.FrontierAlgCircuit
import PCP.HarshaSudan.FrontierGuardedAnswers
import PCP.HarshaSudan.AroraSudan.CubeDecisionCertificate
import PCP.HarshaSudan.AroraSafra.ThreeCNF
import PCP.HarshaSudan.AroraSafra.FrontierTseitinCNF
import PCP.HarshaSudan.FixedPointCircuit
import PCP.HarshaSudan.FixedPointBitCircuit
import PCP.HarshaSudan.AP.DeBruijn
import PCP.HarshaSudan.AP.FieldSchedule
import PCP.HarshaSudan.AP.FrontierCNFColor
import PCP.HarshaSudan.AP.FrontierHardness
import PCP.HarshaSudan.AP.ThreeSATHardness
import PCP.HarshaSudan.AP.ThreeSATGapPCS
import PCP.HarshaSudan.AP.GaloisGraph
import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.AP.PrimeEvolution
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import PCP.HarshaSudan.AP.PrimeInterpolationRank
import PCP.HarshaSudan.AP.SetInjectionReindex
import PCP.HarshaSudan.AroraSafra.Arithmetization
import PCP.HarshaSudan.AroraSafra.FrontierTseitin
import PCP.HarshaSudan.AroraSafra.CircuitVerifier
import PCP.HarshaSudan.AroraSafra.PointSampler
import PCP.HarshaSudan.AroraSafra.TapeRank
import PCP.HarshaSudan.AroraSafra.Verifier
import PCP.HarshaSudan.AroraSudan
import PCP.HarshaSudan.AroraSudan.B1
import PCP.HarshaSudan.AroraSudan.B2
import PCP.HarshaSudan.AroraSudan.Composition
import PCP.HarshaSudan.AroraSudan.CubeFeasibility
import PCP.HarshaSudan.AroraSudan.CubeSchedule
import PCP.HarshaSudan.AroraSudan.FrontierCubeSchedule
import PCP.HarshaSudan.AroraSudan.FrontierCubeFactory
import PCP.HarshaSudan.AroraSudan.FrontierHorner
import PCP.HarshaSudan.AroraSudan.FrontierPlane
import PCP.HarshaSudan.AroraSudan.FrontierChecks
import PCP.HarshaSudan.AroraSudan.CurveReparam
import PCP.HarshaSudan.AroraSudan.Feasibility
import PCP.HarshaSudan.AroraSudan.Lemma31
import PCP.HarshaSudan.AroraSudan.Lemma5
import PCP.HarshaSudan.AroraSudan.Lemma5CS
import PCP.HarshaSudan.AroraSudan.Sampling
import PCP.HarshaSudan.BinaryField.Irreducibility
import PCP.HarshaSudan.BinaryField.FrontierCounter
import PCP.HarshaSudan.BinaryField.ModulusCounter
import PCP.HarshaSudan.BinaryField.ModulusSearch
import PCP.HarshaSudan.BinaryField.ModulusSelector
import PCP.HarshaSudan.BinaryField.Polynomial
import PCP.HarshaSudan.BinaryField.PrimitiveExistence
import PCP.HarshaSudan.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.BitIndex
import PCP.HarshaSudan.CircuitSubstitution
import PCP.HarshaSudan.Encoded.APPrime.Amplification
import PCP.HarshaSudan.Encoded.APPrime.AmplificationCheck
import PCP.HarshaSudan.Encoded.APPrime.AmplificationResidual
import PCP.HarshaSudan.Encoded.APPrime.EmbeddedTuple
import PCP.HarshaSudan.Encoded.APPrime.FrontierTuple
import PCP.HarshaSudan.Encoded.APPrime.GraphConstantCensus
import PCP.HarshaSudan.Encoded.APPrime.HomogeneousTransport
import PCP.HarshaSudan.Encoded.APPrime.LagrangeBasis
import PCP.HarshaSudan.Encoded.APPrime.MatrixQuery
import PCP.HarshaSudan.Encoded.APPrime.NodeQuery
import PCP.HarshaSudan.Encoded.APPrime.Projection
import PCP.HarshaSudan.Encoded.APPrime.QueryDispatch
import PCP.HarshaSudan.Encoded.APPrime.SelectedMatrixQuery
import PCP.HarshaSudan.Encoded.APPrime.SelectedPsi
import PCP.HarshaSudan.Encoded.APPrime.SelectedTensor
import PCP.HarshaSudan.Encoded.APPrime.SelectedUpdateQuery
import PCP.HarshaSudan.Encoded.APPrime.TensorFactor
import PCP.HarshaSudan.Encoded.APPrime.Terminal
import PCP.HarshaSudan.Encoded.APPrime.UpdatePoint
import PCP.HarshaSudan.Encoded.APPrime.WeightedScan
import PCP.HarshaSudan.Encoded.APPrime.WeightedScanSelected
import PCP.HarshaSudan.Encoded.APPrimeGrid.Answers
import PCP.HarshaSudan.Encoded.APPrimeGrid.Enum
import PCP.HarshaSudan.Encoded.APPrimeGrid.Ruler
import PCP.HarshaSudan.Encoded.APPrimeGrid.Tuple
import PCP.HarshaSudan.Encoded.APPrimeGrid.Value
import PCP.HarshaSudan.Encoded.APPrimeSource.Acceptance
import PCP.HarshaSudan.Encoded.APPrimeSource.AcceptanceSelected
import PCP.HarshaSudan.Encoded.APPrimeSource.Completeness
import PCP.HarshaSudan.Encoded.APPrimeSource.ConstraintSelected
import PCP.HarshaSudan.Encoded.APPrimeSource.Context
import PCP.HarshaSudan.Encoded.APPrimeSource.EmbeddedTuple
import PCP.HarshaSudan.Encoded.APPrimeSource.MatrixQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.NodeQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.Query
import PCP.HarshaSudan.Encoded.APPrimeSource.TH
import PCP.HarshaSudan.Encoded.APPrimeSource.THSelected
import PCP.HarshaSudan.Encoded.APPrimeSource.UpdateQuery
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import PCP.HarshaSudan.Encoded.BinaryField.FrontierModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.FrontierIrreducibility
import PCP.HarshaSudan.Encoded.BinaryField.FrontierPrimitiveOrder
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSource
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSourceRootPower
import PCP.HarshaSudan.Encoded.BinaryField.OuterModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.PrimitiveOrder
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import PCP.HarshaSudan.Encoded.BinaryField.QuotientListWordInjective
import PCP.HarshaSudan.Encoded.BinaryField.QuotientRoot
import PCP.HarshaSudan.Encoded.BinaryField.QuotientWord
import PCP.HarshaSudan.Encoded.BinaryField.QuotientWordInjective
import PCP.HarshaSudan.Encoded.BinaryField.RootPower
import PCP.HarshaSudan.Encoded.BinaryField.RootSearch
import PCP.HarshaSudan.Encoded.FrontierField.Eval
import PCP.HarshaSudan.Encoded.FrontierField.RootTest
import PCP.HarshaSudan.Encoded.FrontierField.RootSearch
import PCP.HarshaSudan.Encoded.BinaryField.FrontierZero
import PCP.HarshaSudan.Encoded.BooleanRule.ArithmeticCircuit
import PCP.HarshaSudan.Encoded.BooleanRule.CircuitCode
import PCP.HarshaSudan.Encoded.BooleanRule.CircuitEval
import PCP.HarshaSudan.Encoded.BooleanRule.ColorCode
import PCP.HarshaSudan.Encoded.BooleanRule.LayerColor
import PCP.HarshaSudan.Encoded.BooleanRule.ColorDecode
import PCP.HarshaSudan.Encoded.BooleanRule.DeltaFactor
import PCP.HarshaSudan.Encoded.BooleanRule.Denominator
import PCP.HarshaSudan.Encoded.BooleanRule.FieldCode
import PCP.HarshaSudan.Encoded.BooleanRule.MembershipCircuit
import PCP.HarshaSudan.Encoded.BooleanRule.ProofDenominator
import PCP.HarshaSudan.Encoded.CNF.AllocationPositions
import PCP.HarshaSudan.Encoded.CNF.BlockAllocation
import PCP.HarshaSudan.Encoded.CNF.BlockSearch
import PCP.HarshaSudan.Encoded.CNF.BoundedIndex
import PCP.HarshaSudan.Encoded.CNF.LeafLiteral
import PCP.HarshaSudan.Encoded.CNF.OccupiedImage
import PCP.HarshaSudan.Encoded.CNF.Occurrences
import PCP.HarshaSudan.Encoded.CNF.RootCheck
import PCP.HarshaSudan.Encoded.CNF.RouteInitializer
import PCP.HarshaSudan.Encoded.CNF.SourceCube
import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import PCP.HarshaSudan.Encoded.CNF.FrontierAllocation
import PCP.HarshaSudan.Encoded.CNF.FrontierRoot
import PCP.HarshaSudan.Encoded.CNF.FrontierRulePorts
import PCP.HarshaSudan.Encoded.CNF.FrontierTree
import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import PCP.HarshaSudan.Encoded.CNF.FrontierCopyColumns
import PCP.HarshaSudan.Encoded.CNF.FrontierPostRoot
import PCP.HarshaSudan.Encoded.CNF.SourceInverse
import PCP.HarshaSudan.Encoded.CNF.TreeUsage
import PCP.HarshaSudan.Encoded.CNF.UnusedTarget
import PCP.HarshaSudan.Encoded.CNF.WordIndex
import PCP.HarshaSudan.Encoded.Circuit.FrontierReader
import PCP.HarshaSudan.Encoded.ComposedARows
import PCP.HarshaSudan.Encoded.ComposedFirstSat
import PCP.HarshaSudan.Encoded.ComposedPredicate
import PCP.HarshaSudan.Encoded.ComposedQueryBit
import PCP.HarshaSudan.Encoded.ComposedRows
import PCP.HarshaSudan.Encoded.ComposedTableRead
import PCP.HarshaSudan.Encoded.FrontierTableRead
import PCP.HarshaSudan.Encoded.FrontierARows
import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Encoded.Inner.FrontierAQuery
import PCP.HarshaSudan.Encoded.Inner.FrontierQueries
import PCP.HarshaSudan.Encoded.Inner.FrontierProof
import PCP.HarshaSudan.Encoded.ComposedTupleCode
import PCP.HarshaSudan.Encoded.ComposedTupleOrder
import PCP.HarshaSudan.Encoded.Composition.Answers
import PCP.HarshaSudan.Encoded.Composition.BlockChecks
import PCP.HarshaSudan.Encoded.Composition.SerializedCubeContext
import PCP.HarshaSudan.Encoded.Composition.Context
import PCP.HarshaSudan.Encoded.Composition.Curve
import PCP.HarshaSudan.Encoded.Composition.Decision
import PCP.HarshaSudan.Encoded.Composition.Decode
import PCP.HarshaSudan.Encoded.Composition.Geometry
import PCP.HarshaSudan.Encoded.Composition.Global
import PCP.HarshaSudan.Encoded.Composition.Interpolation
import PCP.HarshaSudan.Encoded.Composition.PointChecks
import PCP.HarshaSudan.Encoded.Composition.Profiles
import PCP.HarshaSudan.Encoded.Composition.Questions
import PCP.HarshaSudan.Encoded.Composition.Recompression
import PCP.HarshaSudan.Encoded.Composition.Sampler
import PCP.HarshaSudan.Encoded.Composition.Source
import PCP.HarshaSudan.Encoded.Composition.SourceCurve
import PCP.HarshaSudan.Encoded.Composition.SourceGeometry
import PCP.HarshaSudan.Encoded.Composition.SourceKeys
import PCP.HarshaSudan.Encoded.Composition.SourceQuestions
import PCP.HarshaSudan.Encoded.Composition.Strategies
import PCP.HarshaSudan.Encoded.CompressionPrimeSearch
import PCP.HarshaSudan.Encoded.Cube.Coefficients
import PCP.HarshaSudan.Encoded.Cube.FrontierRank
import PCP.HarshaSudan.Encoded.Cube.FrontierLiteral
import PCP.HarshaSudan.Encoded.Cube.FrontierCoefficients
import PCP.HarshaSudan.Encoded.Cube.FrontierVerdict
import PCP.HarshaSudan.Encoded.Cube.FrontierSchedule
import PCP.HarshaSudan.Encoded.Composition.FrontierCubeContext
import PCP.HarshaSudan.Encoded.Composition.FrontierWidth
import PCP.HarshaSudan.Encoded.Recompression.FrontierCube
import PCP.HarshaSudan.Encoded.PrimeField.FrontierSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierSampler
import PCP.HarshaSudan.Encoded.Composition.FrontierSourceSampler
import PCP.HarshaSudan.Encoded.Recompression.FrontierSampler
import PCP.HarshaSudan.Encoded.Recompression.FrontierDecision
import PCP.HarshaSudan.Encoded.Recompression.FrontierQuestions
import PCP.HarshaSudan.Encoded.Composition.FrontierQuestions
import PCP.HarshaSudan.Encoded.PrimeField.FrontierAffine
import PCP.HarshaSudan.Encoded.Cube.FrontierQueries
import PCP.HarshaSudan.Encoded.Composition.FrontierGeometry
import PCP.HarshaSudan.Encoded.Composition.FrontierInterpolation
import PCP.HarshaSudan.Encoded.Composition.FrontierCurve
import PCP.HarshaSudan.Encoded.Proof.FrontierSource
import PCP.HarshaSudan.Encoded.Verifier.FrontierAlphaVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierVanishing
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights
import PCP.HarshaSudan.Encoded.APPrime.FrontierQueryDispatch
import PCP.HarshaSudan.Encoded.MIP.FrontierVarietyMatrix
import PCP.HarshaSudan.Encoded.MIP.FrontierPlanePoint
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierVarietyKey
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierQuestionKey
import PCP.HarshaSudan.Encoded.Recompression.FrontierCurve
import PCP.HarshaSudan.Encoded.PrimeField.FrontierLagrange
import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation
import PCP.HarshaSudan.Encoded.Cube.Context
import PCP.HarshaSudan.Encoded.Cube.Field
import PCP.HarshaSudan.Encoded.Cube.Honest
import PCP.HarshaSudan.Encoded.Cube.Queries
import PCP.HarshaSudan.Encoded.Cube.Routing
import PCP.HarshaSudan.Encoded.Cube.Sampling
import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.Graph.CandidateAdvance
import PCP.HarshaSudan.Encoded.Graph.EmbeddedHomogeneous
import PCP.HarshaSudan.Encoded.Graph.EmbeddedImage
import PCP.HarshaSudan.Encoded.Graph.EmbeddedVector
import PCP.HarshaSudan.Encoded.Graph.GaloisProgram
import PCP.HarshaSudan.Encoded.Graph.GaloisVertex
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector
import PCP.HarshaSudan.Encoded.Graph.RouteWindow
import PCP.HarshaSudan.Encoded.Graph.RoutingAddressLookup
import PCP.HarshaSudan.Encoded.Graph.RoutingColumnQuery
import PCP.HarshaSudan.Encoded.Graph.RoutingRawRowAt
import PCP.HarshaSudan.Encoded.Graph.RuleTheoremColor
import PCP.HarshaSudan.Encoded.Graph.Search
import PCP.HarshaSudan.Encoded.Graph.SourceFuel
import PCP.HarshaSudan.Encoded.Graph.FrontierFuel
import PCP.HarshaSudan.Encoded.Graph.FrontierAdvance
import PCP.HarshaSudan.Encoded.Graph.FrontierGeometry
import PCP.HarshaSudan.Encoded.Graph.FrontierVector
import PCP.HarshaSudan.Encoded.Graph.FrontierSearch
import PCP.HarshaSudan.Encoded.Graph.FrontierRouting
import PCP.HarshaSudan.Encoded.Graph.FrontierTheoremColor
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierTH
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierNodeQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierMatrixQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierUpdateQuery
import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.Psi.FrontierInterpolation
import PCP.HarshaSudan.Encoded.Psi.FrontierCircuit
import PCP.HarshaSudan.Encoded.Psi.FrontierCheck
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierAcceptance
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContextDecision
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContext
import PCP.HarshaSudan.Encoded.MIP.FrontierPointVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierNodeBatch
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierThirdCheck
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierAnswerPrefix
import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.Verifier.FrontierSampleCoordinates
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierFullAccept
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactDecision
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierControls
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCompactContext
import PCP.HarshaSudan.Encoded.Circuit.FrontierGenerator
import PCP.HarshaSudan.Encoded.Circuit.StreamBinding
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierCircuitEmitter
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierDecisionCircuit
import PCP.HarshaSudan.VerifierSizes
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswerSlots
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswers
import PCP.HarshaSudan.Encoded.Composition.FrontierCurveValues
import PCP.HarshaSudan.Encoded.Composition.FrontierBlockChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierPointChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierDecision
import PCP.HarshaSudan.Encoded.Cube.FrontierDecision
import PCP.HarshaSudan.Encoded.PrimeField.FrontierCodec
import PCP.HarshaSudan.Encoded.PrimeField.FrontierArithmetic
import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial
import PCP.HarshaSudan.Encoded.BooleanRule.ColorTable
import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import PCP.HarshaSudan.Encoded.Graph.FrontierSourceSearch
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.Graph.SourceTheoremColor
import PCP.HarshaSudan.Encoded.Graph.TheoremColor
import PCP.HarshaSudan.Encoded.Inner.Proof
import PCP.HarshaSudan.Encoded.Inner.Queries
import PCP.HarshaSudan.Encoded.Inner.Randomness
import PCP.HarshaSudan.Encoded.Inner.FrontierRandomness
import PCP.HarshaSudan.Encoded.Inner.Source
import PCP.HarshaSudan.Encoded.Inner.Verifier
import PCP.HarshaSudan.Encoded.InnerDecision
import PCP.HarshaSudan.Encoded.MIP.CanonicalGrid
import PCP.HarshaSudan.Encoded.MIP.FirstQuestion
import PCP.HarshaSudan.Encoded.MIP.FirstQuestionKey
import PCP.HarshaSudan.Encoded.MIP.GridAssignment
import PCP.HarshaSudan.Encoded.MIP.GridDigit
import PCP.HarshaSudan.Encoded.MIP.HomogeneousLast
import PCP.HarshaSudan.Encoded.MIP.HomogeneousRow
import PCP.HarshaSudan.Encoded.MIP.HomogeneousVector
import PCP.HarshaSudan.Encoded.MIP.OffGrid
import PCP.HarshaSudan.Encoded.MIP.PlanePointVector
import PCP.HarshaSudan.Encoded.MIP.PlaneQuestion
import PCP.HarshaSudan.Encoded.MIP.PointIndex
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.MIP.RandTape
import PCP.HarshaSudan.Encoded.MIP.SelectedHomogeneousQuery
import PCP.HarshaSudan.Encoded.MIP.TailRank
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.MIP.UniformPointDigit
import PCP.HarshaSudan.Encoded.MIP.VarietyNodeMatrix
import PCP.HarshaSudan.Encoded.MIP.VarietyQuestionKey
import PCP.HarshaSudan.Encoded.PrimeField.Affine
import PCP.HarshaSudan.Encoded.PrimeField.Arithmetic
import PCP.HarshaSudan.Encoded.PrimeField.Codec
import PCP.HarshaSudan.Encoded.PrimeField.Indicator
import PCP.HarshaSudan.Encoded.PrimeField.Interpolation
import PCP.HarshaSudan.Encoded.PrimeField.Lagrange
import PCP.HarshaSudan.Encoded.PrimeField.Polynomial
import PCP.HarshaSudan.Encoded.PrimeField.Sampler
import PCP.HarshaSudan.Encoded.Proof.CellKey
import PCP.HarshaSudan.Encoded.Proof.Compaction
import PCP.HarshaSudan.Encoded.Proof.ReadBlock
import PCP.HarshaSudan.Encoded.Proof.Global
import PCP.HarshaSudan.Encoded.Proof.Honest
import PCP.HarshaSudan.Encoded.Proof.Source
import PCP.HarshaSudan.Encoded.Proof.Verifier
import PCP.HarshaSudan.Encoded.Psi.Check
import PCP.HarshaSudan.Encoded.Psi.Circuit
import PCP.HarshaSudan.Encoded.Psi.Lift
import PCP.HarshaSudan.Encoded.Psi.Size
import PCP.HarshaSudan.Encoded.Recompression.Curve
import PCP.HarshaSudan.Encoded.Recompression.Decision
import PCP.HarshaSudan.Encoded.Recompression.Global
import PCP.HarshaSudan.Encoded.Recompression.Honest
import PCP.HarshaSudan.Encoded.Recompression.Questions
import PCP.HarshaSudan.Encoded.Recompression.Sampler
import PCP.HarshaSudan.Encoded.Recompression.SourceVerifier
import PCP.HarshaSudan.Encoded.FrontierSourceCNF
import PCP.HarshaSudan.Encoded.SourceParameters
import PCP.HarshaSudan.Encoded.ThreeSATSize
import PCP.HarshaSudan.Encoded.ThreeSATSourceCap
import PCP.HarshaSudan.Encoded.FrontierCNFEval
import PCP.HarshaSudan.Encoded.FrontierCNFParser
import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import PCP.HarshaSudan.Encoded.Uniform.BitVerifier
import PCP.HarshaSudan.Encoded.Uniform.ProofBlockVerifier
import PCP.HarshaSudan.Encoded.Uniform.FrontierCompiler
import PCP.HarshaSudan.Encoded.Uniform.FrontierInput
import PCP.HarshaSudan.Encoded.Uniform.Compression
import PCP.HarshaSudan.Encoded.Uniform.Finite
import PCP.HarshaSudan.Encoded.Uniform.InputResources
import PCP.HarshaSudan.Encoded.Uniform.FrontierLengthCoins
import PCP.HarshaSudan.Encoded.Uniform.LengthCoins
import PCP.HarshaSudan.Encoded.Uniform.Recompression
import PCP.HarshaSudan.Encoded.Uniform.Resources
import PCP.HarshaSudan.Encoded.Uniform.Second
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeed
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedCoins
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedVerifier
import PCP.HarshaSudan.Encoded.Uniform.FrontierSeedProgram
import PCP.HarshaSudan.Encoded.Uniform.Soundness
import PCP.HarshaSudan.Encoded.Verifier.AlphaVector
import PCP.HarshaSudan.Encoded.Verifier.AnswerPrefix
import PCP.HarshaSudan.Encoded.Verifier.ArbitraryGridLagrange
import PCP.HarshaSudan.Encoded.Verifier.ArbitraryGridProduct
import PCP.HarshaSudan.Encoded.Verifier.CappedBox
import PCP.HarshaSudan.Encoded.Verifier.FrontierCoefficientBoxEval
import PCP.HarshaSudan.Encoded.Verifier.CoefficientBoxEval
import PCP.HarshaSudan.Encoded.Verifier.Consistency
import PCP.HarshaSudan.Encoded.Verifier.FullTapeVanishing
import PCP.HarshaSudan.Encoded.Verifier.NodeBatchEval
import PCP.HarshaSudan.Encoded.Verifier.RawNodeBatch
import PCP.HarshaSudan.Encoded.Verifier.RawNodeVector
import PCP.HarshaSudan.Encoded.Verifier.RawPoint
import PCP.HarshaSudan.Encoded.Verifier.RawPolynomialValue
import PCP.HarshaSudan.Encoded.Verifier.SampleCoordinates
import PCP.HarshaSudan.Encoded.Verifier.TapeConsistency
import PCP.HarshaSudan.Encoded.Verifier.TensorLagrange
import PCP.HarshaSudan.Encoded.Verifier.UniformNodePoint
import PCP.HarshaSudan.Encoded.Verifier.VanishingProduct
import PCP.HarshaSudan.Encoded.Verifier.VarietyConstraint
import PCP.HarshaSudan.Encoded.Verifier.WeightedVZero
import PCP.HarshaSudan.Encoded.Verifier.WeightedVZeroVector
import PCP.HarshaSudan.Encoded.VerifierSource.AQuery
import PCP.HarshaSudan.Encoded.VerifierSource.AnswerPrefix
import PCP.HarshaSudan.Encoded.VerifierSource.BKey
import PCP.HarshaSudan.Encoded.VerifierSource.CompactDecision
import PCP.HarshaSudan.Encoded.VerifierSource.ContextSize
import PCP.HarshaSudan.Encoded.VerifierSource.Decision
import PCP.HarshaSudan.Encoded.VerifierSource.DecisionSelected
import PCP.HarshaSudan.Encoded.VerifierSource.Folding
import PCP.HarshaSudan.Encoded.VerifierSource.FullAccept
import PCP.HarshaSudan.Encoded.VerifierSource.FullSelected
import PCP.HarshaSudan.Encoded.VerifierSource.PredicateRows
import PCP.HarshaSudan.Encoded.VerifierSource.PredicateSelected
import PCP.HarshaSudan.Encoded.VerifierSource.QuerySelected
import PCP.HarshaSudan.Encoded.VerifierSource.QuestionKey
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedCapacity
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedVarietyKey
import PCP.HarshaSudan.Encoded.VerifierSource.Strategies
import PCP.HarshaSudan.Encoded.VerifierSource.ThirdCheck
import PCP.HarshaSudan.Encoded.VerifierSource.ThirdSelected
import PCP.HarshaSudan.Encoded.VerifierSource.VarietyKeySemantic
import PCP.HarshaSudan.Encoded.VerifierSource.VerifierSelected
import PCP.HarshaSudan.ExecutableThreeSATException
import PCP.HarshaSudan.GapPCS.Basic
import PCP.HarshaSudan.GapPCS.Circuit
import PCP.HarshaSudan.GapPCS.Hardness
import PCP.HarshaSudan.GapPCS.LocalDAG
import PCP.HarshaSudan.GapPCS.PolynomialEvolution
import PCP.HarshaSudan.GapPCS.WireEquivalence
import PCP.HarshaSudan.Inner.Acc
import PCP.HarshaSudan.Inner.AppendixDPolynomial
import PCP.HarshaSudan.Inner.AppendixDReduction
import PCP.HarshaSudan.Inner.Claim13
import PCP.HarshaSudan.Inner.ComposedFoldingAnchor
import PCP.HarshaSudan.Inner.ComposedVerifier
import PCP.HarshaSudan.Inner.DecodedProver
import PCP.HarshaSudan.Inner.Fourier
import PCP.HarshaSudan.Inner.FourierBound
import PCP.HarshaSudan.Inner.Verifier
import PCP.HarshaSudan.CoefficientBox
import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.Lemma4Verifier
import PCP.HarshaSudan.Lemma6
import PCP.HarshaSudan.MIPClass
import PCP.HarshaSudan.MIPVerifier
import PCP.HarshaSudan.PCPClass
import PCP.HarshaSudan.PlanePointTest
import PCP.HarshaSudan.PromiseLemma6
import PCP.HarshaSudan.RandomnessObstruction
import PCP.HarshaSudan.Schedule
import PCP.HarshaSudan.TapeSampler
import PCP.HarshaSudan.Theorem2
import PCP.HarshaSudan.TrivialContainment
import PCP.HarshaSudan.Varieties

/-!
# Harsha–Sudan, *Small PCPs with low query complexity*

This module imports every module of the `PCP/HarshaSudan` component, the formalization of
Prahladh Harsha and Madhu Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), together
with the Arora–Sudan and Arora–Safra ingredients it uses. The main result is Theorem 2,
`PCP.HarshaSudan.theorem2`: 3SAT has a 16-query PCP with perfect completeness, soundness
`1/2 + μ` and randomness `(6+ε) log n`. The paper claims `(3+ε) log n`, which its construction
cannot reach (`PCP.HarshaSudan.RandomnessObstruction`, `ERRATA.md` E163); that version is stated
as `PCP.HarshaSudan.theorem2_paper`, derived from `PCP.HarshaSudan.lemma4_paper_cube`, which is
left as a `sorry`.

`PCP.HarshaSudan.RandomnessObstruction` shows that `H ⊆ 𝔽` forces an integer extension
degree and Lemma 26 forces it to be proper, so the three `𝔽^m` samples of the §3.4 verifier cost
at least `6 log₂ n` bits.

## Main results

All names are in the namespace `PCP.HarshaSudan`.

* Definition 1 (`PCP_{c,s}[r,q]`): `PCPMembership`.
* Definition 3 (`MIP_{c,s}[p,r,a]`): `MIPMembership`; with the circuit-size clause in Arora–Sudan
  Definition 5's `poly(a(n))` form, `AroraSudan.MIPMembershipCube`.
* §2.1, `MIP_{c,s}[p,r,a] ⊆ PCP_{c,s}[r,pa]`: `mip_subset_pcp`.
* Theorem 2: `theorem2` (randomness `(6+ε) log n`) and `theorem2_paper` (the paper's
  `(3+ε) log n`), both from `theorem2_of_lemma4_cube`; they differ only in the Lemma 4 input.
* Lemma 4: `lemma4_cube`, `lemma4` (`(6+ε) log n`), `lemma4_explicit`, and the paper's
  `(3+ε) log n` versions `lemma4_paper_cube`, `lemma4_paper`.
* The verifier `V₂` of Arora–Safra's Theorem 3.5: `AroraSafra.exists_circuitVerifier_spec`, with
  soundness `6·max h d·k / |F|` and five queries (three assignment reads and two certificate reads,
  using Corollary 2.10's two identities). `AroraSafra.cubeCircuit` and
  `AroraSafra.cubeCircuit_nondegenerate` exhibit a non-degenerate `ArithCircuit` (`m = 8m_v+1`,
  `N = 4m_v`, `|H|^{m_v}` clauses) with a `Split` and a concrete valid proof.
* Arora–Safra §4.2.1's arithmetization: `AroraSafra.Cube.cubeArithmetization`.
* Arora–Sudan's Lemma 5: `lemma5_cs`, with soundness `α·ε^{1/(2p+2)}`, preserving
  `AroraSudan.MIPMembershipCube`; the paper's constant-free form is `lemma5_paper` (left as a `sorry`).
* §B.2's parameter schedule is satisfiable: `AroraSudan.exists_feasible_schedule`, a prime field
  `ZMod q` and a sampler slack exponent meeting every field and parameter hypothesis of
  `AroraSudan.composedAcceptanceProb_le_of_outerSoundness`; the bound at that schedule is
  `AroraSudan.composedAcceptanceProb_le_of_schedule`.
* Lemma 6: `lemma6`.
* Lemma 10 (with corrected explicit parameters): `exists_gapPCS_reduction`.
* Theorem 11: `exists_planePointLowDegreeTest`.
* Claim 12: `claim12_soundness`. Claim 13: `Inner.claim13`.
* Proposition 17: `accepts_frontierThreeSATColorTable_iff`. Proposition 23:
  `exists_apPrime_of_deBruijnColor`.
* Claims 19, 20 and Proposition 21: `galoisGraph_iso_deBruijn`, `galoisBlockGraph_iso_deBruijn`,
  `extendedDeBruijn_iso_galoisCycle`.
* Lemma 26 and Proposition 27: `apInstance_reduces_to_pe`, `prop27_completeness`,
  `prop27_soundness`.
* Lemma 29 and Proposition 30: `apInstance_reduces_to_gapPCS`, `prop30_completeness`,
  `prop30_soundness`.
* Lemma 33: `lemma33`.
* Appendix D: `AppendixD.appendixD_endpoint`, `Inner.fourierBound_le_half_add_half_delta`.

## Dependencies on other components

`PCP.HarshaSudan.AroraSudan.Lemma31` imports Moshkovitz–Raz's curve reader
(`PCP.MRAlmostLinear.Curve.RandomAnchor`, `PCP.MRAlmostLinear.Reader.SoundnessGeneral`):
Arora–Sudan's §B.1 reconstruction and that reader are the same technique, aggregation through curves.
`PCP.HarshaSudan.AroraSafra.Verifier` imports `PCP.ABSSW.VanishingCertificate` for
Corollary 2.10, which turns "`g_A` vanishes on the grid" into a testable pair of polynomial
identities; a zero-tester would instead have a constant `1/8` soundness error that Lemma 31's
low-error clause cannot absorb.
-/
