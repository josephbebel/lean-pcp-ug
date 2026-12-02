import PCP.BenSassonSudan.AcceptNonempty
import PCP.BenSassonSudan.AlgebraicCSP
import PCP.BenSassonSudan.Amplification
import PCP.BenSassonSudan.Basic
import PCP.BenSassonSudan.Bivariate.Evaluation
import PCP.BenSassonSudan.Bivariate.Interpolation
import PCP.BenSassonSudan.Bivariate.Testing
import PCP.BenSassonSudan.Coloring.Arithmetization
import PCP.BenSassonSudan.Coloring.CSP
import PCP.BenSassonSudan.Coloring.Concrete
import PCP.BenSassonSudan.Coloring.TailDegree
import PCP.BenSassonSudan.Composition
import PCP.BenSassonSudan.DeBruijn.Embedding
import PCP.BenSassonSudan.DeBruijn.FiniteField
import PCP.BenSassonSudan.DeBruijn.Parameters
import PCP.BenSassonSudan.DeBruijn.Routing
import PCP.BenSassonSudan.DeBruijn.RoutingBasics
import PCP.BenSassonSudan.DeBruijn.Schedule
import PCP.BenSassonSudan.Distance
import PCP.BenSassonSudan.FinalAssembly
import PCP.BenSassonSudan.MultivariatePCPP
import PCP.BenSassonSudan.MultivariateZeroTesting
import PCP.BenSassonSudan.Parameterized.Completeness
import PCP.BenSassonSudan.Parameterized.Distance
import PCP.BenSassonSudan.Parameterized.OneStepSoundness
import PCP.BenSassonSudan.Parameterized.OneStepVerifier
import PCP.BenSassonSudan.Parameterized.Soundness
import PCP.BenSassonSudan.Parameterized.TopCoefficient
import PCP.BenSassonSudan.Parameterized.Verifier
import PCP.BenSassonSudan.Recursive.ChildCarriers
import PCP.BenSassonSudan.Recursive.Completeness
import PCP.BenSassonSudan.Recursive.ConstantVerifier
import PCP.BenSassonSudan.Recursive.DirectSum
import PCP.BenSassonSudan.Recursive.Family
import PCP.BenSassonSudan.Recursive.FamilyResources
import PCP.BenSassonSudan.Recursive.FixedSubgroupGeometry
import PCP.BenSassonSudan.Recursive.Geometry
import PCP.BenSassonSudan.Recursive.GlobalConsistency
import PCP.BenSassonSudan.Recursive.HonestCompleteness
import PCP.BenSassonSudan.Recursive.Linearized
import PCP.BenSassonSudan.Recursive.LinearizedImage
import PCP.BenSassonSudan.Recursive.OneStepSoundness
import PCP.BenSassonSudan.Recursive.OneStepVerifier
import PCP.BenSassonSudan.Recursive.PolynomialDecomposition
import PCP.BenSassonSudan.Recursive.RandomTape
import PCP.BenSassonSudan.Recursive.Resources
import PCP.BenSassonSudan.Recursive.Soundness
import PCP.BenSassonSudan.Recursive.StructuredConsistency
import PCP.BenSassonSudan.Recursive.StructuredDomain
import PCP.BenSassonSudan.Recursive.TopCoefficientExtension
import PCP.BenSassonSudan.Recursive.Verifier
import PCP.BenSassonSudan.Routing.Benes
import PCP.BenSassonSudan.Routing.Address
import PCP.BenSassonSudan.Routing.BenesSplit
import PCP.BenSassonSudan.Routing.FrontierInverse
import PCP.BenSassonSudan.Routing.FrontierOrbit
import PCP.BenSassonSudan.Routing.FrontierWire
import PCP.BenSassonSudan.Routing.Tabulated
import PCP.BenSassonSudan.Routing.TabulatedCorrect
import PCP.BenSassonSudan.Section5
import PCP.BenSassonSudan.SharedSeedChildren
import PCP.BenSassonSudan.Theorem9
import PCP.BenSassonSudan.Theorem9.CnfEmbedding
import PCP.BenSassonSudan.Theorem9.CanonicalExtension
import PCP.BenSassonSudan.Theorem9.CnfLayout
import PCP.BenSassonSudan.Theorem9.OmegaCircuit
import PCP.BenSassonSudan.Theorem9.Parameters

/-!
# Ben-Sasson–Sudan, Simple PCPs with Poly-log Rate and Query Complexity (STOC'05)

This module imports every module of the `PCP/BenSassonSudan` component, the formalization of
Ben-Sasson and Sudan's *Simple PCPs with Poly-log Rate and Query Complexity*: Reed–Solomon
PCPPs (the recursive construction and its composition with the vanishing test), Polishchuk–Spielman
bivariate testing, the Section 5 three-test verifier, and the reduction of Theorem 9 from SAT to
univariate algebraic CSPs.
-/
