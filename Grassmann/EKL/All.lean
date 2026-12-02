import Grassmann.EKL.AfterRestricting
import Grassmann.EKL.Basic
import Grassmann.EKL.CompositionBounds
import Grassmann.EKL.ConditionalHypercontractivity
import Grassmann.EKL.Definitions
import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.Derivative.Calculus
import Grassmann.EKL.Derivative.Composition
import Grassmann.EKL.Derivative.Cutoffs
import Grassmann.EKL.Derivative.Rank
import Grassmann.EKL.Derivative.Technical
import Grassmann.EKL.Derivative.Transport
import Grassmann.EKL.Derivative.XFibre
import Grassmann.EKL.F1.CubeEncoding
import Grassmann.EKL.F1.DegreeReduction
import Grassmann.EKL.F1.DegreeReductionBound
import Grassmann.EKL.F1.MapOrderCounting
import Grassmann.EKL.F2.Bound
import Grassmann.EKL.F2.InclusionExclusion
import Grassmann.EKL.F2.SubspaceCounting
import Grassmann.EKL.F2.SubspaceMobius
import Grassmann.EKL.F2.SummedBound
import Grassmann.EKL.F2.Support
import Grassmann.EKL.Fourier
import Grassmann.EKL.Laplacian.Averaging
import Grassmann.EKL.Laplacian.Decomposition
import Grassmann.EKL.Laplacian.DualFormula
import Grassmann.EKL.Laplacian.Homogeneous
import Grassmann.EKL.Laplacian.HomogeneousDual
import Grassmann.EKL.Laplacian.HyperplaneCount
import Grassmann.EKL.Laplacian.Polynomial
import Grassmann.EKL.Laplacian.PolynomialGlobalness
import Grassmann.EKL.Laplacian.QuotientAveraging
import Grassmann.EKL.Laplacian.Restriction
import Grassmann.EKL.LevelDAssembly
import Grassmann.EKL.LevelOne
import Grassmann.EKL.LevelOnePencils
import Grassmann.EKL.LevelOneProduct
import Grassmann.EKL.LevelOneSharp
import Grassmann.EKL.ProjectionHolder
import Grassmann.EKL.RankLeOneOperator
import Grassmann.EKL.Semantic.CharacterRestriction
import Grassmann.EKL.Semantic.CoeffProduct
import Grassmann.EKL.Semantic.Definitions
import Grassmann.EKL.Semantic.Fourier
import Grassmann.EKL.Semantic.MatrixBridge
import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.SpectralMass
import Grassmann.EKL.Switching.Aggregate
import Grassmann.EKL.Switching.ComplementCount
import Grassmann.EKL.Switching.Derivatives
import Grassmann.EKL.Switching.FibreCount
import Grassmann.EKL.Switching.FourthMoment
import Grassmann.EKL.Switching.NativeAggregate
import Grassmann.EKL.Switching.Reindex
import Grassmann.EKL.Switching.Roles
import Grassmann.EKL.Switching.Scalar
import Grassmann.EKL.WeightedLowLevels

/-!
# Ellis–Kindler–Lifshitz: a Bonami-type lemma on spaces of linear maps

This file imports every module of the `Grassmann.EKL` component: the formalization of Ellis,
Kindler and Lifshitz (EKL), *An analogue of Bonami's Lemma for functions on spaces of linear maps,
and 2-2 Games* (STOC 2023), a Bonami-type lemma for global functions on spaces of linear maps and
small-set expansion in the shortcode graph, together with the rank-at-most-one form of Lemma D.5
of Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness*
(TR26-179), that the 4-to-1 hardness proof uses. The statements are in `Grassmann.EKL.Basic` and
`Grassmann.EKL.RankLeOneOperator`.
-/
