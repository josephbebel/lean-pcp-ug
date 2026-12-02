import Slice.Fourier.InnerProduct
import Slice.Fourier.Eigenvalues
import Slice.Fourier.Monomial.MarkovOp
import Slice.Fourier.DegreeSubspace
import Slice.Fourier.Eigenspaces
import Slice.Fourier.DegreeSubspaceDim
import Slice.Fourier.Connectivity
import Slice.Fourier.MaxPrincipleFinset
import Slice.Fourier.MaxPrinciple
import Slice.Fourier.InvariantIsConst
import Slice.Fourier.EdegZero
import Slice.Fourier.DegreeOne.CenteredIndicators
import Slice.Fourier.Monomial.Triangular
import Slice.Fourier.Monomial.IndicatorEval
import Slice.Fourier.Monomial.LexOrder
import Slice.Fourier.Monomial.SmallExtra
import Slice.Fourier.Monomial.Coefficients
import Slice.Fourier.Monomial.ExtremeSubsets
import Slice.Fourier.DegreeOne.DimensionFormulas
import Slice.Fourier.PolynomialFiltration
import Slice.Fourier.Monomial.DegreeLeOne
import Slice.Fourier.Monomial.WeightedSum
import Slice.Fourier.Monomial.DegreeBound
import Slice.Fourier.MarkovOpPolyFilt
import Slice.Fourier.DegreeOne.EigenspaceEq
import Slice.Fourier.Projection.LagrangeSum
import Slice.Fourier.Projection.LagrangeProduct
import Slice.Fourier.Projection.CommutesMarkovOp
import Slice.Fourier.Projection.AevalLagrangeSum
import Slice.Fourier.Projection.Complete
import Slice.Fourier.Noise.Stability
import Slice.Fourier.DegreeOne.MeanZero
import Slice.Fourier.DegreeOne.PolyFiltZeroInf
import Slice.Fourier.DegreeOne.FinrankPolyFilt
import Slice.Fourier.DegreeOne.PolyFiltEqSup
import Slice.Fourier.DegreeOne.EdegInfPolyFilt
import Slice.Fourier.DegreeOne.MarkovOpIndicator
import Slice.Fourier.DegreeOne.CenteredEigen
import Slice.Fourier.DegreeOne.CoeffRep
import Slice.Fourier.DegreeOne.MarkovOpDecomp
import Slice.Fourier.DegreeOne.MarkovOpAffine
import Slice.Fourier.DegreeOne.Eigenvectors
import Slice.Fourier.DegreeOne.EigenspaceDim
import Slice.Fourier.DegreeOne.SymmRep
import Slice.Fourier.DegreeOne.SymmAction
import Slice.Fourier.MarkovOpSymmetric
import Slice.Fourier.DegreeOne.CenteredPerm
import Slice.Fourier.DegreeOne.SymmInvariant
import Slice.Fourier.DegreeOne.StandardRep
/-!
# Johnson slice spectral decomposition

Roll-up of the spectral theory of the Johnson walk on the slice `Ω(n,r)`: the inner product on
slice functions, the eigenvalues and degree-indexed eigenspaces of the Markov operator, the
action on monomials, connectivity of the Johnson graph and the maximum principle, the polynomial
filtration, the degree projections, the noise operator, and the degree-one analysis with the
symmetric-group action.

## Module structure

* `Slice.Fourier.InnerProduct`: inner product space structure on slice functions.
* `Slice.Fourier.Eigenvalues`, `Slice.Fourier.Eigenspaces`: eigenvalues and degree-indexed
  eigenspaces of the Markov operator.
* `Slice.Fourier.DegreeSubspace`, `Slice.Fourier.DegreeSubspaceDim`: degree subspaces and their
  dimensions.
* `Slice.Fourier.Monomial.*`: the Markov operator on monomials, triangularity, lexicographic
  order, coefficient extraction and extreme subsets.
* `Slice.Fourier.Connectivity`, `Slice.Fourier.MaxPrinciple`, `Slice.Fourier.InvariantIsConst`,
  `Slice.Fourier.EdegZero`: connectivity of the Johnson graph and invariant functions.
* `Slice.Fourier.PolynomialFiltration`, `Slice.Fourier.MarkovOpPolyFilt`: the polynomial
  filtration and the Markov operator on it.
* `Slice.Fourier.Projection.*`: degree projections via Lagrange interpolation.
* `Slice.Fourier.Noise.Stability`: the noise operator.
* `Slice.Fourier.DegreeOne.*`: the degree-one eigenspace, its dimension, and the
  symmetric-group representation on it.

## Main results

* `degreeProj_complete`: every function is the sum of its degree projections.
* `johnson_graph_connected`: the Johnson graph is connected.
* `markovOp_invariant_implies_constant`: functions fixed by the Markov operator are constant.
* `Edeg_zero_eq_degreeSubspace`: `E₀` is the space of constant functions.
-/
