import UniqueGames.KhotODonnell.Analytic.Coefficients
import UniqueGames.KhotODonnell.Analytic.CubeSoundness
import UniqueGames.KhotODonnell.Analytic.GaussianCompleteness
import UniqueGames.KhotODonnell.Analytic.GaussianGap
import UniqueGames.KhotODonnell.Analytic.Kernel
import UniqueGames.KhotODonnell.Analytic.Level1
import UniqueGames.KhotODonnell.Analytic.LongCodeTest
import UniqueGames.KhotODonnell.Analytic.NegProbOperator
import UniqueGames.KhotODonnell.Bundled
import UniqueGames.KhotODonnell.Computable.Blowup
import UniqueGames.KhotODonnell.Computable.Enum
import UniqueGames.KhotODonnell.Computable.Field
import UniqueGames.KhotODonnell.Computable.Graph
import UniqueGames.KhotODonnell.Computable.Leaves
import UniqueGames.KhotODonnell.Computable.RationalEps
import UniqueGames.KhotODonnell.Computable.RationalWeights
import UniqueGames.KhotODonnell.Construction.Blowup
import UniqueGames.KhotODonnell.Construction.Graph
import UniqueGames.KhotODonnell.Construction.NegProbOp
import UniqueGames.KhotODonnell.Construction.Size
import UniqueGames.KhotODonnell.CutInstance
import UniqueGames.KhotODonnell.Computable.BoundedGraph
import UniqueGames.KhotODonnell.Computable.BlowupAdjacency
import UniqueGames.KhotODonnell.Computable.Unique
import UniqueGames.KhotODonnell.Computable.KernelNumerator
import UniqueGames.KhotODonnell.Computable.CubeWords
import UniqueGames.KhotODonnell.Computable.OuterNumerators
import UniqueGames.KhotODonnell.Computable.OuterTableReader
import UniqueGames.KhotODonnell.Computable.OutputSize
import UniqueGames.KhotODonnell.MaxCutGain
import UniqueGames.KhotODonnell.Reduction.Completeness
import UniqueGames.KhotODonnell.Reduction.Decoding
import UniqueGames.KhotODonnell.Reduction.Instance
import UniqueGames.KhotODonnell.Reduction.Main
import UniqueGames.KhotODonnell.Reduction.Outer
import UniqueGames.KhotODonnell.Reduction.Pushforward
import UniqueGames.KhotODonnell.Reduction.Regularize
import UniqueGames.KhotODonnell.Reduction.RegularizeWeighted
import UniqueGames.KhotODonnell.Reduction.Soundness
import UniqueGames.KhotODonnell.Reduction.WeightApproximation
import UniqueGames.KhotODonnell.Unweighting.Blowup
import UniqueGames.KhotODonnell.Unweighting.CompleteBipartite
import UniqueGames.KhotODonnell.Unweighting.DiagonalFree
import UniqueGames.KhotODonnell.Unweighting.SimpleGraph

/-!
# Khot–O'Donnell, SDP gaps and UGC-hardness for Max-Cut-Gain (Theory of Computing 2009)

This file imports the Frontier development of the `UniqueGames/KhotODonnell` component, the formalization of
Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*: the Long Code test
(`exists_isLongCodeTest_koGain`), the Gaussian gain estimates (`exists_gaussianGain_le`,
`exists_le_vecGain`), the Unique Games value transfer (`uniqueGames_maxCutGain_gap`), the
unweighting of the resulting instances to simple graphs, and the polynomial-time reduction from
bounded-alphabet weighted Unique Games to Max-Cut-Gain (`RamMiddle.encodedGapReducesPoly_koGraphBounded`).

The analytic results are used in `weightedMaxCutGain_holds` and in the unweighted
`UniqueGames.DKKMS.maxCutGain_holds` (module `UniqueGames.DKKMS.Applications.MaxCutGain`), whose
source is the weighted Unique Games gap; the Grassmann expansion input comes through
`UniqueGames.BKS.mainHypothesis` from `Grassmann.Pseudorandom.theorem18`.  Green's regularity
lemma enters as `exists_flat_coords`.  Unweighting uses `exists_bundledGraph_of_diagFree` and the
explicit Walsh quasirandom blow-up; the graph diagonal can be reduced to `O(1/m)` without changing
the outer game's value (module `UniqueGames.KhotODonnell.Unweighting.DiagonalFree`), and it is
distinct from the cube operator's diagonal.

## Computation and encoding

The graph writer in `Computable.OuterTableReader` builds the regularized edge table, computes
rounded multiplicities, and emits the blow-up adjacency table. The main theorem uses
`UniqueGames.DKKMS.EncodedGapReducesPoly`, with a CSLib Frontier polynomial-time certificate
for the wire map. The original machine proof lives in `Attic/KhotODonnellV1`.

The source promise problem is over `UniqueGames.DKKMS.MultWeightedGame` with alphabet size at most
a fixed `K`. The unrestricted graph map has superpolynomial output length even on satisfiable
one-edge games. Their graph encodings have at least `4 ^ (t + 1)` bits for inputs of length
`(t + 1) ^ 2 + 4 * t + 42`. See `not_computableInPolyTime_write_koGraphComputable_on_yes`.
The one-edge identity game on a singleton alphabet inhabits the bounded YES promise for every
positive `K`.

`UniqueGames.DKKMS.maxCutGain_holds` splits the parameter range at `ε = 1/1200`; above that
threshold its NO bound exceeds `1`, so for those `ε` the statement holds for every graph.
-/
