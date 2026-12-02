import Probability.FDist.UniformOn
import Games.Weighted.LabelCoverBridge
import Games.Weighted.Sanity
import Games.Weighted.EdgeGameBridge
import Probability.FDist.Noise
import Games.Weighted.EdgeSampling

/-!
# Weighted games

This module imports the weighted-game modules of `Games.Weighted` and the probability tools they
use: the agreement theorems between the weighted and uniform label-cover values, and the noise and
sampling operations from which a distribution-sampled test is built.

* `Probability.FDist.UniformOn`: `FDist.uniformOn`, the uniform law on a nonempty `Finset`.
* `Games.Weighted.LabelCoverBridge`: the map `LabelCover → Games.Game`, with the agreement
  theorems `winProb_toGame` and `value_toGame`.
* `Games.Weighted.Sanity`: a concrete instance on which both sides of the agreement theorem
  equal `1/2`.
* `Games.Weighted.EdgeGameBridge`: the map `Games.Fortification.EGame →
  UniqueGames.DKKMS.WeightedGame`, with `value_toWeightedGame`, and the composite
  `weightedGameOfLabelCover_value`.
* `Probability.FDist.Noise`: mixtures, the noise kernel, and the `ρ`-correlated pair law
  (`corrPair`, `corrPairPi`) with its marginals and degenerate parameters.
* `Games.Weighted.EdgeSampling`: vertex marginals, conditioning on an endpoint, and the
  disintegration identity.

The worked example `UniqueGames.RichGames.LongCodeTest` is not imported here: it depends on
`UniqueGames.RichGames.LongCodeReduction`, which itself imports these modules.
-/
