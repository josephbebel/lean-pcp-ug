import Slice.BlockBump.Defs
import Slice.BlockBump.FiberCounting
import Slice.BlockBump.FiberIdentity
import Slice.BlockBump.Monotonicity
import Slice.BlockBump.Compression
import Slice.BlockBump.CoordinateBump
import Slice.BlockBump.BlockSizeMonotone

/-!
# Block bump argument for left-compressed families

This module imports the block-bump development on the Johnson slice.  For a family `U` of
`r`-subsets with conditional means `αᵢ = E[1_U | i ∈ S]`: when `U` is left-compressed the `αᵢ`
decrease in `i`, the sum of the `αᵢ` over a block `[0, m)` has an exact fiber formula, and a large
block average forces a single coordinate with large conditional mean.  An arbitrary family is
reduced to a left-compressed one by compression.  The parts are:

* `Slice.BlockBump.Defs`: `blockAvgConditional`, `hasSingletonBump` and a counting lemma.
* `Slice.BlockBump.FiberCounting`, `Slice.BlockBump.FiberIdentity`: fiber-sum counting and the
  block-average identity `sum_conditionalMean_block_identity`.
* `Slice.BlockBump.Monotonicity`: `alpha_monotone`, `block_avg_ge_mean`.
* `Slice.BlockBump.Compression`: `compressionPotential` and left-compression by strict potential
  decrease, ending in `compress_to_leftCompressed`.
* `Slice.BlockBump.CoordinateBump`: `block_bump_implies_coordinate_bump`.
* `Slice.BlockBump.BlockSizeMonotone`: monotonicity of `blockAvgConditional` in the block size,
  and the extension to arbitrary blocks by a permutation.

## Main results

* `sum_conditionalMean_block_identity`: for left-compressed `U`, the sum of conditional means
  over a block `A_m = [0, m)` decomposes as
  `∑_{i<m} αᵢ = (1/θN) · E_F[|F ∩ A_m| · T(F) + min{T(F), |A_m \ F|}]`, where `θ = r/n`,
  `N = n - r + 1`, `F` ranges over `(r-1)`-subsets and `T(F) = fiberCount(F)`.

* `block_avg_ge_mean`: for left-compressed families, the block average over `[0, m)`
  is at least the global mean `μ` (since conditional means are monotone decreasing).

* `block_bump_implies_coordinate_bump`: if the block average is at least `μ + κμ²`,
  then some coordinate `i ∈ [0, m)` has `αᵢ ≥ μ + κμ²`.

* `compress_to_leftCompressed`: any family can be compressed to a left-compressed family with
  equal cardinality and no smaller sum of `f`, for any `f` that does not decrease under shifts.

## Mathematical strategy

1. Fiber decomposition: express conditional means `αᵢ = E[1_U | i ∈ S]` via
   fiber sums, using the pair decomposition `(S, y) ↔ (F, x)` where `S = F ∪ {x}`.

2. Left-compression structure: for left-compressed `U`, the accepted coordinates
   in each fiber form an initial segment of size `T(F) = fiberCount(F)`,
   which gives the min formula for block contributions.

3. Monotonicity: conditional means satisfy `α₀ ≥ α₁ ≥ ⋯ ≥ α_{n-1}`
   (`alpha_monotone`), so the prefix average dominates the global average.

4. Rearrangement: compression preserves cardinality and does not decrease sums of
   functions that do not decrease under shifts, which justifies reducing to the left-compressed
   case.
-/
