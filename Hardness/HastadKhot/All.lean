import Hardness.HastadKhot.AlmostDisjoint.Decoding
import Hardness.HastadKhot.AlmostDisjoint.Factor
import Hardness.HastadKhot.AlmostDisjoint.Fourier
import Hardness.HastadKhot.AlmostDisjoint.Test
import Hardness.HastadKhot.Basic.EdgeDists
import Hardness.HastadKhot.Basic.Fourier
import Hardness.HastadKhot.Basic.Gap
import Hardness.HastadKhot.Basic.RepairCollapse
import Hardness.HastadKhot.Basic.Soundness
import Hardness.HastadKhot.Basic.Test
import Hardness.HastadKhot.Folding
import Hardness.HastadKhot.Graph.Decoding
import Hardness.HastadKhot.Graph.Fourier
import Hardness.HastadKhot.Graph.Soundness
import Hardness.HastadKhot.Graph.SquaringLemma
import Hardness.HastadKhot.Graph.SymmDiff
import Hardness.HastadKhot.Graph.Test
import Hardness.HastadKhot.Iterated.Fixing
import Hardness.HastadKhot.Iterated.Test
import Hardness.HastadKhot.Main
import Hardness.HastadKhot.Max3LinGap
import Hardness.HastadKhot.ProjShrink.Arith
import Hardness.HastadKhot.ProjShrink.Bridge
import Hardness.HastadKhot.ProjShrink.Core
import Hardness.HastadKhot.ProjShrink.Restrict
import Hardness.HastadKhot.ProjShrink.Split
import Hardness.HastadKhot.TwoProver

/-!
# Håstad–Khot, query efficient PCPs with perfect completeness

Imports every module of the `Hardness/HastadKhot` component, the formalization of Håstad and Khot,
*Query Efficient PCPs with Perfect Completeness* (Theory of Computing 1, 2005): the two-prover
protocol and its repetition, folding, the basic test, the almost-disjoint-sets and graph iterated
tests with their Fourier soundness analyses, and the main theorem `hastadKhot_main`, a
`4k + k²`-query PCP with perfect completeness and soundness `2^{-k²} + ε`.
-/
