import Hardness.ThreeLin.Basic
import Hardness.ThreeLin.FoldedEnumeration.EncodedSource
import Hardness.ThreeLin.FoldedEnumeration.FrontierHardness
import Hardness.ThreeLin.FoldedEnumeration.GraphGap
import Hardness.ThreeLin.FoldedEnumeration.Value
import Hardness.ThreeLin.FoldedEnumeration.FrontierWriter
import Hardness.ThreeLin.FrontierSource
import Hardness.ThreeLin.GraphGame
import Hardness.ThreeLin.KMSCorollary
import Hardness.ThreeLin.FrontierKMS
import Hardness.ThreeLin.Regular.ArithmeticFrontier
import Hardness.ThreeLin.KMSWire
import Hardness.ThreeLin.Regular.Bundle
import Hardness.ThreeLin.Regular.Complete
import Hardness.ThreeLin.Regular.Construction
import Hardness.ThreeLin.Regular.Degree
import Hardness.ThreeLin.Regular.Gadget
import Hardness.ThreeLin.Regular.Gap
import Hardness.ThreeLin.Regular.Numbering
import Hardness.ThreeLin.Regular.Sound
import Hardness.ThreeLin.Regular.Thin
import Hardness.ThreeLin.RegularFP.EquationCount
import Hardness.ThreeLin.RegularFP.FrontierWriter
import Hardness.ThreeLin.RegularFP.FrontierSlots
import Hardness.ThreeLin.RegularFP.FrontierLabels
import Hardness.ThreeLin.RegularFP.Rot
import Hardness.ThreeLin.Regular.Expander
import Hardness.ThreeLin.Regular.FrontierExpander
import Hardness.ThreeLin.Regular.FrontierReduction
import Hardness.ThreeLin.RegularFP.Spec
import Hardness.ThreeLin.UniformCover

/-!
# NP and 3SAT to regular Gap-3Lin in polynomial time

This file imports every module of the `Hardness/ThreeLin` component, which proves that regular
`Gap3Lin` is NP-hard under polynomial-time gap reductions (`gap3Lin_poly_of_mem_NP`): Dinur's
constraint-graph gap, then Rao's parallel repetition with Håstad's folded long-code test, then a
regularization to every variable occurring equally often. This is the source problem for the
reductions of Dinur–Khot–Kindler–Minzer–Safra (DKKMS, 2-to-2 games) and Khot–Minzer–Safra (KMS,
independent sets and Grassmann graphs).
-/
