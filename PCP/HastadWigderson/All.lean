import PCP.HastadWigderson.GraphTest
import PCP.HastadWigderson.ImprovedAnalysis
import PCP.HastadWigderson.PCPGraphTest
import PCP.HastadWigderson.PCPLargerFields
import PCP.HastadWigderson.RuszaSzemeredi
import PCP.HastadWigderson.ZpGraphTest
import PCP.HastadWigderson.ZpImprovedAnalysis

/-!
# Håstad–Wigderson, Simple analysis of graph tests for linearity and PCP

Imports every module of the `PCP/HastadWigderson` component, the formalization of Håstad and
Wigderson's "Simple analysis of graph tests for linearity and PCP": the Fourier analysis of the
graph linearity test over `𝔽₂` and `ℤ_p`, its improved analysis, and the resulting PCP soundness
bounds (Theorem 4.15).
-/
