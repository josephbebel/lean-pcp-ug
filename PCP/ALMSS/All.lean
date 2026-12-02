import PCP.ALMSS.BerlekampWelch
import PCP.ALMSS.BestPoly
import PCP.ALMSS.BivariateStitch
import PCP.ALMSS.Defs
import PCP.ALMSS.Lemma66
import PCP.ALMSS.LineChart
import PCP.ALMSS.LineLocal
import PCP.ALMSS.PlaneConsistency
import PCP.ALMSS.Plurality
import PCP.ALMSS.PolyMatrixKernel
import PCP.ALMSS.Strong

/-!
# Arora–Lund–Motwani–Sudan–Szegedy line-vs-point low-degree test

Imports every module of the `PCP/ALMSS` component: the constant-error line-point low-degree test
of Arora, Lund, Motwani, Sudan and Szegedy (*Proof Verification and the Hardness of
Approximation Problems*, Appendix A, Theorem 65), culminating in
`PCP.ALMSS.almss_strong_unconditional`, which is used to prove
`PCP.RazSafra.rs97_theorem6_linePoint`.
-/
