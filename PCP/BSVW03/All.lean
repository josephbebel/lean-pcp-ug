import PCP.BSVW03.AffineTest
import PCP.BSVW03.AffineTestFourier
import PCP.BSVW03.AffineTestSoundness
import PCP.BSVW03.Agreement
import PCP.BSVW03.Basic
import PCP.BSVW03.CayleyMixing
import PCP.BSVW03.CayleySpectrum
import PCP.BSVW03.EpsilonOrthogonal
import PCP.BSVW03.LTCConstruction
import PCP.BSVW03.LocallyTestableCodes
import PCP.BSVW03.LowDegree.AugmentedTest
import PCP.BSVW03.LowDegree.Characterization
import PCP.BSVW03.LowDegree.Correction
import PCP.BSVW03.LowDegree.IterationArithmetic
import PCP.BSVW03.LowDegree.Lemma44
import PCP.BSVW03.LowDegree.LineSampling
import PCP.BSVW03.LowDegree.OneRoundCorrection
import PCP.BSVW03.LowDegree.OriginLineOracle
import PCP.BSVW03.LowDegree.PlaneBivariate
import PCP.BSVW03.LowDegree.Test
import PCP.BSVW03.LowDegree.Theorem41
import PCP.BSVW03.ShortPCP
import PCP.BSVW03.Structured.ConstraintCompleteness
import PCP.BSVW03.Structured.ConstraintSurface
import PCP.BSVW03.Structured.LocalDAG
import PCP.BSVW03.Structured.Outer
import PCP.BSVW03.Structured.OuterCompleteness
import PCP.BSVW03.Structured.SingleFieldReduction
import PCP.BSVW03.Structured.SurfaceVerifier
import PCP.BSVW03.ThreeProver.ClauseSampling
import PCP.BSVW03.ThreeProver.ClauseVerifier
import PCP.BSVW03.ThreeProver.Completeness
import PCP.BSVW03.ThreeProver.Outer
import PCP.BSVW03.ThreeProver.Theorem61Circuit
import PCP.BSVW03.ThreeProver.Theorem61Parameters
import PCP.BSVW03.ThreeProver.ThreeSATCircuit

/-!
# Ben-Sasson–Sudan–Vadhan–Wigderson: low-degree tests and short PCPs via ε-biased sets

This module imports every module of the `PCP.BSVW03` component, the formalization of Ben-Sasson,
Sudan, Vadhan and Wigderson (BSVW03), *Randomness-efficient Low Degree Tests and Short PCPs via
Epsilon-Biased Sets* (STOC'03): ε-biased sets and the derandomized affineness test (§2–3), the
derandomized low-degree test (Theorem 4.1), the locally testable codes of §5 (`lemma5_1`,
`theorem5_2`) and the short PCPs of §6.
-/
