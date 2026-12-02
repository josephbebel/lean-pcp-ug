import PCP.HPS.Baseline
import PCP.HPS.Basic
import PCP.HPS.BiasedSet
import PCP.HPS.CircuitOfPredicate
import PCP.HPS.CircuitEncoding
import PCP.HPS.DnfLayout
import PCP.HPS.Encoding
import PCP.HPS.FrontierParser
import PCP.HPS.FrontierSource
import PCP.HPS.FrontierValidity
import PCP.HPS.FrontierVerifier
import PCP.HPS.GapAmplification
import PCP.HPS.RawProgram
import PCP.HPS.SatReduction
import PCP.HPS.ThreeSATReduction

/-!
# Håstad–Phillips–Safra, A well-characterized approximation problem (IPL 1993)

Imports every module of the `PCP.HPS` component, the formalization of J. Håstad, S. Phillips and
S. Safra, *A well-characterized approximation problem*: the quadratic-solvability problem `QS_p`,
the NP-completeness of its exact version (Theorem 4.2) and the gap amplification through an
`ε`-biased set (Theorem 4.1), which together give a gap-preserving reduction from circuit
satisfiability to gap-`QS_p`.
-/
