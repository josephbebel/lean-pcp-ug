import PCP.Hastad.Completeness
import PCP.Hastad.Composition.Outer
import PCP.Hastad.Composition.RaoGap
import PCP.Hastad.Composition.RaoGapTheorem4
import PCP.Hastad.Composition.RaoPCPTheorem4
import PCP.Hastad.Composition.Uniform
import PCP.Hastad.Edge.FoldedMax3Lin
import PCP.Hastad.Edge.InnerGap
import PCP.Hastad.Edge.Max3LinMultiplicity
import PCP.Hastad.Edge.Verifier
import PCP.Hastad.FoldedMax3Lin
import PCP.Hastad.FoldedValue
import PCP.Hastad.Fourier
import PCP.Hastad.GlobalSoundness
import PCP.Hastad.InnerGap
import PCP.Hastad.Max3Lin
import PCP.Hastad.Max3LinMultiplicity
import PCP.Hastad.NoiseDecay
import PCP.Hastad.NoiseMultiplicity
import PCP.Hastad.NoiseSoundness
import PCP.Hastad.PCPTheorem
import PCP.Hastad.RaoCorollary6
import PCP.Hastad.Soundness
import PCP.Hastad.Verifier

/-!
# Håstad, *Some optimal inapproximability results*: the 3-query MAX-3LIN verifier

This file imports every module of the `PCP/Hastad` component, the formalization of Håstad's
three-query long-code verifier for MAX-3LIN: the verifier and its Fourier-analytic soundness
analysis, the folded and edge-sampled variants, the weighted MAX-3LIN instances they define, and
the composition with Rao's parallel repetition theorem.  The main result is the weighted MAX-3LIN
gap `1 - η` versus `1/2 + η` for problems that reduce to projection games of arbitrarily small
soundness (`PCP.Hastad.PCPTheorem`).
-/
