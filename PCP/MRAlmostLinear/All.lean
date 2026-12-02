import PCP.MRAlmostLinear.Algorithms
import PCP.MRAlmostLinear.Curve.BadScalars
import PCP.MRAlmostLinear.Curve.Balancing
import PCP.MRAlmostLinear.Curve.Interpolation
import PCP.MRAlmostLinear.Curve.RandomAnchor
import PCP.MRAlmostLinear.DinurComposition
import PCP.MRAlmostLinear.HonestCompleteness
import PCP.MRAlmostLinear.HonestCompletenessFinal
import PCP.MRAlmostLinear.Lemma35SharpDecoding
import PCP.MRAlmostLinear.PointCertificate
import PCP.MRAlmostLinear.PowerSubstitution
import PCP.MRAlmostLinear.Reader.LargeAnswer
import PCP.MRAlmostLinear.Reader.Soundness
import PCP.MRAlmostLinear.Reader.SoundnessGeneral
import PCP.MRAlmostLinear.SharpHeavyListBound
import PCP.MRAlmostLinear.Statements

/-!
# Moshkovitz–Raz, Sub-constant error probabilistically checkable proof of almost-linear size

Imports every module of the `PCP/MRAlmostLinear` component, a partial formalization of
Moshkovitz–Raz (MR), *Sub-constant error probabilistically checkable proof of almost-linear
size*.  The paper's main result (Theorem 2) is a seven-query PCP verifier for 3SAT with
almost-linear proof size and error `2^{-Ω((log n)^α)}`.  The component contains the testers
and readers of Sections 3–7 of the paper, their soundness lemmas, honest-prover completeness
of the balanced curve reader (Lemma 7.2), and the statements of the paper's lemmas for the
concrete testers and readers in `PCP.MRAlmostLinear.Statements`.
-/
