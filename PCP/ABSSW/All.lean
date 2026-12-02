import PCP.ABSSW.Algorithm10.Degree
import PCP.ABSSW.Algorithm10.Division
import PCP.ABSSW.Algorithm10.Endpoint
import PCP.ABSSW.Algorithm10.MultiDivide
import PCP.ABSSW.Algorithm10.Operational
import PCP.ABSSW.Algorithm10.Output
import PCP.ABSSW.Algorithm10.Prover
import PCP.ABSSW.Algorithm8.Basic
import PCP.ABSSW.Algorithm8.Corrected.Basic
import PCP.ABSSW.Algorithm8.Corrected.Claim73
import PCP.ABSSW.Algorithm8.Corrected.Completeness
import PCP.ABSSW.Algorithm8.Corrected.ConstantSoundness
import PCP.ABSSW.Algorithm8.Corrected.FiniteVerifier
import PCP.ABSSW.Algorithm8.Corrected.GlobalClaim73
import PCP.ABSSW.Algorithm8.Corrected.Line8
import PCP.ABSSW.Algorithm8.Corrected.Proof
import PCP.ABSSW.Algorithm8.Corrected.PropernessTrace
import PCP.ABSSW.Algorithm8.Corrected.Queries
import PCP.ABSSW.Algorithm8.Corrected.QuerySchedule
import PCP.ABSSW.Algorithm8.Corrected.RecoveredClaim
import PCP.ABSSW.Algorithm8.Corrected.Recovery
import PCP.ABSSW.Algorithm8.Corrected.RecoveryAssembly
import PCP.ABSSW.Algorithm8.Corrected.ScalarRecovery
import PCP.ABSSW.Algorithm8.Corrected.ValidityTrace
import PCP.ABSSW.Algorithm8.Corrected.Verifier
import PCP.ABSSW.Algorithm8.Global
import PCP.ABSSW.Algorithm8.PropernessGlobal
import PCP.ABSSW.Algorithm8.PropernessSoundness
import PCP.ABSSW.Algorithm8.PropernessZeroSoundness
import PCP.ABSSW.Algorithm8.Section7Soundness
import PCP.ABSSW.Algorithm8.Soundness
import PCP.ABSSW.Algorithm9.Aligned
import PCP.ABSSW.Algorithm9.Certificates
import PCP.ABSSW.Algorithm9.Comparison
import PCP.ABSSW.Algorithm9.Global
import PCP.ABSSW.Algorithm9.GlobalEndpoint
import PCP.ABSSW.Algorithm9.GlobalProbability
import PCP.ABSSW.Algorithm9.LineCheck
import PCP.ABSSW.Algorithm9.Verifier
import PCP.ABSSW.BooleanBLR
import PCP.ABSSW.Endgame.FiniteParameters
import PCP.ABSSW.Endgame.FiniteSoundness
import PCP.ABSSW.Endgame.FixedShiftMargins
import PCP.ABSSW.Endgame.ParameterSelection
import PCP.ABSSW.Endgame.PropernessSelection
import PCP.ABSSW.Endgame.PropernessWitness
import PCP.ABSSW.Endgame.SharedShift
import PCP.ABSSW.Endgame.ShiftPredicates
import PCP.ABSSW.Endgame.ShiftSelections
import PCP.ABSSW.Endgame.UniformMargins
import PCP.ABSSW.Endgame.ValiditySelection
import PCP.ABSSW.Endgame.ValidityWitness
import PCP.ABSSW.Endgame.WitnessAssembly
import PCP.ABSSW.Endgame.WitnessSoundness
import PCP.ABSSW.Hadamard
import PCP.ABSSW.LDT.Algorithm6
import PCP.ABSSW.LDT.Algorithm6Soundness
import PCP.ABSSW.LDT.RootOfUnity
import PCP.ABSSW.LDT.Warmup
import PCP.ABSSW.LDT.Weighted
import PCP.ABSSW.Section7.AllSizes
import PCP.ABSSW.Section7.ConcreteVerifier
import PCP.ABSSW.Section7.FinalTheorem
import PCP.ABSSW.Section7.FiniteField
import PCP.ABSSW.Section7.GraphCompleteness
import PCP.ABSSW.Section7.GraphEncoding
import PCP.ABSSW.Section7.GraphVerifier
import PCP.ABSSW.Section7.InputEmbedding
import PCP.ABSSW.Section7.Parameters
import PCP.ABSSW.Section7.ResourceBounds
import PCP.ABSSW.Section7.ThreeColor
import PCP.ABSSW.SetMultilinear
import PCP.ABSSW.VanishingCertificate
import PCP.ABSSW.ZeroGrid
import PCP.ABSSW.ZeroGridSoundness

/-!
# Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, A simple algebraic proof of the PCP theorem (ECCC TR26-134)

This file imports every module of the `PCP/ABSSW` component, the formalization of ECCC
TR26-134. Its main result is `exists_pos_section7CorrectedBarycentricPCP`: for all large `n`,
graph three-colourability on `n` vertices has a binary PCP with perfect completeness, a constant
soundness gap, 251 bit queries, polynomial proof length and logarithmic randomness. The
verifier is Section 7's Algorithm 8 with the barycentric low-degree test in place of the report's
root-of-unity syntax check (see the component's errata).
-/
