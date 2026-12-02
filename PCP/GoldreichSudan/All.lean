import PCP.GoldreichSudan.BSVW.AugmentedTester
import PCP.GoldreichSudan.BSVW.BinaryCategorywise
import PCP.GoldreichSudan.BSVW.CanonicalLine
import PCP.GoldreichSudan.BSVW.FamilyAssembly
import PCP.GoldreichSudan.BSVW.FamilyParameters
import PCP.GoldreichSudan.BSVW.LTCAdapter
import PCP.GoldreichSudan.BSVW.LTCFamily
import PCP.GoldreichSudan.BSVW.ProjectiveOrigin
import PCP.GoldreichSudan.BSVW.Prop53Composition
import PCP.GoldreichSudan.BSVW.QueryCoverage
import PCP.GoldreichSudan.BSVW.Theorem52
import PCP.GoldreichSudan.BSVW.Theorem52Rate
import PCP.GoldreichSudan.Basic
import PCP.GoldreichSudan.Codes.BinaryBlockTransport
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.Codes.BinaryMessageCode
import PCP.GoldreichSudan.Codes.BlockCode
import PCP.GoldreichSudan.Codes.FSCode
import PCP.GoldreichSudan.Codes.FriedlSudan
import PCP.GoldreichSudan.Codes.InnerMultilinear
import PCP.GoldreichSudan.Codes.RegularizedTruncatedFS
import PCP.GoldreichSudan.Codes.TruncatedFS
import PCP.GoldreichSudan.CorollaryA4.AnalyticSchedule
import PCP.GoldreichSudan.CorollaryA4.Encoding
import PCP.GoldreichSudan.CorollaryA4.Family
import PCP.GoldreichSudan.CorollaryA4.FrontierGuardedCircuits
import PCP.GoldreichSudan.CorollaryA4.FrontierImageCircuits
import PCP.GoldreichSudan.CorollaryA4.FrontierJointCircuit
import PCP.GoldreichSudan.CorollaryA4.FrontierJointSize
import PCP.GoldreichSudan.CorollaryA4.Resources
import PCP.GoldreichSudan.CorollaryA4.Schedule
import PCP.GoldreichSudan.CorollaryA4.Transport
import PCP.GoldreichSudan.GapPCS
import PCP.GoldreichSudan.GapPCSFrontierCircuit
import PCP.GoldreichSudan.Headline
import PCP.GoldreichSudan.InnerVerifier.BalancedProp53
import PCP.GoldreichSudan.InnerVerifier.Composition
import PCP.GoldreichSudan.InnerVerifier.Hadamard
import PCP.GoldreichSudan.InnerVerifier.Linear
import PCP.GoldreichSudan.InnerVerifier.QuantitativeProp53
import PCP.GoldreichSudan.IteratedMIPComposition
import PCP.GoldreichSudan.Lemma56.Conditions.Five
import PCP.GoldreichSudan.Lemma56.Conditions.Four
import PCP.GoldreichSudan.Lemma56.Conditions.Seven
import PCP.GoldreichSudan.Lemma56.Conditions.Six
import PCP.GoldreichSudan.Lemma56.Conditions.Three
import PCP.GoldreichSudan.Lemma56.Conditions.Two
import PCP.GoldreichSudan.Lemma56.ConstraintTable
import PCP.GoldreichSudan.Lemma56.Construction
import PCP.GoldreichSudan.Lemma56.CurveCorrection
import PCP.GoldreichSudan.Lemma56.Regular.Arithmetic
import PCP.GoldreichSudan.Lemma56.Regular.Composition
import PCP.GoldreichSudan.Lemma56.Regular.ConcreteData
import PCP.GoldreichSudan.Lemma56.Regular.Correction
import PCP.GoldreichSudan.Lemma56.Regular.Extraction
import PCP.GoldreichSudan.Lemma56.Regular.FinalZero
import PCP.GoldreichSudan.Lemma56.Regular.FirstDegree
import PCP.GoldreichSudan.Lemma56.Regular.LevelZeroDegree
import PCP.GoldreichSudan.Lemma56.Regular.Parameters
import PCP.GoldreichSudan.Lemma56.Regular.RestrictDegree
import PCP.GoldreichSudan.Lemma56.Regular.RuleStep
import PCP.GoldreichSudan.Lemma56.Regular.Verifier
import PCP.GoldreichSudan.Lemma56.SameWitness.BinaryTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.CanonicalTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.CurveTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.HeadPadding
import PCP.GoldreichSudan.Lemma56.SameWitness.InputPolynomialTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.InputTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.LineTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.LocalAnswer
import PCP.GoldreichSudan.Lemma56.SameWitness.LocalTuple
import PCP.GoldreichSudan.Lemma56.SameWitness.OracleUniqueness
import PCP.GoldreichSudan.Lemma56.SameWitness.Oracles
import PCP.GoldreichSudan.Lemma56.SameWitness.ProportionalMismatch
import PCP.GoldreichSudan.Lemma56.SameWitness.RuleZeroRow
import PCP.GoldreichSudan.Lemma56.WidthThree
import PCP.GoldreichSudan.Lemma56.WidthThreeTable
import PCP.GoldreichSudan.PCPComposition
import PCP.GoldreichSudan.StageThree.Assembly
import PCP.GoldreichSudan.StageThree.Basic
import PCP.GoldreichSudan.StageThree.Global
import PCP.GoldreichSudan.StageThree.MIP
import PCP.GoldreichSudan.StageThree.Resources
import PCP.GoldreichSudan.StageThree.Soundness
import PCP.GoldreichSudan.StageThree.Totalized
import PCP.GoldreichSudan.StageThree.Uniformized
import PCP.GoldreichSudan.StageThree.Verifier
import PCP.GoldreichSudan.StageTwo
import PCP.GoldreichSudan.Theorem21
import PCP.GoldreichSudan.Theorem22.Distance
import PCP.GoldreichSudan.Theorem22.OuterLines
import PCP.GoldreichSudan.Theorem22.PartOne
import PCP.GoldreichSudan.Theorem22.PartTwo
import PCP.GoldreichSudan.Theorem22.SampledInner
import PCP.GoldreichSudan.Theorem22.SampledTester
import PCP.GoldreichSudan.Theorem22.WindowDensity
import PCP.GoldreichSudan.Theorem22.WindowRate
import PCP.GoldreichSudan.Theorem22.WindowTail
import PCP.GoldreichSudan.Theorem57.Family
import PCP.GoldreichSudan.Theorem57.MainCode
import PCP.GoldreichSudan.Theorem57.Rate
import PCP.GoldreichSudan.Theorem57.StageTwoRate
import PCP.GoldreichSudan.ThreeProver
import PCP.GoldreichSudan.ThreeQuery
import PCP.GoldreichSudan.TwoIP

/-!
# Goldreich–Sudan, Locally Testable Codes and PCPs of Almost-Linear Length

Imports every module of the `PCP.GoldreichSudan` component, the formalization of Oded Goldreich
and Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length* (ECCC TR02-050):
locally testable codes and PCPs of almost-linear length, with the headline Theorems 2.1–2.3
stated in `PCP.GoldreichSudan.Headline`. The `BSVW` folder applies these codes to
Lemma 5.1 and Theorem 5.2 of Ben-Sasson, Sudan, Vadhan and Wigderson, *Randomness-efficient Low
Degree Tests and Short PCPs via Epsilon-Biased Sets*.
-/
