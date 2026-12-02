import PCP.DFKRS.AdaptiveComposition
import PCP.DFKRS.AdaptiveReaderRate
import PCP.DFKRS.Arithmetization.GlobalSystem
import PCP.DFKRS.Arithmetization.Restriction
import PCP.DFKRS.Arithmetization.StageCoordinate
import PCP.DFKRS.Arithmetization.StageCoordinateProduct
import PCP.DFKRS.Arithmetization.SumcheckTree
import PCP.DFKRS.Arithmetization.System
import PCP.DFKRS.CRConstructor
import PCP.DFKRS.Composition
import PCP.DFKRS.ConcreteSourcePackaging
import PCP.DFKRS.CurveExtension.GlobalSystem
import PCP.DFKRS.CurveExtension.Interpolation
import PCP.DFKRS.CurveExtension.Lemma58
import PCP.DFKRS.CurveExtension.SharedSystem
import PCP.DFKRS.CurveExtension.Simulation
import PCP.DFKRS.CurveExtension.Sumcheck
import PCP.DFKRS.CurveExtension.SumcheckSystem
import PCP.DFKRS.CurveExtension.Verifier
import PCP.DFKRS.EarlyCRComposition
import PCP.DFKRS.ExplicitReadSystem
import PCP.DFKRS.Extensions.Basic
import PCP.DFKRS.Extensions.Linearization
import PCP.DFKRS.Extensions.PowerSubstitution
import PCP.DFKRS.FiniteCRSchedule
import PCP.DFKRS.FiniteReduction
import PCP.DFKRS.UniformDegreeGaps
import PCP.DFKRS.UniformStopping
import PCP.DFKRS.Foundations
import PCP.DFKRS.Linearization.ActivePart
import PCP.DFKRS.Linearization.CoefficientPackaging
import PCP.DFKRS.Linearization.CurveVerifier
import PCP.DFKRS.Linearization.GlobalSystem
import PCP.DFKRS.Linearization.Interpolation
import PCP.DFKRS.Linearization.MultiActiveSystem
import PCP.DFKRS.Linearization.Representation
import PCP.DFKRS.Linearization.System
import PCP.DFKRS.Linearization.Uniformization
import PCP.DFKRS.Linearization.Verifier
import PCP.DFKRS.MainReduction
import PCP.DFKRS.MainTheorem
import PCP.DFKRS.Reader
import PCP.DFKRS.RestrictedReader
import PCP.DFKRS.SourcePackaging
import PCP.DFKRS.SubspaceVsPoint.AmbientLocalReader
import PCP.DFKRS.SubspaceVsPoint.AmbientSubspaceBounds
import PCP.DFKRS.SubspaceVsPoint.CRBaseBridge
import PCP.DFKRS.SubspaceVsPoint.Claim413
import PCP.DFKRS.SubspaceVsPoint.Claims47To416
import PCP.DFKRS.SubspaceVsPoint.ConcreteLocalReader
import PCP.DFKRS.SubspaceVsPoint.FixedTupleSoundness
import PCP.DFKRS.SubspaceVsPoint.Lemma42
import PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete
import PCP.DFKRS.SubspaceVsPoint.Lemma46
import PCP.DFKRS.SubspaceVsPoint.LinePairBounds
import PCP.DFKRS.SubspaceVsPoint.PlanePairThreshold
import PCP.DFKRS.SubspaceVsPoint.PlanePointBounds
import PCP.DFKRS.SubspaceVsPoint.PlanePointReconstruction
import PCP.DFKRS.SubspaceVsPoint.RazSafraBridge
import PCP.DFKRS.SubspaceVsPoint.ReaderSoundness
import PCP.DFKRS.SubspaceVsPoint.RechartDim3Soundness
import PCP.DFKRS.SubspaceVsPoint.RechartedPlaneBounds
import PCP.DFKRS.SubspaceVsPoint.RestrictedActiveReader
import PCP.DFKRS.SubspaceVsPoint.Sampler
import PCP.DFKRS.Sumcheck
import PCP.DFKRS.SystemRepresentation
import PCP.DFKRS.TerminalProductCheck

/-!
# DFKRS: PCP characterizations of NP, towards a polynomially-small error-probability

Imports every module of the `PCP/DFKRS` component, the formalization of the
Dinur–Fischer–Kindler–Raz–Safra paper: the Subspace-vs-Point test, the
Composition-Recursion reader construction of Section 4, the sum-check and linearization
steps of Section 5, and the reduction with explicit finite schedule conditions
(`PCP.DFKRS.FiniteReduction`).
-/
