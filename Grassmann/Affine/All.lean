import Grassmann.Affine.BLR.AdditiveRobust
import Grassmann.Affine.BLR.AffineExact
import Grassmann.Affine.BLR.AffineRobust
import Grassmann.Affine.BLR.ApproxHomomorphism
import Grassmann.Affine.Cocycle.BLR
import Grassmann.Affine.Cocycle.Basic
import Grassmann.Affine.Cocycle.CodeDistance
import Grassmann.Affine.Cocycle.Completion
import Grassmann.Affine.Cocycle.Exactification
import Grassmann.Affine.Cocycle.Integration
import Grassmann.Affine.Cocycle.Zero
import Grassmann.Affine.FiniteDifference.Basic
import Grassmann.Affine.FiniteDifference.CoveredCube
import Grassmann.Affine.FiniteDifference.Degree
import Grassmann.Affine.FiniteDifference.DegreeCode
import Grassmann.Affine.FiniteDifference.Derivative
import Grassmann.Affine.FiniteDifference.FullTest
import Grassmann.Affine.FiniteDifference.Induction
import Grassmann.Affine.FiniteDifference.InductionSamples
import Grassmann.Affine.FiniteDifference.PolynomialBridge
import Grassmann.Affine.FiniteDifference.PolynomialEval
import Grassmann.Affine.FiniteDifference.SemidirectGroup
import Grassmann.Affine.Flat.AffineTransport
import Grassmann.Affine.Flat.Basic
import Grassmann.Affine.Flat.Carrier
import Grassmann.Affine.Flat.Duality
import Grassmann.Affine.Flat.Quadrilateral
import Grassmann.Affine.Flat.QuotientCounts
import Grassmann.Affine.Flat.Semilinear
import Grassmann.Affine.Gluing.CoreAgreement
import Grassmann.Affine.Gluing.ExactAffine
import Grassmann.Affine.Gluing.ExactLowDegree
import Grassmann.Affine.Gluing.ExactPoint
import Grassmann.Affine.Gluing.Exactification
import Grassmann.Affine.Gluing.LocalAgreement
import Grassmann.Affine.Gluing.RestrictionExactification
import Grassmann.Affine.Graph.Adjacency
import Grassmann.Affine.Graph.Conductance
import Grassmann.Affine.Graph.Degree
import Grassmann.Affine.Graph.Expansion
import Grassmann.Affine.Plurality.AffineDecoder
import Grassmann.Affine.Plurality.Basic
import Grassmann.Affine.Plurality.Existence
import Grassmann.Affine.Plurality.PointDecoder
import Grassmann.Affine.PrimeField.Interpolation
import Grassmann.Affine.PrimeField.MultivariateBridge
import Grassmann.Affine.PrimeField.Newton
import Grassmann.Affine.PrimeField.NewtonExpansion
import Grassmann.Affine.PrimeField.PolynomialBridge
import Grassmann.Affine.PrimeField.RobustAgreement
import Grassmann.Affine.PrimeField.RobustReedMuller
import Grassmann.Affine.PrimeField.UnivariateBridge
import Grassmann.Affine.ReedMuller.CoreAgreement
import Grassmann.Affine.ReedMuller.CoveredCubeAgreement
import Grassmann.Affine.ReedMuller.CoveredCubePolynomialAgreement
import Grassmann.Affine.ReedMuller.Exactification
import Grassmann.Affine.ReedMuller.PluralityDecoder
import Grassmann.Affine.ReedMuller.RobustAgreement
import Grassmann.Affine.RobustSoundness.BaseCase
import Grassmann.Affine.RobustSoundness.Constructors
import Grassmann.Affine.RobustSoundness.FullBaseCase
import Grassmann.Affine.RobustSoundness.InductionStep
import Grassmann.Affine.RobustSoundness.Interface
import Grassmann.Affine.Sampler.CarrierCorePair
import Grassmann.Affine.Sampler.CarrierMarginal
import Grassmann.Affine.Sampler.CarrierNonempty
import Grassmann.Affine.Sampler.Concentration
import Grassmann.Affine.Sampler.CorePair
import Grassmann.Affine.Sampler.Incidence
import Grassmann.Affine.Sampler.PolynomialSpotting
import Grassmann.Affine.Sampler.SecondMoment

/-!
# Affine Grassmann toolkit

Imports every module of the `Grassmann/Affine` toolkit: the affine Blum–Luby–Rubinfeld (BLR)
linearity test, the finite-difference low-degree test and its robust soundness (Reed–Muller over
prime fields), affine-flat counting and the samplers built on it, the affine Grassmann graph and
its expansion, plurality decoding, and the gluing of local affine or low-degree views into a
global function. These are the ingredients of the subspace-versus-point arguments in the style of
Moshkovitz–Raz and Dinur–Harsha–Kindler.
-/
