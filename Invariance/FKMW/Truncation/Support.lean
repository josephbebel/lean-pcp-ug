import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import ForMathlib.Data.Nat.DescFactorialRatio
import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Boolean.Cube.MonomialCoeff
import Boolean.Cube.Influence
import Invariance.FKMW.Influence.YoungCoeffBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.Smooth.SliceRaw
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Truncation.Lipschitz
import Invariance.FKMW.Truncation.LipschitzError
import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentHalf
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.Cutoff.SliceMixture
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.Mass.Positivity

/-!
# Right-hand side of the truncation argument

Names the cube-influence budget `truncationTauCube`, the kernel constant
`truncationKernelThird`, and the explicit right-hand side `truncationPackagingRhs` of the
truncated invariance bound, and proves the scale-back inequalities that multiply a bound for the
rescaled test by the truncation height `Mtr`.
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real MeasureTheory Slice.Fourier

noncomputable section

/-- The cube-influence budget used in the truncation argument for a degree-`d` slice function with
slice influences at most `τslice`:
`(2n / (p(1-p)(n-d))) (1 + 4d²/(p(1-p)n)) τslice + (2d / (p(1-p)(n-d))) (1 + 4d²/(p(1-p)n)) · 2`. -/
def truncationTauCube (n d : ℕ) (p τslice : ℝ) : ℝ :=
  ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
      (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice +
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))

/-- The constant `K₃ = ∫ |φ_k'''|` of the `k`-th mollifier kernel `φ_k`, which multiplies the
third-order Taylor term in the smooth invariance bound. -/
def truncationKernelThird (k : ℕ) : ℝ :=
  ∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|

/-- The explicit right-hand side of the truncated invariance bound with truncation height `Mtr`,
Lipschitz constant `C`, cube influence budget `τcube` and kernel constant `K3`: the sum of the
slice-to-cube term `max Mtr C · √d · (1/p + 1/(1-p))`, the Lindeberg term
`(Mtr K3 / 6) (1/√(p(1-p)) + 3) · n · √((replaceOnK p)^(2d) τcube³)`, and twice the
mollification error `max Mtr C · rOut`. -/
def truncationPackagingRhs
    (n d k : ℕ) (p Mtr C τcube K3 : ℝ) : ℝ :=
  ((max Mtr C) * Real.sqrt d * (1 / p + 1 / (1 - p))) +
    (((Mtr * K3) / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
      ((n : ℝ) * Real.sqrt ((((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
    (2 * (max Mtr C) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)

/-- Scale-back step: if the rescaled test satisfies `L ≤ C' A + (K3/6) B + δ + δ` with
`Mtr C' = max Mtr C` and `δ = C' ρ`, then
`Mtr L ≤ max Mtr C · A + (Mtr K3/6) B + 2 max Mtr C · ρ`. -/
theorem truncation_scale_back_bound
    {Mtr C C' A B δ K3 ρ L : ℝ}
    (hMtr : 0 < Mtr)
    (hL : L ≤ (C' * A) + ((K3 / 6) * B) + δ + δ)
    (hMC : Mtr * C' = max Mtr C)
    (hδ : δ = C' * ρ) :
    Mtr * L ≤ (max Mtr C) * A + ((Mtr * K3) / 6) * B + 2 * (max Mtr C) * ρ := by
  have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
  have hscaled := mul_le_mul_of_nonneg_left hL hMtr_nonneg
  have hδ_scale : Mtr * δ = (max Mtr C) * ρ := by
    calc
      Mtr * δ = Mtr * (C' * ρ) := by rw [hδ]
      _ = (Mtr * C') * ρ := by ring
      _ = (max Mtr C) * ρ := by rw [hMC]
  have hδδ_scale : Mtr * (δ + δ) = 2 * (max Mtr C) * ρ := by
    calc
      Mtr * (δ + δ) = Mtr * δ + Mtr * δ := by ring
      _ = 2 * (Mtr * δ) := by ring
      _ = 2 * ((max Mtr C) * ρ) := by rw [hδ_scale]
      _ = 2 * (max Mtr C) * ρ := by ring
  have hK3_scale : Mtr * (K3 / 6) = (Mtr * K3) / 6 := by
    ring
  calc
    Mtr * L ≤ Mtr * ((C' * A) + ((K3 / 6) * B) + δ + δ) := hscaled
    _ = (Mtr * (C' * A) + Mtr * ((K3 / 6) * B)) + Mtr * (δ + δ) := by ring
    _ = ((max Mtr C) * A + ((Mtr * K3) / 6) * B) + 2 * (max Mtr C) * ρ := by
      rw [show Mtr * (C' * A) = (max Mtr C) * A by calc
            Mtr * (C' * A) = (Mtr * C') * A := by ring
            _ = (max Mtr C) * A := by rw [hMC],
          show Mtr * ((K3 / 6) * B) = ((Mtr * K3) / 6) * B by
            calc
              Mtr * ((K3 / 6) * B) = (Mtr * (K3 / 6)) * B := by ring
              _ = ((Mtr * K3) / 6) * B := by rw [hK3_scale],
          hδδ_scale]
    _ = (max Mtr C) * A + ((Mtr * K3) / 6) * B + 2 * (max Mtr C) * ρ := by ring

/-- Multiplying `L ≤ T1 + (δ + (δ + T2))` by `Mtr > 0` and rewriting each scaled term. -/
theorem truncation_scale_back_nested
    {Mtr δ L T1 T2 U1 U2 Uδ : ℝ}
    (hMtr : 0 < Mtr)
    (hL : L ≤ T1 + (δ + (δ + T2)))
    (hT1 : Mtr * T1 = U1)
    (hT2 : Mtr * T2 = U2)
    (hδ : Mtr * δ = Uδ) :
    Mtr * L ≤ U1 + U2 + 2 * Uδ := by
  have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
  have hscaled := mul_le_mul_of_nonneg_left hL hMtr_nonneg
  calc
    Mtr * L ≤ Mtr * (T1 + (δ + (δ + T2))) := hscaled
    _ = Mtr * T1 + (Mtr * δ + (Mtr * δ + Mtr * T2)) := by ring
    _ = U1 + (Uδ + (Uδ + U2)) := by rw [hT1, hδ, hT2]
    _ = U1 + U2 + 2 * Uδ := by ring

/-- Multiplying `L ≤ T1 + T2 + δ + δ` by `Mtr > 0` and rewriting each scaled term. -/
theorem truncation_scale_back_four_sum
    {Mtr δ L T1 T2 U1 U2 Uδ : ℝ}
    (hMtr : 0 < Mtr)
    (hL : L ≤ T1 + T2 + δ + δ)
    (hT1 : Mtr * T1 = U1)
    (hT2 : Mtr * T2 = U2)
    (hδ : Mtr * δ = Uδ) :
    Mtr * L ≤ U1 + U2 + 2 * Uδ := by
  have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
  have hscaled := mul_le_mul_of_nonneg_left hL hMtr_nonneg
  calc
    Mtr * L ≤ Mtr * (T1 + T2 + δ + δ) := hscaled
    _ = Mtr * T1 + Mtr * T2 + Mtr * δ + Mtr * δ := by ring
    _ = U1 + U2 + Uδ + Uδ := by rw [hT1, hT2, hδ]
    _ = U1 + U2 + 2 * Uδ := by ring

end

end Invariance.FKMW
