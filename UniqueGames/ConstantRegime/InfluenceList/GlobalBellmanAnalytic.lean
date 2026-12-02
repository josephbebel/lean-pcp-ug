import UniqueGames.ConstantRegime.InfluenceList.GlobalBellman

/-!
# Analytic Route-1 data for the global Bellman extension

`GlobalBellmanExtension.lean` gives the finite long-code consequences of a
global Bellman comparison function.  This file lowers the black-box surface:
instead of assuming the finite one-coordinate replacement theorem directly, it
assumes the analytic pointwise data produced by the intended Whitney/convolution
extension:

* agreement with `borellJRegularized` on `[0,1]^2`;
* product domination and global Lipschitz control;
* nonnegative mixed derivative and the global Borell Hessian inequality;
* a mixed-third pointwise Taylor upper bound.

From these data we prove the weighted finite one-coordinate replacement field
of `GlobalBellmanRoute1Contract`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators

noncomputable section

section
open Probability

variable {Ω : Type*} [Fintype Ω]

theorem _root_.Probability.FiniteProbabilityMass.avg_const_mul (mass : FiniteProbabilityMass Ω) (c : ℝ) (f : Ω → ℝ) :
    mass.avg (fun ω : Ω => c * f ω) = c * mass.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, mass.weight ω * (c * f ω))
        = ∑ ω : Ω, c * (mass.weight ω * f ω) := by
          refine Finset.sum_congr rfl ?_
          intro ω _hω
          ring
    _ = c * ∑ ω : Ω, mass.weight ω * f ω := by
          rw [Finset.mul_sum]

end

/--
Analytic data produced by the Route-1 global Bellman extension theorem.

The fields `Jx`, `Jy`, `Jxx`, `Jxy`, and `Jyy` are named analytic controls
rather than definitional derivatives.  This keeps the downstream finite
replacement proof independent of the eventual implementation details of the
Whitney/convolution construction.
-/
structure GlobalBellmanAnalyticExtension (rho delta : ℝ) : Type where
  J : ℝ → ℝ → ℝ
  Jx : ℝ → ℝ → ℝ
  Jy : ℝ → ℝ → ℝ
  Jxx : ℝ → ℝ → ℝ
  Jxy : ℝ → ℝ → ℝ
  Jyy : ℝ → ℝ → ℝ
  lipConst : ℝ
  thirdConst : ℝ
  lipConst_nonneg : 0 ≤ lipConst
  thirdConst_nonneg : 0 ≤ thirdConst
  agreement :
    ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        J x y = borellJRegularized rho delta x y
  productDomination :
    ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        x * y ≤ J x y + 3 * delta
  lipschitz :
    ∀ x y x' y' : ℝ,
      |J x y - J x' y'|
        ≤ lipConst * (|x - x'| + |y - y'|)
  mixed_nonneg : ∀ x y : ℝ, 0 ≤ Jxy x y
  borellHessian :
    ∀ x y s t : ℝ,
      Jxx x y * s ^ (2 : ℕ) + 2 * rho * Jxy x y * (s * t) +
        Jyy x y * t ^ (2 : ℕ) ≤ 0
  mixedThirdTaylor :
    ∀ x y a b : ℝ,
      J (x + a) (y + b) - J x y
        ≤
      Jx x y * a + Jy x y * b +
        (1 / 2) * Jxx x y * a ^ (2 : ℕ) +
        Jxy x y * (a * b) +
        (1 / 2) * Jyy x y * b ^ (2 : ℕ) +
        thirdConst * (|a| ^ (2 : ℕ) * |b| + |a| * |b| ^ (2 : ℕ))

namespace GlobalBellmanAnalyticExtension

variable {rho delta : ℝ} (ext : GlobalBellmanAnalyticExtension rho delta)

namespace FiniteProbabilityMass
open Probability

variable {X Y : Type} [Fintype X] [Fintype Y]

/--
Average the global mixed-third Taylor inequality over a weighted coordinate
pair.  This is the analytic-to-probabilistic bridge before applying the Borell
Hessian cancellation.
-/
theorem pairMixedThirdTaylorAverage_le
    (mass : FiniteProbabilityMass (X × Y))
    (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {alpha beta cov : ℝ}
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = alpha)
    (hB2 : mass.rightSecondMoment B = beta)
    (hcov : mass.pairProductAvg A B = cov) :
    mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2)) - ext.J x y
      ≤
    (1 / 2) * ext.Jxx x y * alpha +
      ext.Jxy x y * cov +
      (1 / 2) * ext.Jyy x y * beta +
      ext.thirdConst * mass.pairMixedThirdMoment A B := by
  let linearQuadMixed : X × Y → ℝ := fun xy =>
    ext.Jx x y * A xy.1 + ext.Jy x y * B xy.2 +
      (1 / 2) * ext.Jxx x y * A xy.1 ^ (2 : ℕ) +
      ext.Jxy x y * (A xy.1 * B xy.2) +
      (1 / 2) * ext.Jyy x y * B xy.2 ^ (2 : ℕ) +
      ext.thirdConst *
        (|A xy.1| ^ (2 : ℕ) * |B xy.2| + |A xy.1| * |B xy.2| ^ (2 : ℕ))
  have hpoint :
      ∀ xy : X × Y,
        ext.J (x + A xy.1) (y + B xy.2) - ext.J x y
          ≤ linearQuadMixed xy := by
    intro xy
    exact ext.mixedThirdTaylor x y (A xy.1) (B xy.2)
  have havg_sub :
      mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2)) -
          ext.J x y
        =
      mass.avg (fun xy : X × Y =>
        ext.J (x + A xy.1) (y + B xy.2) - ext.J x y) := by
    rw [mass.avg_sub_const]
  have havg_le :
      mass.avg (fun xy : X × Y =>
          ext.J (x + A xy.1) (y + B xy.2) - ext.J x y)
        ≤ mass.avg linearQuadMixed :=
    mass.avg_le_of_pointwise hpoint
  have hright :
      mass.avg linearQuadMixed =
        ext.Jx x y * mass.leftAvg A +
          ext.Jy x y * mass.rightAvg B +
          (1 / 2) * ext.Jxx x y * mass.leftSecondMoment A +
          ext.Jxy x y * mass.pairProductAvg A B +
          (1 / 2) * ext.Jyy x y * mass.rightSecondMoment B +
          ext.thirdConst * mass.pairMixedThirdMoment A B := by
    unfold linearQuadMixed
    rw [FiniteProbabilityMass.avg_add]
    rw [FiniteProbabilityMass.avg_add]
    rw [FiniteProbabilityMass.avg_add]
    rw [FiniteProbabilityMass.avg_add]
    rw [FiniteProbabilityMass.avg_add]
    rw [FiniteProbabilityMass.avg_const_mul]
    rw [FiniteProbabilityMass.avg_const_mul]
    rw [FiniteProbabilityMass.avg_const_mul]
    rw [FiniteProbabilityMass.avg_const_mul]
    rw [FiniteProbabilityMass.avg_const_mul]
    rw [FiniteProbabilityMass.avg_const_mul]
    rfl
  calc
    mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2)) - ext.J x y
        =
      mass.avg (fun xy : X × Y =>
        ext.J (x + A xy.1) (y + B xy.2) - ext.J x y) := havg_sub
    _ ≤ mass.avg linearQuadMixed := havg_le
    _ =
      ext.Jx x y * mass.leftAvg A +
        ext.Jy x y * mass.rightAvg B +
        (1 / 2) * ext.Jxx x y * mass.leftSecondMoment A +
        ext.Jxy x y * mass.pairProductAvg A B +
        (1 / 2) * ext.Jyy x y * mass.rightSecondMoment B +
        ext.thirdConst * mass.pairMixedThirdMoment A B := hright
    _ =
      (1 / 2) * ext.Jxx x y * alpha +
        ext.Jxy x y * cov +
        (1 / 2) * ext.Jyy x y * beta +
        ext.thirdConst * mass.pairMixedThirdMoment A B := by
          rw [hAmean, hBmean, hA2, hB2, hcov]
          ring

/--
Finite weighted one-coordinate replacement obtained from the analytic global
Bellman data.  This proves the replacement field needed by
`GlobalBellmanRoute1Contract`.
-/
theorem pairReplacement_le
    (mass : FiniteProbabilityMass (X × Y))
    (x y : ℝ) (A : X → ℝ) (B : Y → ℝ)
    {alpha beta K : ℝ}
    (hmax : mass.PairMaximalCorrelationAtMost rho)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hK : 0 ≤ K)
    (hAmean : mass.leftAvg A = 0)
    (hBmean : mass.rightAvg B = 0)
    (hA2 : mass.leftSecondMoment A = alpha)
    (hB2 : mass.rightSecondMoment B = beta)
    (hA4 : mass.leftFourthAbsMoment A ≤ (K * alpha) ^ (2 : ℕ))
    (hB4 : mass.rightFourthAbsMoment B ≤ (K * beta) ^ (2 : ℕ)) :
    mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2))
      ≤ ext.J x y + ext.thirdConst * K * mixedMomentError alpha beta := by
  let cov : ℝ := mass.pairProductAvg A B
  have hcov_abs :
      |cov| ≤ rho * (Real.sqrt alpha * Real.sqrt beta) := by
    have hmax' := hmax A B hAmean hBmean
    simpa [cov, hA2, hB2] using hmax'
  have hcov :
      cov ≤ rho * (Real.sqrt alpha * Real.sqrt beta) :=
    (le_abs_self cov).trans hcov_abs
  have htaylor :=
    pairMixedThirdTaylorAverage_le
      (ext := ext) mass x y A B hAmean hBmean hA2 hB2 (by rfl : mass.pairProductAvg A B = cov)
  have hquad :
      (1 / 2) * ext.Jxx x y * alpha + ext.Jxy x y * cov +
          (1 / 2) * ext.Jyy x y * beta ≤ 0 :=
    borellQuadraticContribution_nonpos
      (Jxx := ext.Jxx x y) (Jxy := ext.Jxy x y) (Jyy := ext.Jyy x y)
      (ρ := rho) (α := alpha) (β := beta) (cov := cov)
      halpha hbeta (ext.mixed_nonneg x y) hcov (ext.borellHessian x y)
  have hmixed :
      mass.pairMixedThirdMoment A B ≤ K * mixedMomentError alpha beta :=
    mass.pairMixedThirdMoment_le_of_sqrtFourthMomentBounds A B hA2 hB2
      (FiniteProbabilityMass.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq
        mass (fun xy : X × Y => A xy.1) halpha hK
        (by simpa [FiniteProbabilityMass.leftFourthAbsMoment] using hA4))
      (FiniteProbabilityMass.sqrt_fourthAbsMoment_le_of_fourthAbsMoment_le_sq
        mass (fun xy : X × Y => B xy.2) hbeta hK
        (by simpa [FiniteProbabilityMass.rightFourthAbsMoment] using hB4))
  have hrem :
      ext.thirdConst * mass.pairMixedThirdMoment A B
        ≤ ext.thirdConst * (K * mixedMomentError alpha beta) :=
    mul_le_mul_of_nonneg_left hmixed ext.thirdConst_nonneg
  have hinc :
      mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2)) - ext.J x y
        ≤ ext.thirdConst * K * mixedMomentError alpha beta := by
    calc
      mass.avg (fun xy : X × Y => ext.J (x + A xy.1) (y + B xy.2)) - ext.J x y
          ≤
        (1 / 2) * ext.Jxx x y * alpha +
          ext.Jxy x y * cov +
          (1 / 2) * ext.Jyy x y * beta +
          ext.thirdConst * mass.pairMixedThirdMoment A B := htaylor
      _ ≤ 0 + ext.thirdConst * (K * mixedMomentError alpha beta) :=
            add_le_add hquad hrem
      _ = ext.thirdConst * K * mixedMomentError alpha beta := by ring
  linarith

end FiniteProbabilityMass

/--
Convert analytic global Bellman extension data into the Route-1 contract used
by the long-code tensorization layer.
-/
def toRoute1Contract : GlobalBellmanRoute1Contract rho delta where
  J := ext.J
  lipConst := ext.lipConst
  replacementConst := ext.thirdConst
  lipConst_nonneg := ext.lipConst_nonneg
  replacementConst_nonneg := ext.thirdConst_nonneg
  agreement := ext.agreement
  productDomination := ext.productDomination
  lipschitz := ext.lipschitz
  oneCoordinateReplacement := by
    intro X Y instX instY mass x y A B alpha beta K hmax
      halpha hbeta hK hAmean hBmean hA2 hB2 hA4 hB4
    exact FiniteProbabilityMass.pairReplacement_le
      (ext := ext) mass x y A B hmax
      halpha hbeta hK hAmean hBmean hA2 hB2 hA4 hB4

end GlobalBellmanAnalyticExtension

end

end UniqueGames.ConstantRegime
