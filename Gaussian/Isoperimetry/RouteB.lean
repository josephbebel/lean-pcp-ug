import Gaussian.Isoperimetry.Roadmap
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.Isoperimetry.Euclidean.Distance
import Gaussian.Isoperimetry.Euclidean.HalfspaceMeasure
import Gaussian.Isoperimetry.Euclidean.HalfspaceThickening
import Gaussian.Isoperimetry.L1IndicatorApprox
import Gaussian.Isoperimetry.L1SetTransfer
open Finset

/-!
# Gaussian isoperimetry from noise stability: intermediate statements

This file states, as `def ... : Prop`, the intermediate statements of a proof of the Gaussian
isoperimetric inequality from Borell's noise-stability theorem (the namespace calls this
strategy "route B"). None of them is asserted or proved here:

1. A **two-set** version of the Borell noise-stability bound:
   `P[X ∈ A, Y ∈ B] ≤ borellJ(μ(A), μ(B), ρ)`.
2. A Euclidean version of the bound on thickenings from noise stability.
3. The limiting statement that turns the `ρ`-dependent inequalities into the sharp
   thickening bound `Φ(Φ⁻¹(μ(A)) + s)`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory
open Classical

namespace BobkovIsoperimetryRouteB

/-!
## Basic ambient measures and coordinate projections
-/

/-- The standard Gaussian measure on `Fin n → ℝ`. -/
noncomputable abbrev μCoord (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

/-- The product of `n` copies of `bivariateGaussian ρ` on `Fin n → ℝ × ℝ`; for `|ρ| ≤ 1` this
is the law of `n` independent `ρ`-correlated pairs of standard Gaussians. -/
noncomputable abbrev μBivCoord (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/-- The first coordinates `x` of a vector of pairs `(xᵢ, yᵢ)`. -/
abbrev xCoords {n : ℕ} : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
/-- The second coordinates `y` of a vector of pairs `(xᵢ, yᵢ)`. -/
abbrev yCoords {n : ℕ} : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2

/-!
## 1) Two-set Borell bound (coordinate model)

`set_noise_stability_le_borellJ` (in `Gaussian.Isoperimetry.L1SetTransfer`) is the one-set case
`A = B`. The argument below needs the two-set version.
-/

/-- The two-set Borell bound in the coordinate model: for measurable `A`, `B` and `0 < ρ < 1`,
the probability that a `ρ`-correlated Gaussian pair `(X, Y)` has `X ∈ A` and `Y ∈ B` is at most
`borellJ (μ A) (μ B) ρ`. -/
def SetNoiseStability_le_borellJ₂ (n : ℕ) (A B : Set (Fin n → ℝ)) (ρ : ℝ) : Prop :=
  MeasurableSet A →
    MeasurableSet B →
      (0 < ρ ∧ ρ < 1) →
        let μn := μCoord n
        let μ2n := μBivCoord n ρ
        ((μ2n {xy | xCoords xy ∈ A ∧ yCoords xy ∈ B}).toReal : ℝ) ≤
          borellJ (μn.real A) (μn.real B) ρ

/-!
## 2) Euclidean versions

The metric-dependent objects (`dist`, `Metric.thickening`) live on `GaussianSpaceEuc n`,
not on the coordinate type `Fin n → ℝ` (which carries the sup metric).
The Euclidean analogues of the coordinate statements transport the bivariate coupling through
`euclideanToCoord`.
-/

/-- The first coordinates of a vector of pairs, as a point of `GaussianSpaceEuc n`. -/
noncomputable abbrev xCoordsEuc {n : ℕ} (xy : Fin n → ℝ × ℝ) : GaussianSpaceEuc n :=
  euclideanToCoord n (xCoords xy)

/-- The second coordinates of a vector of pairs, as a point of `GaussianSpaceEuc n`. -/
noncomputable abbrev yCoordsEuc {n : ℕ} (xy : Fin n → ℝ × ℝ) : GaussianSpaceEuc n :=
  euclideanToCoord n (yCoords xy)

/-- The two-set Borell bound on `GaussianSpaceEuc n`: for measurable `A`, `B` and `0 < ρ < 1`,
`P[X ∈ A, Y ∈ B] ≤ borellJ (μ A) (μ B) ρ` for a `ρ`-correlated Gaussian pair `(X, Y)`. -/
def SetNoiseStabilityEuc_le_borellJ₂ (n : ℕ) (A B : Set (GaussianSpaceEuc n)) (ρ : ℝ) : Prop :=
  MeasurableSet A →
    MeasurableSet B →
      (0 < ρ ∧ ρ < 1) →
        let μ := gaussianMeasureEuc n
        let μ2 := μBivCoord n ρ
        ((μ2 {xy | xCoordsEuc (n := n) xy ∈ A ∧ yCoordsEuc (n := n) xy ∈ B}).toReal : ℝ) ≤
          borellJ (μ.real A) (μ.real B) ρ

/-!
## 3) Euclidean thickening bound from complement noise stability

The Euclidean-metric version of `thickening_from_noise_stability`: it bounds the complement
measure `μ((A)_s)ᶜ` by a tail term plus the probability that both coordinates of the
`ρ`-correlated pair lie in `Aᶜ`, divided by the small-noise probability `p(s,ρ)`.
-/

/-- The thickening bound from noise stability: for measurable `A`, `s > 0` and every `R > 0`,
there is `ρ₀ < 1` such that for `ρ₀ < ρ < 1`, with `p = P[‖W‖ < (s/2)/√(1-ρ²)]` for a standard
Gaussian `W`, we have `p > 0` and
`μ (thickening s A)ᶜ ≤ μ {R < ‖x‖} + P[X ∈ Aᶜ, Y ∈ Aᶜ] / p`. -/
def ThickeningFromNoiseStabilityEuc (n : ℕ) (A : Set (GaussianSpaceEuc n)) (s : ℝ) : Prop :=
  MeasurableSet A →
    (0 < s) →
      let μ := gaussianMeasureEuc n
      ∀ R : ℝ, 0 < R →
        ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 < 1 ∧
          ∀ ρ : ℝ, ρ0 < ρ ∧ ρ < 1 →
            let μ2 := μBivCoord n ρ
            let p : ℝ :=
              ((μCoord n)
                {w : Fin n → ℝ | ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2)}).toReal
            0 < p ∧
              μ.real (Metric.thickening s A)ᶜ ≤
                μ.real {x : GaussianSpaceEuc n | R < ‖x‖} +
                  (μ2 {xy | xCoordsEuc (n := n) xy ∈ Aᶜ ∧ yCoordsEuc (n := n) xy ∈ Aᶜ}).toReal / p

/-!
## 4) Limits used in the final step

The sharp bound follows by sending `R → ∞` and `ρ → 1`. This needs:

* Gaussian tail: `μ{‖x‖ > R} → 0` as `R → ∞`.
* Small-noise probability: `p(s,ρ) → 1` as `ρ → 1⁻`.
-/

/-- The Gaussian tail `μ {x | R < ‖x‖}` tends to `0` as `R → ∞`. -/
def GaussianTail_tendsto_zero (n : ℕ) : Prop :=
  let μ := gaussianMeasureEuc n
  Filter.Tendsto (fun R : ℝ => μ.real {x : GaussianSpaceEuc n | R < ‖x‖}) Filter.atTop (nhds 0)

/-- For `s > 0`, the small-noise probability `P[‖W‖ < (s/2)/√(1-ρ²)]` of a standard Gaussian
`W` on `Fin n → ℝ` (sup norm) tends to `1` as `ρ → 1⁻`. -/
def SmallNoiseProb_tendsto_one (n : ℕ) (s : ℝ) : Prop :=
  0 < s →
    let μn := μCoord n
    Filter.Tendsto
      (fun ρ : ℝ =>
        ((μn {w : Fin n → ℝ | ‖w‖ < (s / 2) / Real.sqrt (1 - ρ ^ 2)}).toReal : ℝ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1)

/-!
## 5) The isoperimetric inequality

The sharp thickening bound, obtained by choosing `ρ` and `R` in terms of each other.

A proof would use:
* `ThickeningFromNoiseStabilityEuc`
* `SetNoiseStabilityEuc_le_borellJ₂` applied to `Aᶜ`
* the halfspace computation `halfspace_thickening_measure_euclidean`
* monotonicity and continuity properties of `borellJ`
-/

/-- The Gaussian isoperimetric inequality for thickenings: for measurable `A` and `s > 0`,
`μ (thickening s A) ≥ Φ(Φ⁻¹(μ A) + s)`.

Since `stdNormalQuantile` is `0` outside `(0, 1)`, this proposition is false for `A = ∅`
(the left side is `0` and the right side is `Φ(s) > 0`); a provable version needs `0 < μ A`. -/
def GaussianIsoperimetricInequalityEuc_RouteB (n : ℕ) (A : Set (GaussianSpaceEuc n)) (s : ℝ) : Prop :=
  MeasurableSet A →
    (0 < s) →
      let μ := gaussianMeasureEuc n
      μ.real (Metric.thickening s A) ≥ stdNormalCDF (stdNormalQuantile (μ.real A) + s)

end BobkovIsoperimetryRouteB

end Gaussian
