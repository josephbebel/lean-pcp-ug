import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open Finset

/-!
# Cube-to-Gaussian invariance by Lindeberg telescoping

This file sets up the measure-theoretic part of the Lindeberg replacement argument of
Mossel–O'Donnell–Oleszkiewicz (MOO) for smooth test functions:

* the standardized Bernoulli coordinates and the standard Gaussian coordinates are realized
  on a single product probability space `Ω n = (Fin n → Bool × ℝ)`;
* the expectation is telescoped by swapping one coordinate at a time;
* since the one-step bound may depend on the already-swapped set `s`, a `Finset.sup'`
  (maximum) over `s` gives a bound depending only on the coordinate, to which the basic
  telescope applies.

The final bound is stated in terms of the right-hand side of
`Lindeberg.singleSwap_bound_poly`; bounding that quantity through influences and
hypercontractivity is done in other files of `Invariance.FKMW.CubeGaussian`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

/-! ### Common probability space -/

variable {n : ℕ}

/-- One coordinate of the common space: a Boolean (cube) component and a real (Gaussian)
component. -/
abbrev Coord := Bool × ℝ

/-- The coordinate marginal: Bernoulli(`p`) on the `Bool` component times the standard
Gaussian on the `ℝ` component. -/
noncomputable def μCoord (p : ℝ) : Measure Coord :=
  (CubeMeasure.bernoulliBool p).prod (ProbabilityTheory.gaussianReal 0 1)

lemma μCoord_isProbabilityMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (μCoord p) := by
  classical
  -- Product of probability measures is a probability measure.
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  -- `Measure.prod` carries an instance.
  dsimp [μCoord]
  infer_instance

/-- The common product space carrying both the cube and the Gaussian coordinates. -/
abbrev Ω (n : ℕ) : Type := Fin n → Coord

/-- The product probability measure `μCoord p ^ n` on `Ω n`. -/
noncomputable def μ (n : ℕ) (p : ℝ) : Measure (Ω n) :=
  Measure.pi (fun _ : Fin n => μCoord p)

lemma μ_isProbabilityMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (μ (n := n) p) := by
  classical
  have : IsProbabilityMeasure (μCoord p) := μCoord_isProbabilityMeasure (p := p) hp0 hp1
  dsimp [μ]
  infer_instance

/-! ### Standardized coordinates -/

/-- The standardized Bernoulli value `(𝟙[b] - p) / √(p(1-p))`, of mean `0` and variance `1`
under Bernoulli(`p`) when `0 < p < 1`. -/
noncomputable def stdBool (p : ℝ) : Bool → ℝ :=
  fun b => (((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p)))

/-- The standardized cube coordinates `X i ω = stdBool p (ω i).1`. -/
noncomputable def X (n : ℕ) (p : ℝ) : Fin n → Ω n → ℝ :=
  fun i ω => stdBool p (ω i).1

/-- The Gaussian coordinates `Y i ω = (ω i).2`. -/
noncomputable def Y (n : ℕ) : Fin n → Ω n → ℝ :=
  fun i ω => (ω i).2

/-! ### Mapping the common space to cube/Gaussian product spaces -/

/-- Projection of the common space to the Boolean cube `Fin n → Bool`. -/
noncomputable def projBool (n : ℕ) : Ω n → (Fin n → Bool) :=
  fun ω i => (ω i).1

/-- Projection of the common space to Gaussian space `Fin n → ℝ`. -/
noncomputable def projGauss (n : ℕ) : Ω n → (Fin n → ℝ) :=
  fun ω i => (ω i).2

/-- Unapplied (η-expanded) form of `projGauss`.  The auto-generated equation lemma for
`projGauss` only fires on fully applied occurrences `projGauss n ω i`, so rewriting an
occurrence of the bare function `projGauss n` (e.g. inside `Measure.map`) needs this. -/
lemma projGauss_eq (n : ℕ) : projGauss n = fun (ω : Ω n) (i : Fin n) => (ω i).2 := rfl

/-- The Gaussian marginal of `μ n p` is the standard Gaussian measure: integrating
`F ∘ projGauss n` against `μ n p` gives `Gaussian.gaussianMean n F`. -/
lemma integral_comp_projGauss_eq_gaussianMean (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω, F (projGauss n ω) ∂(μ (n := n) p)) =
      Gaussian.gaussianMean n F := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (μCoord p) := μCoord_isProbabilityMeasure (p := p) hp0 hp1
  have : IsProbabilityMeasure (μ (n := n) p) := μ_isProbabilityMeasure (n := n) (p := p) hp0 hp1
  -- Push forward `μ` along the Gaussian projection: marginal is `gaussianPi`.
  -- We use `Measure.pi_map_pi` coordinatewise, then rewrite the marginals.
  have hmap :
      (μ (n := n) p).map (projGauss n) =
        Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    -- Coordinatewise maps `Coord → ℝ` are a.e.-measurable.
    have hmeas : ∀ i : Fin n, AEMeasurable (fun c : Coord => c.2) (μCoord p) := by
      intro i
      exact measurable_snd.aemeasurable
    have hcoord :
        (μCoord p).map (fun c : Coord => c.2) = ProbabilityTheory.gaussianReal 0 1 := by
      -- Mapping a product measure by `snd` yields `(μ₁ univ) • μ₂`.
      -- Here `μ₁` is a probability measure, so the scalar is `1`.
      have hmass : CubeMeasure.bernoulliBool p (Set.univ : Set Bool) = 1 := by
        simpa using (measure_univ (μ := CubeMeasure.bernoulliBool p))
      have huniv : ({false, true} : Set Bool) = (Set.univ : Set Bool) := by
        ext b; cases b <;> simp
      have hmass' : CubeMeasure.bernoulliBool p ({false, true} : Set Bool) = 1 := by
        have : CubeMeasure.bernoulliBool p ({false, true} : Set Bool) =
            CubeMeasure.bernoulliBool p (Set.univ : Set Bool) := by
          simp
        exact this.trans hmass
      -- Use the product-measure `snd` map formula.
      simp [μCoord, hmass']
    -- Apply `Measure.pi_map_pi` and rewrite the marginal maps using `hcoord`.
    have hpi :
        (Measure.pi (fun _ : Fin n => μCoord p)).map (fun ω i => (ω i).2) =
          Measure.pi (fun _ : Fin n => (μCoord p).map (fun c : Coord => c.2)) := by
      simpa using
        (Measure.pi_map_pi (μ := fun _ : Fin n => μCoord p)
          (f := fun _ : Fin n => fun c : Coord => c.2) hmeas)
    -- Fold back `μ`/`projGauss` and simplify the RHS.
    simpa [μ, projGauss_eq, hcoord] using hpi
  -- Rewrite via `integral_map` and the computed pushforward measure.
  have hφ : AEMeasurable (projGauss n) (μ (n := n) p) := by
    -- `projGauss` is a pi-lambda of the coordinate maps `ω ↦ (ω i).2`.
    refine AEMeasurable.of_eval (μ := μ (n := n) p) (f := projGauss n) ?_
    intro i
    exact (measurable_snd.comp (measurable_pi_apply i)).aemeasurable
  have hFm : AEStronglyMeasurable F ((μ (n := n) p).map (projGauss n)) :=
    hF.aestronglyMeasurable
  -- `integral_map` gives the equality in the `map` direction.
  have hint :=
    (MeasureTheory.integral_map (μ := μ (n := n) p) (φ := projGauss n) hφ hFm).symm
  -- Now rewrite the RHS integral over the mapped measure using `hmap`.
  -- `gaussianMean` is an integral over `gaussianPi`.
  simpa [Gaussian.gaussianMean, hmap] using hint

/-! ### Lindeberg telescope (abstract bound) -/

set_option linter.unusedVariables false
/-- Lindeberg telescope on the common space: if swapping coordinate `k` into the Gaussian
coordinate at stage `s` (with `k ∉ s`) changes `𝔼 ψ(p(·))` by at most `step s k`, then the total
change from all-cube to all-Gaussian coordinates is at most `∑ k, stepSup step k`, the maximum
of `step s k` over stages `s`. -/
theorem abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup
    {n : ℕ} (p : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (ψ : ℝ → ℝ) (step : Finset (Fin n) → Fin n → ℝ)
    (hstep :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        |∫ ω, ψ (p.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) i ω))
            ∂(μ (n := n) p0)
            - ∫ ω, ψ (p.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
            ∂(μ (n := n) p0)|
          ≤ step s k) :
    |∫ ω, ψ (p.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω))
          ∂(μ (n := n) p0)
        - ∫ ω, ψ (p.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω))
          ∂(μ (n := n) p0)|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n) step k := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) := μ_isProbabilityMeasure (n := n) (p := p0) hp0 hp1
  -- This is exactly the `stepSup` telescope lemma, specialized to `F z = ψ(p.eval z)`.
  simpa using
    (LindebergTelescope.abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum_stepSup
      (μ := μ (n := n) p0) (n := n)
      (x := X n p0) (y := Y n)
      (F := fun z _ => ψ (p.eval z))
      (step := step) hstep)

end CubeGaussian

end
