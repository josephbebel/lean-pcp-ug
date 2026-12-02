import Invariance.FKMW.CubeGaussian.Telescoped
import Gaussian.Measure.Moments
import Gaussian.Measure.HigherMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
open Finset

/-!
# Gaussian moments on the common cube/Gaussian product space

Under `μCoord p0` and the product measure `μ n p0` on `Ω n = Fin n → Bool × ℝ`, the Gaussian
coordinate `(ω k).2` has moments

  E[(ω k).2] = 0,  E[((ω k).2)²] = 1,  E[((ω k).2)³] = 0,  E[((ω k).2)⁴] = 3.

The moments of the standardized Bernoulli coordinate are in
`Invariance.FKMW.CubeGaussian.Moments.Higher`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

-- Moments of the Gaussian factor of `μCoord p0`.
lemma integral_snd_μCoord_eq_zero (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) :
    ∫ c : Coord, c.2 ∂(μCoord p0) = 0 := by
  -- Split the product measure and use `Gaussian.gaussian_moments`.
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  -- `μCoord p0 = bernoulliBool p0 ⊗ gaussian`.
  have h1 :
      (∫ c : Coord, c.2 ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ • (∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [μCoord] using (MeasureTheory.integral_fun_snd (μ := CubeMeasure.bernoulliBool p0)
      (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun y : ℝ => y))
  calc
    (∫ c : Coord, c.2 ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal 0 1)) := h1
    _ = 0 := by
      rw [Gaussian.gaussian_moments.1]
      simp

lemma integral_snd_sq_μCoord_eq_one (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) :
    ∫ c : Coord, (c.2) ^ 2 ∂(μCoord p0) = 1 := by
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have h1 :
      (∫ c : Coord, (c.2) ^ 2 ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ • (∫ y : ℝ, y ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [μCoord] using (MeasureTheory.integral_fun_snd (μ := CubeMeasure.bernoulliBool p0)
      (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun y : ℝ => y ^ 2))
  calc
    (∫ c : Coord, (c.2) ^ 2 ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) := h1
    _ = 1 := by
      have hμuniv : (CubeMeasure.bernoulliBool p0).real Set.univ = (1 : ℝ) := by
        simpa using (MeasureTheory.probReal_univ (μ := CubeMeasure.bernoulliBool p0))
      rw [hμuniv, Gaussian.gaussian_moments.2]
      simp

lemma integral_snd_pow_three_μCoord_eq_zero (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) :
    ∫ c : Coord, (c.2) ^ (3 : ℕ) ∂(μCoord p0) = 0 := by
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have h1 :
      (∫ c : Coord, (c.2) ^ (3 : ℕ) ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [μCoord] using (MeasureTheory.integral_fun_snd (μ := CubeMeasure.bernoulliBool p0)
      (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun y : ℝ => y ^ (3 : ℕ)))
  calc
    (∫ c : Coord, (c.2) ^ (3 : ℕ) ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ^ (3 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) := h1
    _ = 0 := by
      rw [ProbabilityTheory.integral_pow_three_gaussianReal_zero_one]
      simp

lemma integral_snd_pow_four_μCoord_eq_three (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) :
    ∫ c : Coord, (c.2) ^ (4 : ℕ) ∂(μCoord p0) = 3 := by
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
  have h1 :
      (∫ c : Coord, (c.2) ^ (4 : ℕ) ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ^ (4 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [μCoord] using (MeasureTheory.integral_fun_snd (μ := CubeMeasure.bernoulliBool p0)
      (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun y : ℝ => y ^ (4 : ℕ)))
  calc
    (∫ c : Coord, (c.2) ^ (4 : ℕ) ∂(μCoord p0)) =
        (CubeMeasure.bernoulliBool p0).real Set.univ •
          (∫ y : ℝ, y ^ (4 : ℕ) ∂(ProbabilityTheory.gaussianReal 0 1)) := h1
    _ = 3 := by
      have hμuniv : (CubeMeasure.bernoulliBool p0).real Set.univ = (1 : ℝ) := by
        simpa using (MeasureTheory.probReal_univ (μ := CubeMeasure.bernoulliBool p0))
      rw [hμuniv, ProbabilityTheory.integral_pow_four_gaussianReal_zero_one]
      simp

-- The same moments for the coordinate `(ω k).2` under the product measure `μ n p0`.
lemma integral_gaussCoord_eq_zero (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) (k : Fin n) :
    ∫ ω : Ω n, (ω k).2 ∂(μ (n := n) p0) = 0 := by
  -- Use `integral_comp_eval` for the `k`th coordinate.
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) _hp0 _hp1
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => c.2)
      (hf := (measurable_snd : Measurable fun c : Coord => c.2).aestronglyMeasurable))
  -- Turn the RHS into `0` using the `μCoord` computation.
  calc
    (∫ ω : Ω n, (ω k).2 ∂(μ (n := n) p0)) =
        ∫ c : Coord, c.2 ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 0 := integral_snd_μCoord_eq_zero (p0 := p0) _hp0 _hp1

lemma integral_gaussCoord_sq_eq_one (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1) (k : Fin n) :
    ∫ ω : Ω n, ((ω k).2) ^ 2 ∂(μ (n := n) p0) = 1 := by
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) _hp0 _hp1
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => (c.2) ^ 2)
      (hf := (by
        fun_prop : Measurable fun c : Coord => (c.2) ^ 2).aestronglyMeasurable))
  calc
    (∫ ω : Ω n, ((ω k).2) ^ 2 ∂(μ (n := n) p0)) =
        ∫ c : Coord, (c.2) ^ 2 ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 1 := integral_snd_sq_μCoord_eq_one (p0 := p0) _hp0 _hp1

lemma integral_gaussCoord_pow_three_eq_zero (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1)
    (k : Fin n) :
    ∫ ω : Ω n, ((ω k).2) ^ (3 : ℕ) ∂(μ (n := n) p0) = 0 := by
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) _hp0 _hp1
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => (c.2) ^ (3 : ℕ))
      (hf := (by
        fun_prop : Measurable fun c : Coord => (c.2) ^ (3 : ℕ)).aestronglyMeasurable))
  calc
    (∫ ω : Ω n, ((ω k).2) ^ (3 : ℕ) ∂(μ (n := n) p0)) =
        ∫ c : Coord, (c.2) ^ (3 : ℕ) ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 0 := integral_snd_pow_three_μCoord_eq_zero (p0 := p0) _hp0 _hp1

lemma integral_gaussCoord_pow_four_eq_three (p0 : ℝ) (_hp0 : 0 ≤ p0) (_hp1 : p0 ≤ 1)
    (k : Fin n) :
    ∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) p0) = 3 := by
  let : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) _hp0 _hp1
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) _hp0 _hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => (c.2) ^ (4 : ℕ))
      (hf := (by
        fun_prop : Measurable fun c : Coord => (c.2) ^ (4 : ℕ)).aestronglyMeasurable))
  calc
    (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) p0)) =
        ∫ c : Coord, (c.2) ^ (4 : ℕ) ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 3 := integral_snd_pow_four_μCoord_eq_three (p0 := p0) _hp0 _hp1

end CubeGaussian

end
