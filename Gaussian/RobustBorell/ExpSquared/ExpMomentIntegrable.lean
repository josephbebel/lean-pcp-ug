import Gaussian.RobustBorell.Lipschitz.TailMoment
import Gaussian.Bivariate.Decomposition
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrability of the exponential moment of coordinate differences

This file proves the integrability statements needed to apply Hölder and Cauchy–Schwarz in the
proof of `oneFuncExpSquared_bound_paper`. Under the `ρ`-correlated Gaussian pair, each coordinate
difference `Xᵢ - Yᵢ` is a centred Gaussian with variance `2(1-ρ)`, so

`exp(c * ∑ᵢ (Xᵢ - Yᵢ)² / (1-ρ))`

is integrable whenever `2c < 1/2`, i.e. `4c < 1` (`integrable_exp_mul_sum_diff_sq_pi`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open _root_.MeasureTheory ProbabilityTheory Real

noncomputable section

lemma gaussianReal_map_smul_sqrt (σ2 : NNReal) :
    (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => Real.sqrt (σ2 : ℝ) * z) =
      ProbabilityTheory.gaussianReal 0 (σ2) := by
  simpa using
    (ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal))
      (c := Real.sqrt (σ2 : ℝ)))

/-- `exp(c z²)` is integrable under `N(0, σ²)` when `c σ² < 1/2`. -/
lemma integrable_exp_mul_sq_gaussianReal
    (σ2 : NNReal) (c : ℝ) (hc : c * (σ2 : ℝ) < 1 / 2) :
    Integrable (fun z : ℝ => Real.exp (c * z ^ 2)) (ProbabilityTheory.gaussianReal (0 : ℝ) σ2) := by
  -- Reduce to the standard Gaussian: `N(0, σ2)` is the image of `N(0, 1)` under `z ↦ √σ2 · z`.
  set s : ℝ := Real.sqrt (σ2 : ℝ)
  have hs_meas : AEMeasurable (fun z : ℝ => s * z)
      (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) := by
    exact (measurable_const.mul measurable_id).aemeasurable
  have hmap : (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => s * z) =
      ProbabilityTheory.gaussianReal 0 σ2 := by
    simpa [s] using gaussianReal_map_smul_sqrt σ2
  have hAe :
      AEStronglyMeasurable (fun z : ℝ => Real.exp (c * z ^ 2))
        ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => s * z)) := by
    have hm : Measurable (fun z : ℝ => Real.exp (c * z ^ 2)) := by fun_prop
    simpa using hm.aestronglyMeasurable
  have hiff :=
    (MeasureTheory.integrable_map_measure (μ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
      (f := fun z : ℝ => s * z) (g := fun z : ℝ => Real.exp (c * z ^ 2)) hAe hs_meas)
  -- Prove integrability on the standard Gaussian for the pulled-back integrand.
  have hstd :
      Integrable (fun z : ℝ => Real.exp ((c * (σ2 : ℝ)) * z ^ 2))
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm, s, pow_two] using
      (Gaussian.RobustBorell.integrable_exp_quadratic_gaussian (c := c * (σ2 : ℝ)) hc)
  have hg_comp :
      Integrable ((fun z : ℝ => Real.exp (c * z ^ 2)) ∘ fun z : ℝ => s * z)
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) := by
    have :
        ((fun z : ℝ => Real.exp (c * z ^ 2)) ∘ fun z : ℝ => s * z) =
          fun z : ℝ => Real.exp ((c * (σ2 : ℝ)) * z ^ 2) := by
      funext z
      have hs2 : s ^ 2 = (σ2 : ℝ) := by
        have hs_nonneg : 0 ≤ (σ2 : ℝ) := by positivity
        simp [s, Real.sq_sqrt hs_nonneg]
      have hs2' : s * s = (σ2 : ℝ) := by
        simpa [pow_two] using hs2
      have hexp : c * (s * z) ^ 2 = (c * (σ2 : ℝ)) * z ^ 2 := by
        calc
          c * (s * z) ^ 2 = c * ((s * s) * (z ^ 2)) := by
            simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
          _ = c * ((σ2 : ℝ) * (z ^ 2)) := by
            simp [hs2']
          _ = (c * (σ2 : ℝ)) * z ^ 2 := by ring_nf
      simp [Function.comp, hexp]
    simpa [this] using hstd
  have hg :
      Integrable (fun z : ℝ => Real.exp (c * z ^ 2))
        ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => s * z)) :=
    (hiff).2 hg_comp
  simpa [hmap] using hg

/-- For `0 < ρ < 1` and `2c < 1/2`, `exp(c (X - Y)² / (1-ρ))` is integrable under the
`ρ`-correlated standard Gaussian pair `(X, Y)` on `ℝ²`. -/
lemma integrable_exp_mul_diff_sq_bivariateGaussian
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (c : ℝ) (hc : 2 * c < 1 / 2) :
    Integrable (fun p : ℝ × ℝ => Real.exp (c * (p.1 - p.2) ^ 2 / (1 - ρ)))
      (bivariateGaussian ρ) := by
  -- Use the decomposition `z2 = (x-y)/2 ~ N(0, (1-ρ)/2)` and reduce to the standard Gaussian.
  have hmap_z2 := Gaussian.bivariateGaussian_map_z2 (ρ := ρ) hρ
  set σ2 : NNReal := ⟨(1 - ρ) / 2, by linarith [hρ.2]⟩
  -- Rewrite the target integrand as a function of `z2 = (x-y)/2`.
  have hcomp :
      (fun p : ℝ × ℝ => Real.exp (c * (p.1 - p.2) ^ 2 / (1 - ρ))) =
        fun p : ℝ × ℝ => Real.exp ((4 * c / (1 - ρ)) * ((p.1 - p.2) / 2) ^ 2) := by
    funext p
    have : (p.1 - p.2) ^ 2 = 4 * ((p.1 - p.2) / 2) ^ 2 := by
      simp [div_eq_mul_inv, pow_two]
      ring
    simp [this, mul_left_comm, mul_comm, div_eq_mul_inv]
  -- It suffices to show integrability of `exp( (4c/(1-ρ)) * z2^2 )` under the `z2`-pushforward,
  -- then pull back across the map.
  have h1 :
      Integrable (fun z : ℝ => Real.exp ((4 * c / (1 - ρ)) * z ^ 2))
        (ProbabilityTheory.gaussianReal (0 : ℝ) σ2) := by
    -- Under `N(0,σ2)`, integrability reduces to the standard Gaussian with coefficient `2c`.
    have hcσ : (4 * c / (1 - ρ)) * (σ2 : ℝ) < 1 / 2 := by
      -- `(4c/(1-ρ)) * ((1-ρ)/2) = 2c`.
      have hρne : (1 - ρ) ≠ 0 := by linarith [hρ.2]
      have hσ2 : (σ2 : ℝ) = (1 - ρ) / 2 := by rfl
      have : (4 * c / (1 - ρ)) * ((1 - ρ) / 2) = 2 * c := by
        field_simp [hρne]
        ring
      rw [hσ2, this]
      exact hc
    simpa [pow_two] using
      (integrable_exp_mul_sq_gaussianReal (σ2 := σ2) (c := (4 * c / (1 - ρ))) hcσ)
  -- Pull back across `z2`.
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => (p.1 - p.2) / 2) (bivariateGaussian ρ) := by
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) / 2)).aemeasurable
  have h1' : Integrable (fun z : ℝ => Real.exp ((4 * c / (1 - ρ)) * z ^ 2))
      ((bivariateGaussian ρ).map (fun p : ℝ × ℝ => (p.1 - p.2) / 2)) := by
    simpa [hmap_z2, σ2] using h1
  have := MeasureTheory.Integrable.comp_aemeasurable h1' hmeas
  refine this.congr ?_
  refine ae_of_all _ (fun p => ?_)
  simpa using (congrArg (fun f => f p) hcomp).symm

/-- For `0 < ρ < 1` and `2c < 1/2`, `exp(c ∑ᵢ (Xᵢ - Yᵢ)² / (1-ρ))` is integrable under the
`n`-fold product of `ρ`-correlated standard Gaussian pairs. -/
lemma integrable_exp_mul_sum_diff_sq_pi
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (c : ℝ) (hc : 2 * c < 1 / 2) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (c * (∑ i : Fin n, ((xy i).1 - (xy i).2) ^ 2) / (1 - ρ)))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  -- Write the exponent as a sum of coordinate terms and use `Integrable.fintype_prod`.
  have hcoord :
      Integrable (fun p : ℝ × ℝ => Real.exp (c * (p.1 - p.2) ^ 2 / (1 - ρ)))
        (bivariateGaussian ρ) :=
    integrable_exp_mul_diff_sq_bivariateGaussian (ρ := ρ) hρ c hc
  have hprod :
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (c * (∑ i : Fin n, ((xy i).1 - (xy i).2) ^ 2) / (1 - ρ))) =
        fun xy : Fin n → ℝ × ℝ =>
          ∏ i : Fin n, Real.exp (c * ((xy i).1 - (xy i).2) ^ 2 / (1 - ρ)) := by
    funext xy
    have : c * (∑ i : Fin n, ((xy i).1 - (xy i).2) ^ 2) / (1 - ρ) =
        ∑ i : Fin n, c * ((xy i).1 - (xy i).2) ^ 2 / (1 - ρ) := by
      simp [div_eq_mul_inv, Finset.mul_sum, mul_assoc, mul_comm]
    simp [this, Real.exp_sum]
  -- Integrable product of factors, each depending only on the `i`-th coordinate.
  have h :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          ∏ i : Fin n, (fun p : ℝ × ℝ => Real.exp (c * (p.1 - p.2) ^ 2 / (1 - ρ))) (xy i))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    simpa using
      (MeasureTheory.Integrable.fintype_prod (ι := Fin n) (μ := fun _ : Fin n => bivariateGaussian ρ)
        (f := fun _i : Fin n => fun p : ℝ × ℝ => Real.exp (c * (p.1 - p.2) ^ 2 / (1 - ρ)))
        (fun _ => hcoord))
  simpa [hprod] using h

end

end Gaussian.RobustBorell
