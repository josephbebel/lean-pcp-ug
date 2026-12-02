import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Moments.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open Finset

/-!
# First and second moments of the hybrid coordinates

The hybrid `LindebergTelescope.replaceOn (X n p0) (Y n) s` on the common cube/Gaussian product
space `Ω n = (Fin n → Bool × ℝ)` has Gaussian coordinates on `s` and standardized Bernoulli
coordinates off `s`. For `k ∉ s`, coordinate `k` is the standardized Bernoulli `X n p0 k` in the
hybrid for `s` and the Gaussian `Y n k` in the hybrid for `insert k s`; in both cases it has mean
`0` and second moment `1`. These are the moment hypotheses of
`CubeGaussian.singleSwap_bound_poly_replaceOn`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-! ### Bernoulli moments for `stdBool` -/

private lemma integrable_bernoulliBool_ofFinite (p0 : ℝ) (f : Bool → ℝ)
    [IsFiniteMeasure (CubeMeasure.bernoulliBool p0)] :
    Integrable f (CubeMeasure.bernoulliBool p0) := by
  classical
  let sf : MeasureTheory.SimpleFunc Bool ℝ := MeasureTheory.SimpleFunc.ofFinite f
  have hsf : (sf : Bool → ℝ) = f := rfl
  have hI : Integrable (sf : Bool → ℝ) (CubeMeasure.bernoulliBool p0) :=
    MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure (μ := CubeMeasure.bernoulliBool p0) sf
  simp

lemma integral_stdBool_eq_zero (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    ∫ b : Bool, stdBool p0 b ∂(CubeMeasure.bernoulliBool p0) = 0 := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- Use the explicit `Bool` integral formula.
  have hI : Integrable (stdBool p0) (CubeMeasure.bernoulliBool p0) :=
    integrable_bernoulliBool_ofFinite (p0 := p0) (f := stdBool p0)
  rw [MeasureTheory.integral_fintype (μ := CubeMeasure.bernoulliBool p0) (f := stdBool p0) hI]
  -- Compute the two point masses.
  have htrue : (CubeMeasure.bernoulliBool p0).real ({true} : Set Bool) = p0 := by
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_true, hp0.le]
  have hfalse : (CubeMeasure.bernoulliBool p0).real ({false} : Set Bool) = 1 - p0 := by
    have : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_false, this]
  -- Clear the common denominator `sqrt(p0*(1-p0))`.
  set σ : ℝ := Real.sqrt (p0 * (1 - p0))
  have hσ0 : σ ≠ 0 := by
    have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
    exact Real.sqrt_ne_zero'.2 hpos
  -- Reduce the `Bool` sum to two terms and finish by clearing denominators.
  simp [htrue, hfalse, stdBool, smul_eq_mul, sub_eq_add_neg]
  field_simp [σ, hσ0]
  ring

lemma integral_stdBool_sq_eq_one (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    ∫ b : Bool, (stdBool p0 b) ^ 2 ∂(CubeMeasure.bernoulliBool p0) = 1 := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  have hI : Integrable (fun b : Bool => (stdBool p0 b) ^ 2) (CubeMeasure.bernoulliBool p0) :=
    integrable_bernoulliBool_ofFinite (p0 := p0) (f := fun b : Bool => (stdBool p0 b) ^ 2)
  rw [MeasureTheory.integral_fintype (μ := CubeMeasure.bernoulliBool p0)
    (f := fun b : Bool => (stdBool p0 b) ^ 2) hI]
  have htrue : (CubeMeasure.bernoulliBool p0).real ({true} : Set Bool) = p0 := by
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_true, hp0.le]
  have hfalse : (CubeMeasure.bernoulliBool p0).real ({false} : Set Bool) = 1 - p0 := by
    have : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_false, this]
  set σ : ℝ := Real.sqrt (p0 * (1 - p0))
  have hσ0 : σ ≠ 0 := by
    have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
    exact Real.sqrt_ne_zero'.2 hpos
  have hσsq : σ ^ 2 = p0 * (1 - p0) := by
    have hnonneg : 0 ≤ p0 * (1 - p0) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
    simpa [σ, pow_two] using (Real.sq_sqrt hnonneg)
  -- Reduce the `Bool` sum to two terms; after clearing denominators the goal is polynomial.
  simp [htrue, hfalse, stdBool, smul_eq_mul, pow_two, sub_eq_add_neg]
  have hσsq0 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ0
  field_simp [hσsq0]
  simp [div_eq_mul_inv, pow_two]
  -- Normalize the `sqrt` denominator.
  have hnonneg : 0 ≤ p0 * (1 - p0) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
  set t : ℝ := Real.sqrt (p0 * (1 - p0))
  have ht0 : t ≠ 0 := by
    have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
    simpa [t] using (Real.sqrt_ne_zero'.2 hpos)
  have ht2 : t * t ≠ 0 := mul_ne_zero ht0 ht0
  -- Clear the remaining denominator `t * t`.
  field_simp [ht2]
  have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpos' : 0 < p0 * (1 + -p0) := by
    simpa [sub_eq_add_neg] using hpos
  have hne0' : p0 * (1 + -p0) ≠ 0 := ne_of_gt hpos'
  have hsq' : Real.sqrt (p0 * (1 + -p0)) ^ 2 = p0 * (1 + -p0) := by
    simpa [pow_two] using (Real.sq_sqrt (le_of_lt hpos'))
  -- Turn the denominator into `p0*(1-p0)` and use `div_self`.
  simp [hsq', hne0']

/-! ### Moments of `replaceOn` at the swapped coordinate -/

lemma integral_replaceOn_eq_zero_of_not_mem (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    ∫ ω, LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω ∂(μ (n := n) p0) = 0 := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  -- Reduce to the `k`th coordinate using `integral_comp_eval`.
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have hmeas : Measurable (fun c : Coord => stdBool p0 c.1) := by
    classical
    exact (measurable_of_finite (stdBool p0)).comp measurable_fst
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => stdBool p0 c.1) (hf := hmeas.aestronglyMeasurable))
  -- On `μCoord`, integrate out the Gaussian component.
  have hμcoord : (∫ c : Coord, stdBool p0 c.1 ∂(μCoord p0)) = 0 := by
    have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
      CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
    have hfst :
        (∫ c : Coord, stdBool p0 c.1 ∂(μCoord p0)) =
          (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
            ∫ b : Bool, stdBool p0 b ∂(CubeMeasure.bernoulliBool p0) := by
      simpa [μCoord] using
        (MeasureTheory.integral_fun_fst (μ := CubeMeasure.bernoulliBool p0)
          (ν := ProbabilityTheory.gaussianReal 0 1) (f := stdBool p0))
    have hgauss : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = (1 : ℝ) := by
      simp
    simp [hfst, hgauss, integral_stdBool_eq_zero (p0 := p0) hp0 hp1]
  -- For `k ∉ s`, coordinate `k` of `replaceOn … s` is `X n p0 k`.
  calc
    (∫ ω, LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω ∂(μ (n := n) p0)) =
        ∫ ω, stdBool p0 (ω k).1 ∂(μ (n := n) p0) := by
          simp [LindebergTelescope.replaceOn, hk, X]
    _ = ∫ c : Coord, stdBool p0 c.1 ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 0 := hμcoord

lemma integral_replaceOn_sq_eq_one_of_not_mem (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s) :
    ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 ∂(μ (n := n) p0) = 1 := by
  classical
  have : IsProbabilityMeasure (μ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  let : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  have hmeas : Measurable (fun c : Coord => (stdBool p0 c.1) ^ 2) := by
    classical
    exact ((measurable_of_finite (stdBool p0)).comp measurable_fst).pow_const 2
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
      (f := fun c : Coord => (stdBool p0 c.1) ^ 2) (hf := hmeas.aestronglyMeasurable))
  have hμcoord : (∫ c : Coord, (stdBool p0 c.1) ^ 2 ∂(μCoord p0)) = 1 := by
    have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
      CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
    have hfst :
        (∫ c : Coord, (stdBool p0 c.1) ^ 2 ∂(μCoord p0)) =
          (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
            ∫ b : Bool, (stdBool p0 b) ^ 2 ∂(CubeMeasure.bernoulliBool p0) := by
      simpa [μCoord] using
        (MeasureTheory.integral_fun_fst (μ := CubeMeasure.bernoulliBool p0)
          (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun b : Bool => (stdBool p0 b) ^ 2))
    have hgauss : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = (1 : ℝ) := by
      simp
    simp [hfst, hgauss, integral_stdBool_sq_eq_one (p0 := p0) hp0 hp1]
  calc
    (∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 ∂(μ (n := n) p0)) =
        ∫ ω, (stdBool p0 (ω k).1) ^ 2 ∂(μ (n := n) p0) := by
          simp [LindebergTelescope.replaceOn, hk, X]
    _ = ∫ c : Coord, (stdBool p0 c.1) ^ 2 ∂(μCoord p0) := by
          simpa [μ] using h
    _ = 1 := hμcoord

lemma integral_replaceOn_insert_eq_zero (p0 : ℝ) (_hp0 : 0 < p0) (_hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω, LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω ∂(μ (n := n) p0) = 0 := by
  classical
  have hk_mem : k ∈ insert k s := by simp
  -- On `insert k s`, the `k`th coordinate is Gaussian.
  have hy_eq :
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) =
        fun ω : Ω n => (ω k).2 := by
    funext ω
    simp [LindebergTelescope.replaceOn, hk_mem, Y]
  -- Apply the Gaussian-coordinate moment lemma.
  simpa [hy_eq, μ] using
    (CubeGaussian.integral_gaussCoord_eq_zero (n := n) (p0 := p0) (k := k) _hp0.le _hp1.le)

lemma integral_replaceOn_insert_sq_eq_one (p0 : ℝ) (_hp0 : 0 < p0) (_hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω, (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2
        ∂(μ (n := n) p0) = 1 := by
  classical
  have hk_mem : k ∈ insert k s := by simp
  have hy_eq :
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) =
        fun ω : Ω n => (ω k).2 := by
    funext ω
    simp [LindebergTelescope.replaceOn, hk_mem, Y]
  simpa [hy_eq, μ] using
    (CubeGaussian.integral_gaussCoord_sq_eq_one (n := n) (p0 := p0) (k := k) _hp0.le _hp1.le)

end CubeGaussian

end
