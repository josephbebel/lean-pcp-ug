import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.Moments.Basic
open Finset

/-!
# Third and fourth moments of the standardized Bernoulli coordinate for general `p`

For `0 < p < 1` the standardized Bernoulli variable `stdBool p` has third moment
`(1 - 2p)/√(p(1-p))` and fourth moment `((1-p)³ + p³)/(p(1-p))`. This file proves these formulas
and the resulting moments of a coordinate `k` of the hybrid `replaceOn (X n p0) (Y n) s`: they
are the Gaussian values `0` and `3` for `k ∈ s` and the Bernoulli values for `k ∉ s`.

For `p = 1/2` the moments are `0` and `1`; see `Invariance.FKMW.CubeGaussian.Moments.HigherHalf`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-! ### Explicit Bernoulli moments for `stdBool` -/

/-- The third moment `(1 - 2p)/√(p(1-p))` of the standardized Bernoulli variable `stdBool p`. -/
noncomputable def stdBoolThirdMoment (p : ℝ) : ℝ :=
  (1 - 2 * p) / Real.sqrt (p * (1 - p))

/-- The fourth moment `((1-p)³ + p³)/(p(1-p))` of the standardized Bernoulli variable
`stdBool p`. -/
noncomputable def stdBoolFourthMoment (p : ℝ) : ℝ :=
  (((1 - p) ^ (3 : ℕ)) + (p ^ (3 : ℕ))) / (p * (1 - p))

lemma integral_stdBool_pow_three_eq (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    ∫ b : Bool, (stdBool p0 b) ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) =
      stdBoolThirdMoment p0 := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  -- Reduce to the explicit two-point sum.
  have hI :
      Integrable (fun b : Bool => (stdBool p0 b) ^ (3 : ℕ)) (CubeMeasure.bernoulliBool p0) := by
    simp
  rw [MeasureTheory.integral_fintype (μ := CubeMeasure.bernoulliBool p0)
    (f := fun b : Bool => (stdBool p0 b) ^ (3 : ℕ)) hI]
  have htrue : (CubeMeasure.bernoulliBool p0).real ({true} : Set Bool) = p0 := by
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_true, hp0.le]
  have hfalse : (CubeMeasure.bernoulliBool p0).real ({false} : Set Bool) = 1 - p0 := by
    have : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_false, this]
  -- Expand the sum and compute the two `Bool` values.
  simp [htrue, hfalse, stdBoolThirdMoment, stdBool, pow_succ]
  -- Clear the `sqrt` denominators.
  set s : ℝ := Real.sqrt (p0 * (1 - p0)) with hs
  have hs0 : s ≠ 0 := by
    have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
    simpa [hs] using (Real.sqrt_ne_zero'.2 hpos)
  have hs' : Real.sqrt (p0 * (1 - p0)) = s := hs.symm
  simp [hs'] at *
  have hp0ne : p0 ≠ 0 := ne_of_gt hp0
  have hp1ne : (1 - p0) ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  field_simp [hs0, hp0ne, hp1ne]
  -- Replace `s^2` by `p0*(1-p0)` and finish by ring arithmetic.
  have hnonneg : 0 ≤ p0 * (1 - p0) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
  have hs2 : s ^ (2 : ℕ) = p0 * (1 - p0) := by
    simpa [hs, pow_two] using (Real.sq_sqrt hnonneg)
  simp [hs2, pow_two]
  ring_nf
  all_goals (first | exact Or.inl trivial)

lemma integral_stdBool_pow_four_eq (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1) :
    ∫ b : Bool, (stdBool p0 b) ^ (4 : ℕ) ∂(CubeMeasure.bernoulliBool p0) =
      stdBoolFourthMoment p0 := by
  classical
  have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
    CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
  have : IsFiniteMeasure (CubeMeasure.bernoulliBool p0) := by infer_instance
  have hI :
      Integrable (fun b : Bool => (stdBool p0 b) ^ (4 : ℕ)) (CubeMeasure.bernoulliBool p0) := by
    simp
  rw [MeasureTheory.integral_fintype (μ := CubeMeasure.bernoulliBool p0)
    (f := fun b : Bool => (stdBool p0 b) ^ (4 : ℕ)) hI]
  have htrue : (CubeMeasure.bernoulliBool p0).real ({true} : Set Bool) = p0 := by
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_true, hp0.le]
  have hfalse : (CubeMeasure.bernoulliBool p0).real ({false} : Set Bool) = 1 - p0 := by
    have : 0 ≤ (1 - p0) := sub_nonneg.mpr hp1.le
    simp [MeasureTheory.Measure.real, CubeMeasure.bernoulliBool_apply_false, this]
  simp [htrue, hfalse, stdBoolFourthMoment, stdBool, pow_succ]
  set s : ℝ := Real.sqrt (p0 * (1 - p0)) with hs
  have hs0 : s ≠ 0 := by
    have hpos : 0 < p0 * (1 - p0) := mul_pos hp0 (sub_pos.mpr hp1)
    simpa [hs] using (Real.sqrt_ne_zero'.2 hpos)
  have hs' : Real.sqrt (p0 * (1 - p0)) = s := hs.symm
  simp [hs'] at *
  have hp0ne : p0 ≠ 0 := ne_of_gt hp0
  have hp1ne : (1 - p0) ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  field_simp [hs0, hp0ne, hp1ne]
  have hnonneg : 0 ≤ p0 * (1 - p0) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
  have hs2 : s ^ (2 : ℕ) = p0 * (1 - p0) := by
    simpa [hs, pow_two] using (Real.sq_sqrt hnonneg)
  -- Turn `s^4` into `(s^2)^2`.
  have hs4 : s ^ (4 : ℕ) = (p0 * (1 - p0)) ^ (2 : ℕ) := by
    calc
      s ^ (4 : ℕ) = (s ^ (2 : ℕ)) ^ (2 : ℕ) := by
        simpa using (pow_mul s 2 2)
      _ = (p0 * (1 - p0)) ^ (2 : ℕ) := by simp [hs2]
  simp [hs4, pow_two]
  ring_nf
  all_goals (first | exact Or.inl trivial)

/-! ### Moments of `replaceOn` at a coordinate -/

lemma integral_replaceOn_pow_three_eq (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (3 : ℕ)
      ∂(μ (n := n) p0)
      =
    if k ∈ s then 0 else stdBoolThirdMoment p0 := by
  classical
  by_cases hk : k ∈ s
  · have hfun :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (3 : ℕ)) =
          fun ω : Ω n => ((ω k).2) ^ (3 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn, hk, Y]
    rw [hfun]
    have hEq :
        (∫ ω : Ω n, ((ω k).2) ^ (3 : ℕ) ∂(μ (n := n) p0)) = 0 := by
      simpa using
        (integral_gaussCoord_pow_three_eq_zero (n := n) (p0 := p0) hp0.le hp1.le k)
    simp [hk, hEq]
  · have hfun :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (3 : ℕ)) =
          fun ω : Ω n => (stdBool p0 (ω k).1) ^ (3 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn, hk, X]
    rw [hfun]
    -- Reduce to the Bernoulli coordinate integral.
    have : IsProbabilityMeasure (μ (n := n) p0) :=
      μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (μCoord p0) :=
      μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
      dsimp; infer_instance
    have hmeas : Measurable (fun c : Coord => (stdBool p0 c.1) ^ (3 : ℕ)) := by
      classical
      exact ((measurable_of_finite (stdBool p0)).comp measurable_fst).pow_const 3
    have hcomp :=
      (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
        (f := fun c : Coord => (stdBool p0 c.1) ^ (3 : ℕ)) (hf := hmeas.aestronglyMeasurable))
    have hμcoord :
        (∫ c : Coord, (stdBool p0 c.1) ^ (3 : ℕ) ∂(μCoord p0)) =
          stdBoolThirdMoment p0 := by
      -- Integrate out the Gaussian factor; only Bernoulli remains.
      have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
        CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
      have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
      have hfst :
          (∫ c : Coord, (stdBool p0 c.1) ^ (3 : ℕ) ∂(μCoord p0)) =
            (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
              ∫ b : Bool, (stdBool p0 b) ^ (3 : ℕ) ∂(CubeMeasure.bernoulliBool p0) := by
        simpa [μCoord] using
          (MeasureTheory.integral_fun_fst (μ := CubeMeasure.bernoulliBool p0)
            (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun b : Bool => (stdBool p0 b) ^ (3 : ℕ)))
      have hgauss : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = (1 : ℝ) := by simp
      simp [hfst, hgauss, integral_stdBool_pow_three_eq (p0 := p0) hp0 hp1]
    have hμ :
        (∫ ω : Ω n, (stdBool p0 (ω k).1) ^ (3 : ℕ) ∂(μ (n := n) p0)) =
          ∫ c : Coord, (stdBool p0 c.1) ^ (3 : ℕ) ∂(μCoord p0) := by
      simpa [μ] using hcomp
    simp [hk, hμ, hμcoord]

lemma abs_integral_replaceOn_pow_three_le (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    |∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (3 : ℕ)
        ∂(μ (n := n) p0)|
      ≤
    |stdBoolThirdMoment p0| := by
  classical
  have h := integral_replaceOn_pow_three_eq (n := n) (p0 := p0) hp0 hp1 s k
  by_cases hk : k ∈ s
  · simp [h, hk]
  · simp [h, hk]

lemma integral_replaceOn_pow_four_eq (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ)
      ∂(μ (n := n) p0)
      =
    if k ∈ s then 3 else stdBoolFourthMoment p0 := by
  classical
  by_cases hk : k ∈ s
  · have hfun :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ)) =
          fun ω : Ω n => ((ω k).2) ^ (4 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn, hk, Y]
    rw [hfun]
    have hEq :
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) p0)) = 3 := by
      simpa using
        (integral_gaussCoord_pow_four_eq_three (n := n) (p0 := p0) hp0.le hp1.le k)
    simp [hk, hEq]
  · have hfun :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ)) =
          fun ω : Ω n => (stdBool p0 (ω k).1) ^ (4 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn, hk, X]
    rw [hfun]
    have : IsProbabilityMeasure (μ (n := n) p0) :=
      μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
    have : IsProbabilityMeasure (μCoord p0) :=
      μCoord_isProbabilityMeasure (p := p0) hp0.le hp1.le
    have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
      dsimp; infer_instance
    have hmeas : Measurable (fun c : Coord => (stdBool p0 c.1) ^ (4 : ℕ)) := by
      classical
      exact ((measurable_of_finite (stdBool p0)).comp measurable_fst).pow_const 4
    have hcomp :=
      (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μCoord p0) (i := k)
        (f := fun c : Coord => (stdBool p0 c.1) ^ (4 : ℕ)) (hf := hmeas.aestronglyMeasurable))
    have hμcoord :
        (∫ c : Coord, (stdBool p0 c.1) ^ (4 : ℕ) ∂(μCoord p0)) =
          stdBoolFourthMoment p0 := by
      have : IsProbabilityMeasure (CubeMeasure.bernoulliBool p0) :=
        CubeMeasure.bernoulliBool_isProbabilityMeasure (p := p0) hp0.le hp1.le
      have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) := by infer_instance
      have hfst :
          (∫ c : Coord, (stdBool p0 c.1) ^ (4 : ℕ) ∂(μCoord p0)) =
            (ProbabilityTheory.gaussianReal 0 1).real Set.univ •
              ∫ b : Bool, (stdBool p0 b) ^ (4 : ℕ) ∂(CubeMeasure.bernoulliBool p0) := by
        simpa [μCoord] using
          (MeasureTheory.integral_fun_fst (μ := CubeMeasure.bernoulliBool p0)
            (ν := ProbabilityTheory.gaussianReal 0 1) (f := fun b : Bool => (stdBool p0 b) ^ (4 : ℕ)))
      have hgauss : (ProbabilityTheory.gaussianReal 0 1).real Set.univ = (1 : ℝ) := by simp
      simp [hfst, hgauss, integral_stdBool_pow_four_eq (p0 := p0) hp0 hp1]
    have hμ :
        (∫ ω : Ω n, (stdBool p0 (ω k).1) ^ (4 : ℕ) ∂(μ (n := n) p0)) =
          ∫ c : Coord, (stdBool p0 c.1) ^ (4 : ℕ) ∂(μCoord p0) := by
      simpa [μ] using hcomp
    simp [hk, hμ, hμcoord]

lemma integral_replaceOn_pow_four_le_max (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n) :
    (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ)
        ∂(μ (n := n) p0))
      ≤
    max 3 (stdBoolFourthMoment p0) := by
  classical
  have h := integral_replaceOn_pow_four_eq (n := n) (p0 := p0) hp0 hp1 s k
  by_cases hk : k ∈ s
  · -- Gaussian case.
    have : (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ) ∂(μ (n := n) p0))
        = 3 := by simp [h, hk]
    simp [this]
  · -- Bernoulli case.
    have : (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ) ∂(μ (n := n) p0))
        = stdBoolFourthMoment p0 := by simp [h, hk]
    simp [this]

end CubeGaussian

end
