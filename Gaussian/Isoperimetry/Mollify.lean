import Gaussian.Isoperimetry.DistanceCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Support
open Finset

/-!
# Mollification of Lipschitz functions on Euclidean Gaussian space

Smoothing and approximation lemmas used to extend Bobkov's inequality from smooth to Lipschitz
functions (`Gaussian.Isoperimetry.LipschitzApprox`, `Gaussian.Isoperimetry.LipschitzEndpoint`):

- mollification by normed bump convolutions (with respect to Lebesgue volume),
- a.e. convergence under the Gaussian measure (using `gaussianMeasureEuc ≪ volume`),
- commutation of mollification with line derivatives (via integration by parts).
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Convolution

open Classical

variable {n : ℕ}

local notation "E" => GaussianSpaceEuc n

/-- The mollification radius `1 / (k + 1)` at step `k`. -/
noncomputable def mollifierRadius (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k : ℝ) + 1)

lemma mollifierRadius_pos (k : ℕ) : 0 < mollifierRadius k := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  simpa [mollifierRadius] using (one_div_pos.mpr hk)

lemma tendsto_mollifierRadius :
    Filter.Tendsto (fun k : ℕ => mollifierRadius k) Filter.atTop (nhds 0) := by
  simpa [mollifierRadius] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The smooth bump at step `k`: equal to `1` on the ball of radius `mollifierRadius k / 2`
and supported in the ball of radius `mollifierRadius k`. -/
noncomputable def mollifierBump (k : ℕ) : ContDiffBump (0 : E) :=
  ⟨mollifierRadius k / 2, mollifierRadius k,
    half_pos (mollifierRadius_pos k),
    half_lt_self (mollifierRadius_pos k)⟩

lemma mollifierBump_rOut (k : ℕ) :
    (mollifierBump (n := n) k).rOut = mollifierRadius k := rfl

lemma mollifierBump_rIn (k : ℕ) :
    (mollifierBump (n := n) k).rIn = mollifierRadius k / 2 := rfl

lemma tendsto_mollifierBump_rOut :
    Filter.Tendsto (fun k : ℕ => (mollifierBump (n := n) k).rOut) Filter.atTop (nhds 0) := by
  simpa [mollifierBump_rOut] using tendsto_mollifierRadius

lemma mollifierBump_rOut_le_two_mul_rIn (k : ℕ) :
    (mollifierBump (n := n) k).rOut ≤ 2 * (mollifierBump (n := n) k).rIn := by
  have : (2 : ℝ) * (mollifierRadius k / 2) = mollifierRadius k := by ring
  simp [mollifierBump_rOut, mollifierBump_rIn, this]

/-- Mollification at step `k`: the convolution of `f` with `mollifierBump k` normalized to have
integral `1` for Lebesgue measure. -/
noncomputable def mollify (k : ℕ) (f : E → ℝ) : E → ℝ :=
  ((mollifierBump (n := n) k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)

lemma mollify_def (k : ℕ) (f : E → ℝ) :
    mollify (n := n) k f =
      ((mollifierBump (n := n) k).normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
  rfl

/-!
## Locality / congruence lemmas

These are used to compare mollifications of two functions that agree on a neighborhood.
-/

lemma mollify_congr_of_eqOn_ball (k : ℕ) {f g : E → ℝ} {x : E}
    (hfg : Set.EqOn f g (Metric.ball x ((mollifierBump (n := n) k).rOut))) :
    mollify (n := n) k f x = mollify (n := n) k g x := by
  classical
  let μ : Measure E := volume
  have : μ.IsAddHaarMeasure := by infer_instance
  have : MeasureTheory.IsLocallyFiniteMeasure μ := by infer_instance
  have : μ.IsOpenPosMeasure := by infer_instance
  let φ : E → ℝ := (mollifierBump (n := n) k).normed μ
  have hφ_support : Function.support φ ⊆ Metric.ball (0 : E) (mollifierBump (n := n) k).rOut := by
    -- `support (φ)` is the support of the bump function, which lies in the `rOut` ball.
    simpa [φ] using ((mollifierBump (n := n) k).support_normed_eq (μ := μ)).subset
  -- compare the integrands on `support φ`
  have hEq : ∀ t : E, φ t * f (x - t) = φ t * g (x - t) := by
    intro t
    by_cases ht : t ∈ Function.support φ
    · have ht' : t ∈ Metric.ball (0 : E) (mollifierBump (n := n) k).rOut := hφ_support ht
      have hx : x - t ∈ Metric.ball x ((mollifierBump (n := n) k).rOut) := by
        have : dist (x - t) x = ‖t‖ := by
          simp only [sub_eq_add_neg, dist_eq_norm, add_assoc, add_neg_cancel_comm_assoc, norm_neg]
        have ht_norm : ‖t‖ < (mollifierBump (n := n) k).rOut := by
          simpa [Metric.mem_ball, dist_eq_norm] using ht'
        simpa [Metric.mem_ball, this] using ht_norm
      have hfg' : f (x - t) = g (x - t) := hfg hx
      simp only [hfg']
    · have hφ0 : φ t = 0 := by
        classical
        by_contra hφ0
        exact ht (by simp [Function.mem_support, hφ0] )
      simp only [hφ0, zero_mul]
  have hEq_ae : ∀ᵐ t ∂μ, φ t * f (x - t) = φ t * g (x - t) :=
    Filter.Eventually.of_forall hEq
  simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact MeasureTheory.integral_congr_ae hEq_ae

/-!
## Lipschitz regularity of mollification

Mollification does not increase the Lipschitz constant.
-/

lemma lipschitzWith_mollify_of_lipschitzWith {f : E → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (k : ℕ) :
    LipschitzWith C (mollify (n := n) k f) := by
  classical
  let μ : Measure E := volume
  have : μ.IsAddHaarMeasure := by infer_instance
  have : MeasureTheory.IsLocallyFiniteMeasure μ := by infer_instance
  have : μ.IsOpenPosMeasure := by infer_instance
  let φ : E → ℝ := (mollifierBump (n := n) k).normed μ
  have hφ_comp : HasCompactSupport φ := by
    simpa [φ] using (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ)
  have hφ_nonneg : ∀ x, 0 ≤ φ x := by
    simpa [φ] using (mollifierBump (n := n) k).nonneg_normed (μ := μ)
  have hφ_cont : Continuous φ := by
    simpa [φ] using
      (mollifierBump (n := n) k).contDiff_normed (μ := μ) (n := (1 : ℕ∞)) |>.continuous
  have hφ_int : Integrable φ μ :=
    hφ_cont.integrable_of_hasCompactSupport (μ := μ)
      (by simpa [φ] using (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ))
  have hφ_one : (∫ x, φ x ∂μ) = 1 := by
    simpa [φ] using (mollifierBump (n := n) k).integral_normed (μ := μ)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hPt (x : E) :
      mollify (n := n) k f x = ∫ t : E, φ t * f (x - t) ∂μ := by
    simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, μ, φ]
  have hFx_int : Integrable (fun t : E => φ t * f (x - t)) μ := by
    have hcont : Continuous fun t : E => φ t * f (x - t) := by
        have htrans : Continuous fun t : E => x - t := by fun_prop
        exact hφ_cont.mul (hf.continuous.comp htrans)
    have hcomp' : HasCompactSupport (fun t : E => φ t * f (x - t)) := by
      change HasCompactSupport (φ * fun t : E => f (x - t))
      exact hφ_comp.mul_right (f' := fun t : E => f (x - t))
    exact hcont.integrable_of_hasCompactSupport (μ := μ) hcomp'
  have hFy_int : Integrable (fun t : E => φ t * f (y - t)) μ := by
    have hcont : Continuous fun t : E => φ t * f (y - t) := by
      have htrans : Continuous fun t : E => y - t := by fun_prop
      exact hφ_cont.mul (hf.continuous.comp htrans)
    have hcomp' : HasCompactSupport (fun t : E => φ t * f (y - t)) := by
      change HasCompactSupport (φ * fun t : E => f (y - t))
      exact hφ_comp.mul_right (f' := fun t : E => f (y - t))
    exact hcont.integrable_of_hasCompactSupport (μ := μ) hcomp'
  have h_int :
      |mollify (n := n) k f x - mollify (n := n) k f y|
        = |∫ t : E, φ t * (f (x - t) - f (y - t)) ∂μ| := by
    have hsub :
        mollify (n := n) k f x - mollify (n := n) k f y =
          ∫ t : E, (φ t * f (x - t) - φ t * f (y - t)) ∂μ := by
      simp only [hPt, MeasureTheory.integral_sub hFx_int hFy_int]
    have hsim :
        (fun t : E => φ t * f (x - t) - φ t * f (y - t)) =
          fun t : E => φ t * (f (x - t) - f (y - t)) := by
      funext t
      ring
    simp only [hsub, hsim]
  -- Use `|∫| ≤ ∫ | |` and the Lipschitz bound inside.
  have h2 :
      |∫ t : E, φ t * (f (x - t) - f (y - t)) ∂μ|
        ≤ ∫ t : E, |φ t * (f (x - t) - f (y - t))| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := fun t =>
      φ t * (f (x - t) - f (y - t)))
  have hpoint : ∀ t, |φ t * (f (x - t) - f (y - t))| ≤ (C : ℝ) * dist x y * φ t := by
    intro t
    have hL : |f (x - t) - f (y - t)| ≤ (C : ℝ) * dist (x - t) (y - t) := by
      simpa only [dist_sub_eq_dist_add_right, sub_add_cancel, dist_eq] using
        hf.dist_le_mul (x - t) (y - t)
    have hdist : dist (x - t) (y - t) = dist x y := by simp [sub_eq_add_neg, dist_add_right]
    have hφ : 0 ≤ φ t := hφ_nonneg t
    calc
      |φ t * (f (x - t) - f (y - t))|
          = φ t * |f (x - t) - f (y - t)| := by simp [abs_mul, hφ, abs_of_nonneg]
      _ ≤ φ t * ((C : ℝ) * dist x y) := by
            gcongr
            simpa [hdist] using hL
      _ = (C : ℝ) * dist x y * φ t := by ring
  have hmono :
      ∫ t : E, |φ t * (f (x - t) - f (y - t))| ∂μ
        ≤ ∫ t : E, (C : ℝ) * dist x y * φ t ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun _ => by positivity)
      ?_ (Filter.Eventually.of_forall hpoint)
    simpa [mul_assoc] using (hφ_int.const_mul ((C : ℝ) * dist x y))
  have hconst :
      (∫ t : E, (C : ℝ) * dist x y * φ t ∂μ) = (C : ℝ) * dist x y := by
    -- Pull out the constant `(C * dist x y)` and use `∫ φ = 1`.
    have h :=
      (MeasureTheory.integral_const_mul ((C : ℝ) * dist x y) (fun t : E => φ t) (μ := μ))
    simpa only [mul_assoc, hφ_one, mul_one] using h
  have :
      |mollify (n := n) k f x - mollify (n := n) k f y| ≤ (C : ℝ) * dist x y := by
    have h' := le_trans h2 hmono
    simpa only [h_int, ge_iff_le, hconst] using h'
  simpa only [dist_eq, h_int, ge_iff_le] using this

/-!
## Pointwise approximation for Lipschitz functions

For a Lipschitz function, mollification by a kernel supported in the ball of radius `rOut`
approximates the original function pointwise with error at most `C * rOut`.

This is the standard estimate:
`|(φ ⋆ f)(x) - f(x)| ≤ ∫ φ(t) * |f(x-t) - f(x)| dt ≤ C * rOut * ∫ φ = C * rOut`.
-/

lemma abs_mollify_sub_le_of_lipschitzWith {f : E → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (k : ℕ) (x : E) :
    |mollify (n := n) k f x - f x| ≤ (C : ℝ) * (mollifierBump (n := n) k).rOut := by
  classical
  let μ : Measure E := volume
  have : μ.IsAddHaarMeasure := by infer_instance
  have : MeasureTheory.IsLocallyFiniteMeasure μ := by infer_instance
  have : μ.IsOpenPosMeasure := by infer_instance
  let φ : E → ℝ := (mollifierBump (n := n) k).normed μ
  have hφ_support : Function.support φ ⊆ Metric.ball (0 : E) (mollifierBump (n := n) k).rOut := by
    simpa [φ] using ((mollifierBump (n := n) k).support_normed_eq (μ := μ)).subset
  have hφ_nonneg : ∀ t, 0 ≤ φ t := by
    simpa [φ] using (mollifierBump (n := n) k).nonneg_normed (μ := μ)
  have hφ_cont : Continuous φ := by
    simpa [φ] using
      (mollifierBump (n := n) k).contDiff_normed (μ := μ) (n := (1 : ℕ∞)) |>.continuous
  have hφ_int : Integrable φ μ :=
    hφ_cont.integrable_of_hasCompactSupport (μ := μ)
      (by simpa [φ] using (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ))
  have hφ_one : (∫ t : E, φ t ∂μ) = 1 := by
    simpa [φ] using (mollifierBump (n := n) k).integral_normed (μ := μ)

  have hmollify :
      mollify (n := n) k f x = ∫ t : E, φ t * f (x - t) ∂μ := by
    simp only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, μ, φ]

  -- Write the difference as an integral of differences.
  have hdiff :
      mollify (n := n) k f x - f x = ∫ t : E, φ t * (f (x - t) - f x) ∂μ := by
    have hf_int : Integrable (fun t : E => φ t * f (x - t)) μ := by
      have hcont : Continuous fun t : E => φ t * f (x - t) := by
        have htrans : Continuous fun t : E => x - t := by fun_prop
        exact hφ_cont.mul (hf.continuous.comp htrans)
      have hcomp : HasCompactSupport fun t : E => φ t * f (x - t) := by
        have hφ_comp : HasCompactSupport φ := by
          simpa [φ] using (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ)
        change HasCompactSupport (φ * fun t : E => f (x - t))
        exact hφ_comp.mul_right (f' := fun t : E => f (x - t))
      exact hcont.integrable_of_hasCompactSupport (μ := μ) hcomp
    have hf_const : Integrable (fun _t : E => φ _t * f x) μ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hφ_int.const_mul (f x))
    have :
        ∫ t : E, φ t * f (x - t) ∂μ - ∫ t : E, φ t * f x ∂μ =
          ∫ t : E, (φ t * f (x - t) - φ t * f x) ∂μ := by
      simp only [MeasureTheory.integral_sub hf_int hf_const]
    calc
      mollify (n := n) k f x - f x
          = (∫ t : E, φ t * f (x - t) ∂μ) - f x := by simp [hmollify]
      _ = (∫ t : E, φ t * f (x - t) ∂μ) - (∫ t : E, φ t * f x ∂μ) := by
            -- `∫ φ(t) * f(x) dt = (∫ φ) * f(x) = f(x)`.
            have hx :
                (∫ t : E, φ t * f x ∂μ) = f x := by
              have hmul :
                  (∫ t : E, φ t * f x ∂μ) = (∫ t : E, φ t ∂μ) * f x := by
                simpa only using (MeasureTheory.integral_mul_const (μ := μ) (r := f x) (f := φ))
              simp only [hmul, hφ_one, one_mul]
            simp only [hx]
      _ = ∫ t : E, (φ t * f (x - t) - φ t * f x) ∂μ := this
      _ = ∫ t : E, φ t * (f (x - t) - f x) ∂μ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with t
            ring

  -- Pointwise bound on the integrand.
  have hpoint :
      ∀ t : E, |φ t * (f (x - t) - f x)|
        ≤ (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t := by
    intro t
    by_cases ht : t ∈ Function.support φ
    ·
      have hLip :
          |f (x - t) - f x| ≤ (C : ℝ) * dist (x - t) x := by
        simpa [Real.dist_eq, abs_sub_comm] using hf.dist_le_mul (x - t) x
      have hdist : dist (x - t) x = ‖t‖ := by
        simp only [sub_eq_add_neg, dist_eq_norm, add_assoc, add_neg_cancel_comm_assoc, norm_neg]
      have ht' : t ∈ Metric.ball (0 : E) (mollifierBump (n := n) k).rOut := hφ_support ht
      have ht_norm : ‖t‖ ≤ (mollifierBump (n := n) k).rOut := by
        have : dist t (0 : E) < (mollifierBump (n := n) k).rOut := by
          simpa only [dist_eq_norm, sub_zero, Metric.mem_ball] using ht'
        exact le_of_lt (by simpa using this)
      have hφt : 0 ≤ φ t := hφ_nonneg t
      calc
        |φ t * (f (x - t) - f x)|
            = φ t * |f (x - t) - f x| := by simp [abs_mul, hφt, abs_of_nonneg]
        _ ≤ φ t * ((C : ℝ) * ‖t‖) := by
              gcongr
              simpa [hdist] using hLip
        _ ≤ φ t * ((C : ℝ) * (mollifierBump (n := n) k).rOut) := by
              gcongr
        _ = (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t := by ring
    ·
      have hφ0 : φ t = 0 := by
        by_contra hφ0
        exact ht (by simp [Function.mem_support, hφ0])
      simp [hφ0]

  have hInt : Integrable (fun t : E => |φ t * (f (x - t) - f x)|) μ := by
    have hmeas :
        AEStronglyMeasurable (fun t : E => |φ t * (f (x - t) - f x)|) μ := by
      have hcont : Continuous fun t : E => φ t * (f (x - t) - f x) := by
        have htrans : Continuous fun t : E => x - t := by fun_prop
        exact hφ_cont.mul ((hf.continuous.comp htrans).sub continuous_const)
      exact (hcont.abs.measurable.aestronglyMeasurable)
    have hdom :
        ∀ᵐ t ∂μ, |φ t * (f (x - t) - f x)| ≤ (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t :=
      Filter.Eventually.of_forall hpoint
    have hRHS_int :
        Integrable (fun t : E => (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t) μ := by
      simpa [mul_assoc] using (hφ_int.const_mul ((C : ℝ) * (mollifierBump (n := n) k).rOut))
    have hdom_norm :
        ∀ᵐ t ∂μ,
          ‖(fun t : E => |φ t * (f (x - t) - f x)|) t‖
            ≤ (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t := by
      simpa [Real.norm_eq_abs] using hdom
    exact hRHS_int.mono' hmeas hdom_norm

  -- Conclude by `|∫| ≤ ∫ | | ≤ ∫ RHS = C * rOut`.
  have habs :
      |∫ t : E, φ t * (f (x - t) - f x) ∂μ|
        ≤ ∫ t : E, |φ t * (f (x - t) - f x)| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := μ)
      (f := fun t : E => φ t * (f (x - t) - f x))
  have hmono :
      (∫ t : E, |φ t * (f (x - t) - f x)| ∂μ)
        ≤ ∫ t : E, (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t ∂μ := by
    refine MeasureTheory.integral_mono (μ := μ) hInt ?_ ?_
    · simpa [mul_assoc] using (hφ_int.const_mul ((C : ℝ) * (mollifierBump (n := n) k).rOut))
    · intro t
      exact hpoint t
  have hconst :
      (∫ t : E, (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t ∂μ)
        = (C : ℝ) * (mollifierBump (n := n) k).rOut := by
    have h :=
      (MeasureTheory.integral_const_mul ((C : ℝ) * (mollifierBump (n := n) k).rOut) (fun t : E => φ t)
        (μ := μ))
    simpa [mul_assoc, hφ_one] using h
  have :
      |mollify (n := n) k f x - f x|
        ≤ (C : ℝ) * (mollifierBump (n := n) k).rOut := by
    calc
      |mollify (n := n) k f x - f x|
          = |∫ t : E, φ t * (f (x - t) - f x) ∂μ| := by
              simp [hdiff]
      _ ≤ ∫ t : E, |φ t * (f (x - t) - f x)| ∂μ := habs
      _ ≤ ∫ t : E, (C : ℝ) * (mollifierBump (n := n) k).rOut * φ t ∂μ := hmono
      _ = (C : ℝ) * (mollifierBump (n := n) k).rOut := hconst
  simpa only [mollify, ge_iff_le] using this

lemma mollify_contDiff (k : ℕ) {f : E → ℝ}
    (hf : LocallyIntegrable f (volume : Measure E)) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify (n := n) k f) := by
  classical
  let μ : Measure E := volume
  have : IsAddLeftInvariant μ := by infer_instance
  have : IsNegInvariant μ := by infer_instance
  simpa [mollify, μ] using
    ((mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      ((mollifierBump (n := n) k).contDiff_normed (μ := μ) (n := (⊤ : ℕ∞))) hf

lemma hasCompactSupport_mollify {f : E → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (mollify (n := n) k f) := by
  classical
  have hφ :
      HasCompactSupport ((mollifierBump (n := n) k).normed (volume : Measure E)) :=
    (mollifierBump (n := n) k).hasCompactSupport_normed (μ := (volume : Measure E))
  simpa [mollify] using
    (HasCompactSupport.convolution (μ := (volume : Measure E))
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hφ hf)

lemma mollify_range {f : E → ℝ} (hf_cont : Continuous f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (k : ℕ) (x : E) :
    0 ≤ mollify (n := n) k f x ∧ mollify (n := n) k f x ≤ 1 := by
  classical
  let μ : Measure E := volume
  have : μ.IsAddHaarMeasure := by infer_instance
  have : MeasureTheory.IsLocallyFiniteMeasure μ := by infer_instance
  have : μ.IsOpenPosMeasure := by infer_instance
  let φ : E → ℝ := (mollifierBump (n := n) k).normed μ
  have hφ_nonneg : ∀ x, 0 ≤ φ x := by
    simpa [φ] using (mollifierBump (n := n) k).nonneg_normed (μ := μ)
  have hφ_supp : HasCompactSupport φ := by
    simpa [φ] using (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ)
  have hφ_cont : Continuous φ := by
    simpa [φ] using
      (mollifierBump (n := n) k).contDiff_normed (μ := μ) (n := (1 : ℕ∞)) |>.continuous
  have hφ_int : MeasureTheory.Integrable φ μ :=
    hφ_cont.integrable_of_hasCompactSupport (μ := μ) hφ_supp
  have hφ_int_norm : MeasureTheory.Integrable (fun x => ‖φ x‖) μ := hφ_int.norm
  have hf_loc : MeasureTheory.LocallyIntegrable f μ := hf_cont.locallyIntegrable (μ := μ)
  have h_exists : MeasureTheory.ConvolutionExists φ f (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    (hφ_supp.convolutionExists_left (μ := μ) (L := ContinuousLinearMap.lsmul ℝ ℝ) hφ_cont hf_loc)
  have h_integrable :
      MeasureTheory.Integrable (fun t : E => φ t * f (x - t)) μ := by
    have hmeas :
        MeasureTheory.AEStronglyMeasurable (fun t : E => φ t * f (x - t)) μ := by
      have hf_meas : Measurable f := hf_cont.measurable
      have hshift : Measurable fun t : E => x - t := by
        change Measurable ((fun _ : E => x) + -id)
        exact measurable_const.add measurable_id.neg
      exact (hφ_cont.measurable.mul (hf_meas.comp hshift)).aestronglyMeasurable
    have hbound : ∀ᵐ t ∂μ, ‖φ t * f (x - t)‖ ≤ ‖φ t‖ := by
      refine Filter.Eventually.of_forall ?_
      intro t
      have ht : |f (x - t)| ≤ 1 := by
        have := hf_range (x - t)
        exact abs_le.2 ⟨by linarith [this.1], this.2⟩
      have : |φ t| * |f (x - t)| ≤ |φ t| := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left ht (abs_nonneg (φ t))
      simpa [Real.norm_eq_abs, abs_mul] using this
    exact hφ_int_norm.mono' hmeas hbound
  constructor
  · -- nonneg
    have : 0 ≤ (∫ t : E, φ t * f (x - t) ∂μ) := by
      refine MeasureTheory.integral_nonneg ?_
      intro t
      have hf0 : 0 ≤ f (x - t) := (hf_range (x - t)).1
      exact mul_nonneg (hφ_nonneg t) hf0
    simpa only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ge_iff_le] using this
  · -- ≤ 1
    have hle :
        (∫ t : E, φ t * f (x - t) ∂μ) ≤ ∫ t : E, φ t ∂μ := by
      refine MeasureTheory.integral_mono h_integrable hφ_int ?_
      intro t
      have hf1 : f (x - t) ≤ 1 := (hf_range (x - t)).2
      have hφ0 : 0 ≤ φ t := hφ_nonneg t
      have : φ t * f (x - t) ≤ φ t * 1 := mul_le_mul_of_nonneg_left hf1 hφ0
      simpa using this
    have hint : (∫ t : E, φ t ∂μ) = 1 := by
      simpa only using (mollifierBump (n := n) k).integral_normed (μ := μ)
    have : (∫ t : E, φ t * f (x - t) ∂μ) ≤ (1 : ℝ) := by simpa [hint] using hle
    simpa only [mollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ge_iff_le] using this

lemma ae_tendsto_mollify_of_locallyIntegrable {f : E → ℝ}
    (hf : LocallyIntegrable f (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      Filter.Tendsto (fun k : ℕ => mollify (n := n) k f x) Filter.atTop (nhds (f x)) := by
  classical
  have h'φ :
      (∀ᶠ k : ℕ in Filter.atTop,
        (mollifierBump (n := n) k).rOut ≤ (2 : ℝ) * (mollifierBump (n := n) k).rIn) :=
    Filter.Eventually.of_forall (mollifierBump_rOut_le_two_mul_rIn (n := n))
  simpa [mollify] using
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) (φ := fun k : ℕ => mollifierBump (n := n) k)
      (l := Filter.atTop) (K := (2 : ℝ))
      (hφ := tendsto_mollifierBump_rOut (n := n))
      (h'φ := by simpa [two_mul] using h'φ)
      (hg := hf))

lemma ae_tendsto_mollify_of_locallyIntegrable_gaussian {f : E → ℝ}
    (hf : LocallyIntegrable f (volume : Measure E)) :
    ∀ᵐ x ∂gaussianMeasureEuc n,
      Filter.Tendsto (fun k : ℕ => mollify (n := n) k f x) Filter.atTop (nhds (f x)) := by
  classical
  have habs : gaussianMeasureEuc n ≪ (volume : Measure E) :=
    gaussianMeasureEuc_absolutelyContinuous_volume n
  have hvol :
      ∀ᵐ x ∂(volume : Measure E),
        Filter.Tendsto (fun k : ℕ => mollify (n := n) k f x) Filter.atTop (nhds (f x)) :=
    ae_tendsto_mollify_of_locallyIntegrable (n := n) (f := f) hf
  exact (Filter.Eventually.filter_mono habs.ae_le) hvol

/-!
## Line derivatives and mollification

We use the integration-by-parts identity for line derivatives of Lipschitz functions
(`LipschitzWith.integral_lineDeriv_mul_eq`) to show mollification commutes with line derivatives.
-/

/-- For Lipschitz `f`, mollification commutes with line derivatives:
`∂ᵥ (mollify k f) x = mollify k (∂ᵥ f) x`. -/
lemma lineDeriv_mollify_eq_mollify_lineDeriv {f : E → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    (k : ℕ) (x v : E) :
    lineDeriv ℝ (mollify (n := n) k f) x v =
      mollify (n := n) k (fun y => lineDeriv ℝ f y v) x := by
  classical
  let μ : Measure E := volume
  have : IsAddLeftInvariant μ := by infer_instance
  have : IsNegInvariant μ := by infer_instance
  have : MeasurableAdd E := by infer_instance
  have : MeasurableNeg E := by infer_instance
  have : SFinite μ := by infer_instance
  let φ : E → ℝ := (mollifierBump (n := n) k).normed μ
  have hφ_comp : HasCompactSupport φ := (mollifierBump (n := n) k).hasCompactSupport_normed (μ := μ)
  have hφ_smooth : ContDiff ℝ 1 φ := by
    simpa [φ] using (mollifierBump (n := n) k).contDiff_normed (μ := μ) (n := (1 : ℕ∞))
  have hf_locInt : LocallyIntegrable f μ := hf.continuous.locallyIntegrable

  -- `mollify k f = f ⋆ φ`
  have hmollify : mollify (n := n) k f = (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) := by
    funext y
    have hL :
        mollify (n := n) k f y = ∫ t : E, φ (y - t) * f t ∂μ := by
      simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul, μ, φ]
    have hR :
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) y = ∫ t : E, f t * φ (y - t) ∂μ := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, μ]
    refine hL.trans ?_
    refine (hR.trans ?_).symm
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with t
    simp only [mul_comm]

  -- `f ⋆ φ` is differentiable since `φ` is smooth with compact support
  have hdiff : DifferentiableAt ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x := by
    have hcont : ContDiff ℝ 1 (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) :=
      hφ_comp.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hf_locInt hφ_smooth
    exact (hcont.differentiable (by simp)).differentiableAt
  have h_line :
      lineDeriv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v =
        fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v := by
    simpa only using hdiff.lineDeriv_eq_fderiv (v := v)

  have h_hasFDerivAt :=
    (hφ_comp.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      (hf := hf_locInt) (hg := hφ_smooth) x)

  have h_deriv :
      lineDeriv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v =
        ∫ t : E, f t * (lineDeriv ℝ φ (x - t) v) ∂μ := by
    have h_fderiv :
        fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v =
          ((f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, μ] fderiv ℝ φ) x) v := by
      simpa only using congrArg (fun (Lx : E →L[ℝ] ℝ) => Lx v) h_hasFDerivAt.fderiv
    have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv (by simp only [ne_eq,
      one_ne_zero, not_false_eq_true])
    have h_eval :
        ((f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, μ] fderiv ℝ φ) x) v =
          (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun y => (fderiv ℝ φ y) v)) x := by
      simpa only using
        (MeasureTheory.convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
          (f := f) (g := fderiv ℝ φ) (hf := hf_locInt) (hcg := hφ_comp.fderiv ℝ) (hg :=
          hcont_fderiv) (x₀ := x) (x := v))
    have hφdiff : ∀ t : E, (fderiv ℝ φ t) v = lineDeriv ℝ φ t v := by
      intro t
      have ht : DifferentiableAt ℝ φ t := (hφ_smooth.differentiable (by simp only [ne_eq,
        one_ne_zero, not_false_eq_true])).differentiableAt
      simpa using (ht.lineDeriv_eq_fderiv (v := v)).symm
    calc
      lineDeriv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v
          = fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v := by
              simp only [h_line]
      _ = ((f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, μ] fderiv ℝ φ) x) v := h_fderiv
      _ = (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun y => (fderiv ℝ φ y) v)) x := h_eval
      _ = ∫ t : E, f t * (fderiv ℝ φ (x - t) v) ∂μ := by
            simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, μ]
      _ = ∫ t : E, f t * lineDeriv ℝ φ (x - t) v ∂μ := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with t
            simp only [hφdiff (x - t)]

  -- Integration by parts to move the derivative from `φ(x-·)` onto `f`.
  have hIBP :
      (∫ t : E, f t * lineDeriv ℝ φ (x - t) v ∂μ) =
        ∫ t : E, lineDeriv ℝ f t v * φ (x - t) ∂μ := by
    let g : E → ℝ := fun t => φ (x - t)
    have hg_comp : HasCompactSupport g := by
      change HasCompactSupport (φ ∘ ⇑(Homeomorph.subLeft x))
      exact hφ_comp.comp_homeomorph (Homeomorph.subLeft x)
    have hg_smooth : ContDiff ℝ 1 g := by
      have hsub : ContDiff ℝ 1 (fun t : E => x - t) := by
        simpa only [sub_eq_add_neg, id_eq] using (contDiff_const.add contDiff_id.neg)
      exact hφ_smooth.comp hsub
    obtain ⟨D, hg_lip⟩ : ∃ D : NNReal, LipschitzWith D g :=
      ContDiff.lipschitzWith_of_hasCompactSupport hg_comp hg_smooth (by simp)
    have hIBP0 :=
      LipschitzWith.integral_lineDeriv_mul_eq (μ := μ) (hf := hf) (hg := hg_lip) (h'g := hg_comp) (v := v)
    have hline_g : ∀ t : E, lineDeriv ℝ g t (-v) = lineDeriv ℝ φ (x - t) v := by
      intro t
      simp only [lineDeriv, sub_eq_add_neg, smul_neg, neg_add_rev, neg_neg, add_comm, add_left_comm,
        g]
    simpa only [hline_g, mul_comm] using hIBP0.symm

  have h_rhs :
      mollify (n := n) k (fun y => lineDeriv ℝ f y v) x =
        ∫ t : E, lineDeriv ℝ f t v * φ (x - t) ∂μ := by
    simp only [mollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm,
      μ, φ]

  simpa only [hmollify, h_rhs] using (h_deriv.trans hIBP)

end Gaussian
