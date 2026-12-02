import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Mollifying Lipschitz functions on the line

One-dimensional smoothing of Lipschitz functions by convolution with a normed bump
(`LipschitzSmoothApprox1D.mollify`).

The slice invariance principle is first proved for smooth test functions; this file constructs
a smooth approximant `ψs = mollify k ψ` of a Lipschitz `ψ` with explicit bounds:

* `ψs` is `C^∞`,
* `‖ψs - ψ‖∞` is at most the Lipschitz constant times the bump radius `1 / (k + 1)`,
* when `|ψ| ≤ 1`, `|ψs| ≤ 1` and the first three derivatives of `ψs` are bounded by the `L¹`
  norms of the corresponding derivatives of the kernel; the third one scales as
  `(k + 1)^3` times its value at `k = 0`.

The constants are explicit but not optimized.
-/

namespace Invariance.FKMW

open scoped Convolution
open Real MeasureTheory Filter
open MeasureTheory.Measure

noncomputable section

namespace LipschitzSmoothApprox1D

/-! ### A concrete family of 1D mollifiers -/

/-- The radius `1 / (k + 1)` of the `k`-th mollifier. -/
noncomputable def mollifierRadius (k : ℕ) : ℝ :=
  (1 : ℝ) / ((k : ℝ) + 1)

lemma mollifierRadius_pos (k : ℕ) : 0 < mollifierRadius k := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  simpa [mollifierRadius] using (one_div_pos.mpr hk)

/-- The smooth bump centred at `0` with inner radius `mollifierRadius k / 2` and outer radius
`mollifierRadius k`. -/
noncomputable def mollifierBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨mollifierRadius k / 2, mollifierRadius k,
    half_pos (mollifierRadius_pos k),
    half_lt_self (mollifierRadius_pos k)⟩

lemma mollifierBump_rOut (k : ℕ) :
    (mollifierBump k).rOut = mollifierRadius k := rfl

/-- The `k`-th mollifier kernel: `mollifierBump k` normalized to have integral `1`. -/
noncomputable def mollifierKernel (k : ℕ) : ℝ → ℝ :=
  (mollifierBump k).normed (volume : Measure ℝ)

/-- The convolution `mollifierKernel k ⋆ f` of `f` with the `k`-th mollifier kernel. -/
noncomputable def mollify (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  mollifierKernel k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f

lemma mollify_def (k : ℕ) (f : ℝ → ℝ) :
    mollify k f =
      mollifierKernel k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f := rfl

/-! ### Scaling relations for the fixed-ratio bump family -/

lemma mollifierBump_apply_eq_mollifierBump_zero_mul (k : ℕ) (x : ℝ) :
    mollifierBump k x = mollifierBump 0 ((k + 1 : ℝ) * x) := by
  -- Both bumps use ratio `rOut / rIn = 2`; only the inner linear scaling changes.
  simp [mollifierBump, mollifierRadius, ContDiffBump.apply]
  -- It remains to check that the ratio is `2`.
  have hne : ((k : ℝ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero k)
  have hne' : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero hne
  have hratio : ((k : ℝ) + 1)⁻¹ / (((k : ℝ) + 1)⁻¹ / 2) = (2 : ℝ) := by
    field_simp [hne']
  simp [hratio, mul_assoc]

lemma integral_mollifierBump_eq (k : ℕ) :
    (∫ x : ℝ, mollifierBump k x) = ((k + 1 : ℝ)⁻¹) * (∫ x : ℝ, mollifierBump 0 x) := by
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  calc
    (∫ x : ℝ, mollifierBump k x)
        = ∫ x : ℝ, mollifierBump 0 ((k + 1 : ℝ) * x) := by
            refine MeasureTheory.integral_congr_ae ?_
            refine Filter.Eventually.of_forall ?_
            intro x
            simpa using (mollifierBump_apply_eq_mollifierBump_zero_mul (k := k) x)
    _ = |((k + 1 : ℝ)⁻¹)| • (∫ x : ℝ, mollifierBump 0 x) := by
          -- Haar scaling for Lebesgue measure on `ℝ`.
          simpa [smul_eq_mul] using
            (MeasureTheory.Measure.integral_comp_mul_left
              (g := fun x : ℝ => (mollifierBump 0 x)) (a := (k + 1 : ℝ)))
    _ = ((k + 1 : ℝ)⁻¹) * (∫ x : ℝ, mollifierBump 0 x) := by
          simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hk_pos)]

lemma mollifierKernel_eq_mul_comp_mollifierKernel_zero (k : ℕ) (x : ℝ) :
    mollifierKernel k x = (k + 1 : ℝ) * mollifierKernel 0 ((k + 1 : ℝ) * x) := by
  classical
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  have hk_ne : (k + 1 : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hbump : mollifierBump k x = mollifierBump 0 ((k + 1 : ℝ) * x) := by
    simpa using (mollifierBump_apply_eq_mollifierBump_zero_mul (k := k) x)
  have hI0_pos :
      0 < (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) := by
    simpa using (ContDiffBump.integral_pos (f := mollifierBump 0) (μ := (volume : Measure ℝ)))
  have hI0_ne : (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) ≠ 0 := ne_of_gt hI0_pos

  have hIk0 :
      (∫ t : ℝ, (mollifierBump k) t ∂(volume : Measure ℝ)) =
        ((k + 1 : ℝ)⁻¹) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) := by
    have hk_pos' : 0 < (k + 1 : ℝ) := by positivity
    calc
      (∫ t : ℝ, (mollifierBump k) t ∂(volume : Measure ℝ))
          = ∫ t : ℝ, (mollifierBump 0) ((k + 1 : ℝ) * t) ∂(volume : Measure ℝ) := by
              refine MeasureTheory.integral_congr_ae ?_
              refine Filter.Eventually.of_forall ?_
              intro t
              simpa using (mollifierBump_apply_eq_mollifierBump_zero_mul (k := k) t)
      _ = |((k + 1 : ℝ)⁻¹)| • (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) := by
            -- Haar scaling for Lebesgue measure on `ℝ`.
            simpa [smul_eq_mul] using
              (MeasureTheory.Measure.integral_comp_mul_left
                (g := fun t : ℝ => (mollifierBump 0) t) (a := (k + 1 : ℝ)))
      _ = ((k + 1 : ℝ)⁻¹) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) := by
            simp [smul_eq_mul, abs_of_pos (inv_pos.mpr hk_pos')]

  have hIk_inv :
      (∫ t : ℝ, (mollifierBump k) t ∂(volume : Measure ℝ))⁻¹ =
        (k + 1 : ℝ) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ))⁻¹ := by
    have hinv := congrArg Inv.inv hIk0
    calc
      (∫ t : ℝ, (mollifierBump k) t ∂(volume : Measure ℝ))⁻¹
          = (((k + 1 : ℝ)⁻¹) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)))⁻¹ := by
              simpa using hinv
      _ = (k + 1 : ℝ) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ))⁻¹ := by
            field_simp [hk_ne, hI0_ne]

  simp [mollifierKernel, ContDiffBump.normed_def, hbump, div_eq_mul_inv]
  have hIk_ne : (∫ t : ℝ, (mollifierBump k) t ∂(volume : Measure ℝ)) ≠ 0 := by
    have hk_inv_ne : ((k + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero hk_ne
    intro hzero
    have hz :
        ((k + 1 : ℝ)⁻¹) * (∫ t : ℝ, (mollifierBump 0) t ∂(volume : Measure ℝ)) = 0 := by
      simpa [hIk0] using hzero
    rcases mul_eq_zero.mp hz with hz | hz
    · exact (hk_inv_ne hz).elim
    · exact (hI0_ne hz).elim
  field_simp [hIk_ne, hI0_ne]
  rw [hIk0]
  field_simp [hk_ne, hI0_ne]

lemma integral_abs_iteratedDeriv_three_mollifierKernel_eq (k : ℕ) :
    (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel k) t|)
      = (k + 1 : ℝ) ^ 3 * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
  classical
  have hk_pos : 0 < (k + 1 : ℝ) := by positivity
  set c : ℝ := (k + 1 : ℝ)
  have hc_pos : 0 < c := hk_pos
  have hcd0 : ContDiff ℝ 3 (mollifierKernel 0) := by
    simpa [mollifierKernel] using (mollifierBump 0).contDiff_normed (μ := (volume : Measure ℝ)) (n := (3 : ℕ∞))
  have hker : mollifierKernel k = fun x : ℝ => c * mollifierKernel 0 (c * x) := by
    funext x
    simpa [c, mul_assoc] using
      (mollifierKernel_eq_mul_comp_mollifierKernel_zero (k := k) (x := x))
  have hderiv :
      ∀ x : ℝ,
        iteratedDeriv 3 (mollifierKernel k) x =
          (c ^ 4) * iteratedDeriv 3 (mollifierKernel 0) (c * x) := by
    intro x
    rw [hker]
    -- Pull out the outer constant and apply the scaling rule for `iteratedDeriv`.
    have hcdAt : ContDiffAt ℝ 3 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
      simpa [Function.comp_def] using (hcd0.contDiffAt.comp x (by fun_prop))
    have hmul :
        iteratedDeriv 3 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x =
          c * iteratedDeriv 3 (fun x : ℝ => mollifierKernel 0 (c * x)) x := by
      exact
        (iteratedDeriv_const_mul (n := 3) (c := c)
          (f := fun x : ℝ => mollifierKernel 0 (c * x)) (x := x) hcdAt)
    have hcomp :
        iteratedDeriv 3 (fun x : ℝ => mollifierKernel 0 (c * x)) x =
          c ^ 3 * iteratedDeriv 3 (mollifierKernel 0) (c * x) := by
      have hfun :=
        congrArg (fun f : ℝ → ℝ => f x)
          (iteratedDeriv_comp_const_mul (n := 3) (f := mollifierKernel 0) (h := hcd0) (c := c))
      simpa [Function.comp, mul_assoc] using hfun
    calc
      iteratedDeriv 3 (fun x : ℝ => c * mollifierKernel 0 (c * x)) x
          = c * iteratedDeriv 3 (fun x : ℝ => mollifierKernel 0 (c * x)) x := hmul
      _ = c * (c ^ 3 * iteratedDeriv 3 (mollifierKernel 0) (c * x)) := by simp [hcomp]
      _ = (c ^ 4) * iteratedDeriv 3 (mollifierKernel 0) (c * x) := by ring
  -- Integrate the absolute values using the scaling rule for Lebesgue measure.
  have hcomp_int :
      (∫ x : ℝ, |iteratedDeriv 3 (mollifierKernel 0) (c * x)|)
        = |c⁻¹| • (∫ y : ℝ, |iteratedDeriv 3 (mollifierKernel 0) y|) := by
    simpa [smul_eq_mul] using
      (MeasureTheory.Measure.integral_comp_mul_left
        (g := fun y : ℝ => |iteratedDeriv 3 (mollifierKernel 0) y|) (a := c))
  calc
    (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel k) t|)
        = ∫ t : ℝ, |(c ^ 4) * iteratedDeriv 3 (mollifierKernel 0) (c * t)| := by
            refine MeasureTheory.integral_congr_ae ?_
            refine Filter.Eventually.of_forall ?_
            intro t
            simp [hderiv t]
    _ = |c ^ 4| * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) (c * t)|) := by
          simp [abs_mul, MeasureTheory.integral_const_mul]
    _ = |c ^ 4| * (|c⁻¹| * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) := by
          simp [hcomp_int, smul_eq_mul]
    _ = (c ^ 3) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
          have hc_ne : c ≠ 0 := ne_of_gt hc_pos
          have habsc : |c| = c := abs_of_pos hc_pos
          simp [habsc, mul_assoc, pow_succ, hc_ne]
    _ = (k + 1 : ℝ) ^ 3 * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
          simp [c]

/-! ### Regularity -/

lemma mollifierKernel_hasCompactSupport (k : ℕ) :
    HasCompactSupport (mollifierKernel k) := by
  simpa [mollifierKernel] using
    (mollifierBump k).hasCompactSupport_normed (μ := (volume : Measure ℝ))

lemma mollifierKernel_contDiff (k : ℕ) (n : ℕ∞) :
    ContDiff ℝ n (mollifierKernel k) := by
  simpa [mollifierKernel] using
    (mollifierBump k).contDiff_normed (μ := (volume : Measure ℝ)) (n := n)

lemma mollify_contDiff (k : ℕ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify k f) := by
  classical
  let μ : Measure ℝ := (volume : Measure ℝ)
  have : IsAddLeftInvariant μ := by infer_instance
  have : IsNegInvariant μ := by infer_instance
  simpa [mollify, mollifierKernel, μ] using
    (mollifierKernel_hasCompactSupport k).contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      (mollifierKernel_contDiff k (n := (⊤ : ℕ∞))) hf

/-! ### Lipschitz approximation error -/

/-- For a `C`-Lipschitz `f`, `|mollify k f x - f x| ≤ C * rOut`, where `rOut = 1 / (k + 1)` is the
outer radius of the bump. -/
lemma abs_mollify_sub_le_of_lipschitzWith {f : ℝ → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) (k : ℕ) (x : ℝ) :
    |mollify k f x - f x| ≤ (C : ℝ) * (mollifierBump k).rOut := by
  classical
  let μ : Measure ℝ := (volume : Measure ℝ)
  have : BorelSpace ℝ := by infer_instance
  have : FiniteDimensional ℝ ℝ := by infer_instance
  have : μ.IsAddHaarMeasure := by infer_instance
  have : IsLocallyFiniteMeasure μ := by infer_instance
  have : μ.IsOpenPosMeasure := by infer_instance
  -- Apply the general bump-function approximation lemma with `ε = C * rOut`.
  have hmeas : AEStronglyMeasurable f μ := (hf.continuous.measurable.aestronglyMeasurable)
  have hball :
      ∀ y ∈ Metric.ball x (mollifierBump k).rOut, dist (f y) (f x) ≤ (C : ℝ) * (mollifierBump k).rOut := by
    intro y hy
    have hxy : dist (f y) (f x) ≤ (C : ℝ) * dist y x := hf.dist_le_mul y x
    have hy' : dist y x < (mollifierBump k).rOut := by
      simpa [Metric.mem_ball, dist_comm] using hy
    have : dist y x ≤ (mollifierBump k).rOut := le_of_lt hy'
    exact le_trans hxy (by gcongr)
  have hdist :=
    (ContDiffBump.dist_normed_convolution_le (μ := μ) (φ := mollifierBump k) (g := f)
      (x₀ := x) (ε := (C : ℝ) * (mollifierBump k).rOut) hmeas hball)
  simpa [mollify, mollifierKernel, Real.dist_eq, sub_eq_add_neg, μ] using hdist

/-! ### Third derivative bound for bounded inputs -/

lemma deriv_convolution_left_eq {κ f : ℝ → ℝ}
    (hκ_comp : HasCompactSupport κ)
    (hκ_smooth : ContDiff ℝ 1 κ)
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) =
      (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
  classical
  let μ : Measure ℝ := (volume : Measure ℝ)
  have : IsAddLeftInvariant μ := by infer_instance
  have : IsNegInvariant μ := by infer_instance
  have : SFinite μ := by infer_instance
  funext x
  have hderiv :
      HasDerivAt (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)
        ((deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x) x := by
    simpa using
      (_root_.HasCompactSupport.hasDerivAt_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
        (hcf := hκ_comp) (hf := hκ_smooth) (hg := hf) x)
  exact hderiv.deriv

lemma deriv_mollify_eq_convolution_deriv_kernel (k : ℕ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    deriv (mollify k f) =
      (deriv (mollifierKernel k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
  have hκ_comp : HasCompactSupport (mollifierKernel k) := mollifierKernel_hasCompactSupport k
  have hκ_smooth : ContDiff ℝ 1 (mollifierKernel k) := by
    simpa using (mollifierKernel_contDiff k (n := (1 : ℕ∞)))
  simpa [mollify] using (deriv_convolution_left_eq (κ := mollifierKernel k) (f := f) hκ_comp hκ_smooth hf)

lemma iteratedDeriv_three_mollify_eq_convolution_iteratedDeriv_three_kernel (k : ℕ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    iteratedDeriv 3 (mollify k f) =
      (iteratedDeriv 3 (mollifierKernel k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
  classical
  -- We commute `deriv` past convolution three times, then rewrite via `iteratedDeriv_eq_iterate`.
  let κ : ℝ → ℝ := mollifierKernel k
  have hκ_comp : HasCompactSupport κ := mollifierKernel_hasCompactSupport k
  have hκ_smooth4 : ContDiff ℝ 4 κ := by
    simpa [κ] using (mollifierKernel_contDiff k (n := (4 : ℕ∞)))
  have hκ_smooth1 : ContDiff ℝ 1 κ := hκ_smooth4.of_le (by norm_num)
  have h0 : deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) =
      (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) :=
    deriv_convolution_left_eq (κ := κ) (f := f) hκ_comp hκ_smooth1 hf
  have h1 : deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f)) =
      (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
    -- First rewrite by `h0`, then commute deriv once more with kernel `deriv κ`.
    have hκ1_comp : HasCompactSupport (deriv κ) := hκ_comp.deriv
    have hκ1_smooth1 : ContDiff ℝ 1 (deriv κ) := by
      have hκ1_smooth3 : ContDiff ℝ 3 (deriv κ) := by
        simpa using (ContDiff.deriv' (n := (3 : ℕ∞)) (f := κ) hκ_smooth4)
      exact hκ1_smooth3.of_le (by norm_num)
    calc
      deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f))
          = deriv (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
              simp [h0]
      _ = (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
            simpa using (deriv_convolution_left_eq (κ := deriv κ) (f := f) hκ1_comp hκ1_smooth1 hf)
  have h2 : deriv (deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f))) =
      (deriv (deriv (deriv κ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
    -- Rewrite by `h1`, then commute deriv with kernel `deriv (deriv κ)`.
    have hκ2_comp : HasCompactSupport (deriv (deriv κ)) := hκ_comp.deriv.deriv
    have hκ2_smooth1 : ContDiff ℝ 1 (deriv (deriv κ)) := by
      have hκ1_smooth3 : ContDiff ℝ 3 (deriv κ) := by
        simpa using (ContDiff.deriv' (n := (3 : ℕ∞)) (f := κ) hκ_smooth4)
      have hκ2_smooth2 : ContDiff ℝ 2 (deriv (deriv κ)) := by
        simpa using (ContDiff.deriv' (n := (2 : ℕ∞)) (f := deriv κ) hκ1_smooth3)
      exact hκ2_smooth2.of_le (by norm_num)
    calc
      deriv (deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f)))
          = deriv (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
              simp [h1]
      _ = (deriv (deriv (deriv κ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
            simpa using (deriv_convolution_left_eq (κ := deriv (deriv κ)) (f := f) hκ2_comp hκ2_smooth1 hf)
  ext x
  have h2x :
      deriv (deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f))) x =
        (deriv (deriv (deriv κ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) x := by
    simpa using congrArg (fun g => g x) h2
  have : (deriv^[3] (mollify k f)) x =
      (deriv (deriv (deriv κ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) x := by
    simp [mollify, κ, Function.iterate_succ_apply, h2x]
  simpa [iteratedDeriv_eq_iterate, κ] using this

lemma iteratedDeriv_two_mollify_eq_convolution_iteratedDeriv_two_kernel (k : ℕ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f (volume : Measure ℝ)) :
    iteratedDeriv 2 (mollify k f) =
      (iteratedDeriv 2 (mollifierKernel k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
  classical
  let κ : ℝ → ℝ := mollifierKernel k
  have hκ_comp : HasCompactSupport κ := mollifierKernel_hasCompactSupport k
  have hκ_smooth3 : ContDiff ℝ 3 κ := by
    simpa [κ] using (mollifierKernel_contDiff k (n := (3 : ℕ∞)))
  have hκ_smooth1 : ContDiff ℝ 1 κ := hκ_smooth3.of_le (by norm_num)
  have h0 : deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) =
      (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) :=
    deriv_convolution_left_eq (κ := κ) (f := f) hκ_comp hκ_smooth1 hf
  have h1 : deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f)) =
      (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
    have hκ1_comp : HasCompactSupport (deriv κ) := hκ_comp.deriv
    have hκ1_smooth1 : ContDiff ℝ 1 (deriv κ) := by
      have hκ1_smooth2 : ContDiff ℝ 2 (deriv κ) := by
        simpa using (ContDiff.deriv' (n := (2 : ℕ∞)) (f := κ) hκ_smooth3)
      exact hκ1_smooth2.of_le (by norm_num)
    calc
      deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f))
          = deriv (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
              simp [h0]
      _ = (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) := by
            simpa using (deriv_convolution_left_eq (κ := deriv κ) (f := f) hκ1_comp hκ1_smooth1 hf)
  ext x
  have h1x :
      deriv (deriv (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f)) x =
        (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) x := by
    simpa using congrArg (fun g => g x) h1
  have : (deriv^[2] (mollify k f)) x =
      (deriv (deriv κ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f) x := by
    simpa [mollify, κ, Function.iterate_succ_apply] using h1x
  simpa [iteratedDeriv_eq_iterate, κ] using this

lemma abs_mollify_le_one_of_abs_le_one (k : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∀ x, |mollify k f x| ≤ 1 := by
  classical
  intro x
  have : (volume : Measure ℝ).IsAddHaarMeasure := by infer_instance
  have : IsLocallyFiniteMeasure (volume : Measure ℝ) := by infer_instance
  have : (volume : Measure ℝ).IsOpenPosMeasure := by infer_instance
  have hκ_nonneg : ∀ t, 0 ≤ mollifierKernel k t := by
    simpa [mollifierKernel] using
      (mollifierBump k).nonneg_normed (μ := (volume : Measure ℝ))
  have hκ_one : (∫ t : ℝ, mollifierKernel k t ∂(volume : Measure ℝ)) = 1 := by
    simpa [mollifierKernel] using
      (mollifierBump k).integral_normed (μ := (volume : Measure ℝ))
  -- Unfold convolution and bound by `∫ κ * 1 = 1`.
  have hrepr :
      mollify k f x =
        ∫ t : ℝ, mollifierKernel k t * f (x - t) ∂(volume : Measure ℝ) := by
    simp [mollify, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have habs :
      |∫ t : ℝ, mollifierKernel k t * f (x - t) ∂(volume : Measure ℝ)|
        ≤ ∫ t : ℝ, |mollifierKernel k t * f (x - t)| ∂(volume : Measure ℝ) := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => mollifierKernel k t * f (x - t))
  have hpoint : ∀ t, |mollifierKernel k t * f (x - t)| ≤ mollifierKernel k t := by
    intro t
    have hf1 : |f (x - t)| ≤ 1 := hf_bdd (x - t)
    have hκt : 0 ≤ mollifierKernel k t := hκ_nonneg t
    calc
      |mollifierKernel k t * f (x - t)|
          = mollifierKernel k t * |f (x - t)| := by
              simp [abs_mul, hκt, abs_of_nonneg]
      _ ≤ mollifierKernel k t * 1 := by
            gcongr
      _ = mollifierKernel k t := by ring
  have hmono :
      (∫ t : ℝ, |mollifierKernel k t * f (x - t)| ∂(volume : Measure ℝ))
        ≤ ∫ t : ℝ, mollifierKernel k t ∂(volume : Measure ℝ) := by
    -- The kernel is integrable: it is continuous with compact support.
    have hκ_int : Integrable (mollifierKernel k) (volume : Measure ℝ) := by
      have hcont : Continuous (mollifierKernel k) := (mollifierKernel_contDiff k (n := (1 : ℕ∞))).continuous
      exact hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ))
        (mollifierKernel_hasCompactSupport k)
    have hL_int :
        Integrable (fun t : ℝ => |mollifierKernel k t * f (x - t)|) (volume : Measure ℝ) := by
      have hmeas :
          AEStronglyMeasurable (fun t : ℝ => |mollifierKernel k t * f (x - t)|)
            (volume : Measure ℝ) := by
        have hmeasκ : AEStronglyMeasurable (mollifierKernel k) (volume : Measure ℝ) :=
          ((mollifierKernel_contDiff k (n := (1 : ℕ∞))).continuous.measurable.aestronglyMeasurable)
        have hf_meas : Measurable f := hf_cont.measurable
        have hshift : Measurable fun t : ℝ => x - t := by fun_prop
        have hf_shift : AEStronglyMeasurable (fun t : ℝ => f (x - t)) (volume : Measure ℝ) :=
          (hf_meas.comp hshift).aestronglyMeasurable
        have hmul :
            AEStronglyMeasurable (fun t : ℝ => mollifierKernel k t * f (x - t))
              (volume : Measure ℝ) :=
          MeasureTheory.AEStronglyMeasurable.mul hmeasκ hf_shift
        simpa [Real.norm_eq_abs] using hmul.norm
      have hdom :
          ∀ᵐ t ∂(volume : Measure ℝ),
            ‖(fun t : ℝ => |mollifierKernel k t * f (x - t)|) t‖ ≤ mollifierKernel k t := by
        refine Filter.Eventually.of_forall ?_
        intro t
        simpa [Real.norm_eq_abs] using hpoint t
      exact (hκ_int.mono' hmeas hdom)
    refine MeasureTheory.integral_mono (μ := (volume : Measure ℝ)) hL_int hκ_int ?_
    intro t
    exact hpoint t
  have :
      |mollify k f x| ≤ 1 := by
    calc
      |mollify k f x|
          = |∫ t : ℝ, mollifierKernel k t * f (x - t) ∂(volume : Measure ℝ)| := by
              simp [hrepr]
      _ ≤ ∫ t : ℝ, |mollifierKernel k t * f (x - t)| ∂(volume : Measure ℝ) := habs
      _ ≤ ∫ t : ℝ, mollifierKernel k t ∂(volume : Measure ℝ) := hmono
      _ = 1 := hκ_one
  exact this

lemma abs_deriv_mollify_le (k : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∀ x, |deriv (mollify k f) x|
      ≤ ∫ t, |deriv (mollifierKernel k) t| ∂(volume : Measure ℝ) := by
  classical
  intro x
  let μ : Measure ℝ := (volume : Measure ℝ)
  have hf_loc : LocallyIntegrable f μ := hf_cont.locallyIntegrable (μ := μ)
  have hEq : deriv (mollify k f) =
      (deriv (mollifierKernel k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
    simpa [μ] using deriv_mollify_eq_convolution_deriv_kernel (k := k) (f := f) hf_loc
  have hEqx : deriv (mollify k f) x =
      ∫ t, deriv (mollifierKernel k) t * f (x - t) ∂μ := by
    have := congrArg (fun g => g x) hEq
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using this
  have habs :
      |∫ t, deriv (mollifierKernel k) t * f (x - t) ∂μ|
        ≤ ∫ t, |deriv (mollifierKernel k) t * f (x - t)| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := μ)
      (f := fun t : ℝ => deriv (mollifierKernel k) t * f (x - t))
  have hpoint : ∀ t, |deriv (mollifierKernel k) t * f (x - t)| ≤ |deriv (mollifierKernel k) t| := by
    intro t
    have hf1 : |f (x - t)| ≤ 1 := hf_bdd (x - t)
    calc
      |deriv (mollifierKernel k) t * f (x - t)|
          = |deriv (mollifierKernel k) t| * |f (x - t)| := by simp [abs_mul]
      _ ≤ |deriv (mollifierKernel k) t| * 1 := by gcongr
      _ = |deriv (mollifierKernel k) t| := by ring
  have hmono :
      (∫ t, |deriv (mollifierKernel k) t * f (x - t)| ∂μ)
        ≤ ∫ t, |deriv (mollifierKernel k) t| ∂μ := by
    have hκ_int : Integrable (fun t : ℝ => |deriv (mollifierKernel k) t|) μ := by
      have hκ_comp : HasCompactSupport (deriv (mollifierKernel k)) :=
        (mollifierKernel_hasCompactSupport k).deriv
      have hκ_cd : ContDiff ℝ 1 (mollifierKernel k) := by
        simpa using (mollifierKernel_contDiff k (n := (1 : ℕ∞)))
      have hcont : Continuous fun t : ℝ => |deriv (mollifierKernel k) t| := by
        exact (hκ_cd.continuous_deriv (by norm_num)).abs
      exact hcont.integrable_of_hasCompactSupport (μ := μ) hκ_comp.abs
    have hL_int :
        Integrable (fun t : ℝ => |deriv (mollifierKernel k) t * f (x - t)|) μ := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => |deriv (mollifierKernel k) t * f (x - t)|) μ := by
        have hmeasκ : AEStronglyMeasurable (fun t : ℝ => deriv (mollifierKernel k) t) μ := by
          have hκ_cd : ContDiff ℝ 1 (mollifierKernel k) := by
            simpa using (mollifierKernel_contDiff k (n := (1 : ℕ∞)))
          exact (hκ_cd.continuous_deriv (by norm_num)).measurable.aestronglyMeasurable
        have hf_meas : Measurable f := hf_cont.measurable
        have hshift : Measurable fun t : ℝ => x - t := by fun_prop
        have hf_shift : AEStronglyMeasurable (fun t : ℝ => f (x - t)) μ :=
          (hf_meas.comp hshift).aestronglyMeasurable
        have hmul :
            AEStronglyMeasurable (fun t : ℝ => deriv (mollifierKernel k) t * f (x - t)) μ :=
          MeasureTheory.AEStronglyMeasurable.mul hmeasκ hf_shift
        simpa [Real.norm_eq_abs] using hmul.norm
      have hdom :
          ∀ᵐ t ∂μ, ‖(fun t : ℝ => |deriv (mollifierKernel k) t * f (x - t)|) t‖ ≤ |deriv (mollifierKernel k) t| := by
        refine Filter.Eventually.of_forall ?_
        intro t
        simpa [Real.norm_eq_abs] using hpoint t
      exact (hκ_int.mono' hmeas hdom)
    refine MeasureTheory.integral_mono (μ := μ) hL_int hκ_int ?_
    intro t
    exact hpoint t
  calc
    |deriv (mollify k f) x|
        = |∫ t, deriv (mollifierKernel k) t * f (x - t) ∂μ| := by simp [hEqx]
    _ ≤ ∫ t, |deriv (mollifierKernel k) t * f (x - t)| ∂μ := habs
    _ ≤ ∫ t, |deriv (mollifierKernel k) t| ∂μ := hmono

lemma abs_iteratedDeriv_two_mollify_le (k : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∀ x, |iteratedDeriv 2 (mollify k f) x|
      ≤ ∫ t, |iteratedDeriv 2 (mollifierKernel k) t| ∂(volume : Measure ℝ) := by
  classical
  intro x
  let μ : Measure ℝ := (volume : Measure ℝ)
  have hf_loc : LocallyIntegrable f μ := hf_cont.locallyIntegrable (μ := μ)
  have hEq :=
    congrArg (fun h => h x)
      (iteratedDeriv_two_mollify_eq_convolution_iteratedDeriv_two_kernel (k := k) (f := f) hf_loc)
  have hEq' :
      iteratedDeriv 2 (mollify k f) x =
        ∫ t, (iteratedDeriv 2 (mollifierKernel k) t) * f (x - t) ∂μ := by
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      mollify, mollifierKernel] using hEq
  have habs :
      |∫ t, (iteratedDeriv 2 (mollifierKernel k) t) * f (x - t) ∂μ|
        ≤ ∫ t, |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := μ)
      (f := fun t : ℝ => (iteratedDeriv 2 (mollifierKernel k) t) * f (x - t))
  have hpoint :
      ∀ t : ℝ, |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)|
        ≤ |iteratedDeriv 2 (mollifierKernel k) t| := by
    intro t
    have : |f (x - t)| ≤ 1 := hf_bdd (x - t)
    calc
      |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)|
          = |iteratedDeriv 2 (mollifierKernel k) t| * |f (x - t)| := by simp [abs_mul]
      _ ≤ |iteratedDeriv 2 (mollifierKernel k) t| * 1 := by gcongr
      _ = |iteratedDeriv 2 (mollifierKernel k) t| := by ring
  -- Same domination argument as in the `m = 3` lemma.
  have hκ2_int :
      Integrable (fun t : ℝ => |iteratedDeriv 2 (mollifierKernel k) t|) μ := by
    have hcd : ContDiff ℝ 2 (mollifierKernel k) := by
      simpa using (mollifierKernel_contDiff k (n := (2 : ℕ∞)))
    have hcont : Continuous fun t : ℝ => |iteratedDeriv 2 (mollifierKernel k) t| := by
      exact (hcd.continuous_iteratedDeriv 2 (by norm_num)).abs
    have hcomp2 : HasCompactSupport (deriv^[2] (mollifierKernel k)) := by
      simpa [Function.iterate_succ_apply] using (mollifierKernel_hasCompactSupport k).deriv.deriv
    have hcomp : HasCompactSupport (iteratedDeriv 2 (mollifierKernel k)) := by
      simpa [iteratedDeriv_eq_iterate] using hcomp2
    exact hcont.integrable_of_hasCompactSupport (μ := μ) hcomp.abs
  have hL_int :
      Integrable (fun t : ℝ => |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)|) μ := by
    have hmeas :
        AEStronglyMeasurable (fun t : ℝ => |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)|) μ := by
      have hmeas2 : AEStronglyMeasurable (iteratedDeriv 2 (mollifierKernel k)) μ := by
        have hcd : ContDiff ℝ 2 (mollifierKernel k) := by
          simpa using (mollifierKernel_contDiff k (n := (2 : ℕ∞)))
        exact (hcd.continuous_iteratedDeriv 2 (by norm_num)).measurable.aestronglyMeasurable
      have hf_meas : Measurable f := hf_cont.measurable
      have hshift : Measurable fun t : ℝ => x - t := by fun_prop
      have hf_shift : AEStronglyMeasurable (fun t : ℝ => f (x - t)) μ :=
        (hf_meas.comp hshift).aestronglyMeasurable
      have hmul :
          AEStronglyMeasurable (fun t : ℝ => (iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)) μ :=
        MeasureTheory.AEStronglyMeasurable.mul hmeas2 hf_shift
      simpa [Real.norm_eq_abs] using hmul.norm
    have hdom :
        ∀ᵐ t ∂μ, ‖(fun t : ℝ => |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)|) t‖
          ≤ |iteratedDeriv 2 (mollifierKernel k) t| := by
      refine Filter.Eventually.of_forall ?_
      intro t
      simpa [Real.norm_eq_abs] using hpoint t
    exact (hκ2_int.mono' hmeas hdom)
  have hmono :
      (∫ t, |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)| ∂μ)
        ≤ ∫ t, |iteratedDeriv 2 (mollifierKernel k) t| ∂μ := by
    refine MeasureTheory.integral_mono (μ := μ) hL_int hκ2_int ?_
    intro t
    exact hpoint t
  calc
    |iteratedDeriv 2 (mollify k f) x|
        = |∫ t, (iteratedDeriv 2 (mollifierKernel k) t) * f (x - t) ∂μ| := by simp [hEq']
    _ ≤ ∫ t, |(iteratedDeriv 2 (mollifierKernel k) t) * f (x - t)| ∂μ := habs
    _ ≤ ∫ t, |iteratedDeriv 2 (mollifierKernel k) t| ∂μ := hmono

/-- For continuous `f` with `|f| ≤ 1`, the third derivative of `mollify k f` is bounded by the `L¹`
norm of the third derivative of the kernel. -/
lemma abs_iteratedDeriv_three_mollify_le (k : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∀ x, |iteratedDeriv 3 (mollify k f) x|
      ≤ ∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂(volume : Measure ℝ) := by
  classical
  intro x
  let μ : Measure ℝ := (volume : Measure ℝ)
  have hf_loc : LocallyIntegrable f μ := hf_cont.locallyIntegrable (μ := μ)
  -- Expand the third derivative as a convolution and bound pointwise using `|f| ≤ 1`.
  have hEq :=
    congrArg (fun h => h x)
      (iteratedDeriv_three_mollify_eq_convolution_iteratedDeriv_three_kernel (k := k) (f := f) hf_loc)
  have hEq' :
      iteratedDeriv 3 (mollify k f) x =
        ∫ t, (iteratedDeriv 3 (mollifierKernel k) t) * f (x - t) ∂μ := by
    simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      mollify, mollifierKernel] using hEq
  -- `|∫| ≤ ∫ | |`, then dominate `|f (x-t)|` by `1`.
  have habs :
      |∫ t, (iteratedDeriv 3 (mollifierKernel k) t) * f (x - t) ∂μ|
        ≤ ∫ t, |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)| ∂μ := by
    exact MeasureTheory.abs_integral_le_integral_abs (μ := μ)
      (f := fun t : ℝ => (iteratedDeriv 3 (mollifierKernel k) t) * f (x - t))
  have hpoint :
      ∀ t : ℝ, |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)|
        ≤ |iteratedDeriv 3 (mollifierKernel k) t| := by
    intro t
    have : |f (x - t)| ≤ 1 := hf_bdd (x - t)
    calc
      |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)|
          = |iteratedDeriv 3 (mollifierKernel k) t| * |f (x - t)| := by
              simp [abs_mul]
      _ ≤ |iteratedDeriv 3 (mollifierKernel k) t| * 1 := by
            gcongr
      _ = |iteratedDeriv 3 (mollifierKernel k) t| := by ring
  have hmono :
      (∫ t, |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)| ∂μ)
        ≤ ∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂μ := by
    have hκ3_int :
        Integrable (fun t : ℝ => |iteratedDeriv 3 (mollifierKernel k) t|) μ := by
      have hcd : ContDiff ℝ 3 (mollifierKernel k) := by
        simpa using (mollifierKernel_contDiff k (n := (3 : ℕ∞)))
      have hcont : Continuous fun t : ℝ => |iteratedDeriv 3 (mollifierKernel k) t| := by
        exact (hcd.continuous_iteratedDeriv 3 (by norm_num)).abs
      have hcomp3 : HasCompactSupport (deriv^[3] (mollifierKernel k)) := by
        simpa [Function.iterate_succ_apply] using
          ((mollifierKernel_hasCompactSupport k).deriv.deriv.deriv)
      have hcomp : HasCompactSupport (iteratedDeriv 3 (mollifierKernel k)) := by
        simpa [iteratedDeriv_eq_iterate] using hcomp3
      have hcomp_abs : HasCompactSupport fun t : ℝ => |iteratedDeriv 3 (mollifierKernel k) t| :=
        hcomp.abs
      exact hcont.integrable_of_hasCompactSupport (μ := μ) hcomp_abs
    have hL_int :
        Integrable (fun t : ℝ => |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)|) μ := by
      have hmeas :
          AEStronglyMeasurable (fun t : ℝ => |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)|) μ := by
        have hmeas1 : AEStronglyMeasurable (iteratedDeriv 3 (mollifierKernel k)) μ := by
          have hcd : ContDiff ℝ 3 (mollifierKernel k) := by
            simpa using (mollifierKernel_contDiff k (n := (3 : ℕ∞)))
          exact (hcd.continuous_iteratedDeriv 3 (by norm_num)).measurable.aestronglyMeasurable
        have hf_meas : Measurable f := hf_cont.measurable
        have hshift : Measurable fun t : ℝ => x - t := by fun_prop
        have hf_shift : AEStronglyMeasurable (fun t : ℝ => f (x - t)) μ :=
          (hf_meas.comp hshift).aestronglyMeasurable
        have hmul :
            AEStronglyMeasurable (fun t : ℝ => (iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)) μ :=
          MeasureTheory.AEStronglyMeasurable.mul hmeas1 hf_shift
        simpa [Real.norm_eq_abs] using hmul.norm
      have hdom :
          ∀ᵐ t ∂μ, ‖(fun t : ℝ => |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)|) t‖
            ≤ |iteratedDeriv 3 (mollifierKernel k) t| := by
        refine Filter.Eventually.of_forall ?_
        intro t
        simpa [Real.norm_eq_abs] using hpoint t
      exact (hκ3_int.mono' hmeas hdom)
    refine MeasureTheory.integral_mono (μ := μ) hL_int hκ3_int ?_
    intro t
    exact hpoint t
  calc
    |iteratedDeriv 3 (mollify k f) x|
        = |∫ t, (iteratedDeriv 3 (mollifierKernel k) t) * f (x - t) ∂μ| := by
            simp [hEq']
    _ ≤ ∫ t, |(iteratedDeriv 3 (mollifierKernel k) t) * f (x - t)| ∂μ := habs
    _ ≤ ∫ t, |iteratedDeriv 3 (mollifierKernel k) t| ∂μ := hmono

end LipschitzSmoothApprox1D

end

end Invariance.FKMW
