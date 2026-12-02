import Gaussian.RobustBorell.Lipschitz.ExpSq
import Gaussian.RobustBorell.Lipschitz.ConcentrationEuc
import Gaussian.Integrability.ExpAbs

/-!
# Exp-square moments of Lipschitz functions in the Euclidean metric

This file proves Lemma 4.4 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, for
the Euclidean metric on `GaussianSpaceEuc n` (the metric of the paper), as used in Section 6: if `v`
is `L`-Lipschitz with median `M` and `0 ≤ λ`, `λ L² < 1`, then
`E exp(λ v²/2) ≤ 2/√(1 - λL²) · exp(λM²/(2(1 - λL²)))`
(`lipschitz_exp_sq_moment_bound_gaussianMeasureEuc`), and `exp(λ v²/2)` is integrable.

The subgaussian lemmas of `Gaussian.RobustBorell.Lipschitz.ExpSq`
(`LipschitzExpSq.subgaussian_exp_sq_moment_with_median`) are metric-free; the two Euclidean inputs
are Gaussian concentration in the Euclidean metric
(`gaussian_concentration_lipschitz_median_zero_euc`) and integrability of `exp(c * ‖x‖)` under
`gaussianMeasureEuc n`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Classical Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace DerivativeLowerBound

namespace LipschitzExpSqEuc

variable {n : ℕ}

private lemma norm_toLp_le_sum_abs (y : Fin n → ℝ) :
    ‖WithLp.toLp (p := 2) y‖ ≤ ∑ i : Fin n, |y i| := by
  classical
  -- `‖toLp y‖` is the Euclidean/L2 norm. Use `sqrt(sum sq) ≤ sum abs`.
  by_cases hn : n = 0
  · subst hn
    have hy : y = ![] := Subsingleton.elim y ![]
    subst hy
    simp
  · have hnonneg : 0 ≤ ∑ i : Fin n, |y i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hsum_sq_nonneg : 0 ≤ ∑ i : Fin n, (y i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq :
        ‖WithLp.toLp (p := 2) y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      have hnorm :
          ‖WithLp.toLp (p := 2) y‖ =
            Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
        simp [EuclideanSpace.norm_eq]
      calc
        ‖WithLp.toLp (p := 2) y‖ ^ 2
            = (Real.sqrt (∑ i : Fin n, (y i) ^ 2)) ^ 2 := by simp [hnorm]
        _ = ∑ i : Fin n, (y i) ^ 2 := by
            simpa [pow_two] using (Real.sq_sqrt hsum_sq_nonneg)
    -- Use `∑ |y i|^2 ≤ (∑ |y i|)^2`.
    have hcs :
        (∑ i : Fin n, (y i) ^ 2) ≤ (∑ i : Fin n, |y i|) ^ 2 := by
      have :
          ∑ i : Fin n, |y i| ^ 2 ≤ (∑ i : Fin n, |y i|) ^ 2 := by
        simpa using
          (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n => |y i|)
            (fun _ _ => abs_nonneg _))
      simpa [sq_abs] using this
    have hsq' :
        ‖WithLp.toLp (p := 2) y‖ ^ 2 ≤ (∑ i : Fin n, |y i|) ^ 2 := by
      simpa [hsq] using hcs
    have := Real.sqrt_le_sqrt hsq'
    -- `sqrt(‖x‖^2) = ‖x‖` and `sqrt((∑|y|)^2) = ∑|y|` as the RHS is nonnegative.
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg] using this

/-- `exp(c * ‖x‖)` is integrable under the standard Euclidean Gaussian measure. -/
lemma integrable_exp_mul_norm_gaussianMeasureEuc (c : ℝ) :
    Integrable (fun x : GaussianSpaceEuc n => Real.exp (c * ‖x‖)) (gaussianMeasureEuc n) := by
  classical
  have : IsProbabilityMeasure (gaussianMeasureEuc n) := by
    simp [gaussianMeasureEuc, gaussianPiEuclidean]
    infer_instance
  have : IsFiniteMeasure (gaussianMeasureEuc n) := by infer_instance
  -- If `c ≤ 0`, then `exp(c * ‖x‖) ≤ 1` and we're done.
  by_cases hc : c ≤ 0
  · have hbound : ∀ x : GaussianSpaceEuc n, Real.exp (c * ‖x‖) ≤ 1 := by
      intro x
      have : c * ‖x‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)
      simpa using (Real.exp_le_one_iff.2 this)
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    have hx := hbound x
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hx
  have hcpos : 0 < c := lt_of_not_ge hc
  -- Reduce to the coordinate model via `toLp`.
  let γn : Measure (Fin n → ℝ) := coordinateGaussian n
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  have hμ : gaussianMeasureEuc n = γn.map e := gaussianMeasureEuc_eq_map n
  -- `Integrable g (γn.map e) ↔ Integrable (g ∘ e) γn`.
  rw [hμ, MeasureTheory.integrable_map_equiv e]
  -- Bound `‖e y‖` by `∑ |y i|`.
  have hdom :
      (fun y : Fin n → ℝ => Real.exp (c * ‖e y‖)) ≤
        (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |y i|)) := by
    intro y
    have h1 : ‖e y‖ ≤ ∑ i : Fin n, |y i| := by
      -- `e` is `toLp`, so this is `norm_toLp_le_sum_abs`.
      simpa [e, euclideanToCoord] using (norm_toLp_le_sum_abs (n := n) y)
    have hexp :
        Real.exp (c * ‖e y‖) ≤ Real.exp (c * (∑ i : Fin n, |y i|)) := by
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hcpos.le)
    -- Rewrite `exp(c * sum)` as `∏ exp(c*|y i|)`.
    have hprod :
        Real.exp (c * (∑ i : Fin n, |y i|)) = ∏ i : Fin n, Real.exp (c * |y i|) := by
      -- `c * ∑ |y i| = ∑ (c * |y i|)`.
      simp only [Finset.mul_sum, Real.exp_sum]
    simpa [hprod] using hexp
  -- The RHS is integrable by product structure.
  have hprod_int :
      Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |y i|)) γn := by
    have hcoord :
        ∀ i : Fin n, Integrable (fun z : ℝ => Real.exp (c * |z|)) (ProbabilityTheory.gaussianReal 0 1) := by
      intro _i
      simpa using integrable_exp_mul_abs_gaussianReal c
    -- `γn` is a `pi` of coordinate Gaussians.
    simpa [γn, coordinateGaussian] using
      (MeasureTheory.Integrable.fintype_prod (ι := Fin n)
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        (f := fun _i => fun z : ℝ => Real.exp (c * |z|)) hcoord)
  have : Integrable (fun y : Fin n → ℝ => Real.exp (c * ‖e y‖)) γn := by
    refine MeasureTheory.Integrable.mono' (μ := γn)
      (f := fun y : Fin n → ℝ => Real.exp (c * ‖e y‖))
      (g := fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |y i|))
      hprod_int (by fun_prop) ?_
    refine ae_of_all _ (fun y => ?_)
    have hy := hdom y
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hy
  exact this

/-- If `g` is `L`-Lipschitz on `GaussianSpaceEuc n`, then `exp(t * g x)` is integrable under the
standard Gaussian for every `t`. -/
lemma integrable_exp_mul_of_lipschitz_gaussianMeasureEuc
    (g : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg_lip : LipschitzWith ⟨L, hL⟩ g) (t : ℝ) :
    Integrable (fun x => Real.exp (t * g x)) (gaussianMeasureEuc n) := by
  classical
  have : IsProbabilityMeasure (gaussianMeasureEuc n) := by
    simp [gaussianMeasureEuc, gaussianPiEuclidean]
    infer_instance
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : IsFiniteMeasure μ := by infer_instance
  -- Growth bound: `|g x| ≤ |g 0| + L * ‖x‖`.
  have hgrowth : ∀ x, |g x| ≤ |g 0| + L * ‖x‖ := by
    intro x
    have hsub : |g x - g 0| ≤ L * dist x (0 : GaussianSpaceEuc n) :=
      hg_lip.norm_sub_le x 0
    have habs : |g x| ≤ |g x - g 0| + |g 0| := by
      have hx : (g x - g 0) + g 0 = g x := by ring
      simpa [Real.norm_eq_abs, hx] using (norm_add_le (g x - g 0) (g 0))
    have hdist : dist x (0 : GaussianSpaceEuc n) = ‖x‖ := by simp [dist_eq_norm]
    calc
      |g x| ≤ |g x - g 0| + |g 0| := habs
      _ ≤ L * dist x 0 + |g 0| := by linarith [hsub]
      _ = |g 0| + L * ‖x‖ := by simp [hdist, add_comm]
  -- Dominate `exp(t*g)` by `exp(|t|*|g|)` and then by `exp(const) * exp(|t|*L*‖x‖)`.
  set c : ℝ := |t| * L with hc_def
  have hdom :
      ∀ x, Real.exp (t * g x) ≤ Real.exp (|t| * |g 0|) * Real.exp (c * ‖x‖) := by
    intro x
    have ht : t * g x ≤ |t| * |g x| := by
      calc
        t * g x ≤ |t * g x| := le_abs_self _
        _ = |t| * |g x| := by simp only [abs_mul]
    have hx : |g x| ≤ |g 0| + L * ‖x‖ := hgrowth x
    have hx' : |t| * |g x| ≤ |t| * |g 0| + |t| * (L * ‖x‖) := by
      have := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
      simpa [mul_add, mul_assoc, add_assoc] using this
    have hle :
        t * g x ≤ |t| * |g 0| + c * ‖x‖ := by
      -- `|t|*(L*‖x‖) = c*‖x‖`.
      have : |t| * (L * ‖x‖) = c * ‖x‖ := by simp only [mul_left_comm, mul_comm, mul_assoc, c]
      linarith [ht, hx', this]
    have hexp := Real.exp_le_exp.2 hle
    -- `exp(a+b) = exp(a)*exp(b)`
    simpa [Real.exp_add, mul_assoc, mul_left_comm, mul_comm] using hexp
  have hconst : Integrable (fun _ : GaussianSpaceEuc n => Real.exp (|t| * |g 0|)) μ :=
    integrable_const _
  have hnorm : Integrable (fun x : GaussianSpaceEuc n => Real.exp (c * ‖x‖)) μ :=
    integrable_exp_mul_norm_gaussianMeasureEuc (n := n) c
  -- Conclude by domination.
  have hmul :
      Integrable (fun x : GaussianSpaceEuc n =>
        Real.exp (|t| * |g 0|) * Real.exp (c * ‖x‖)) μ := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hnorm.const_mul (Real.exp (|t| * |g 0|)))
  refine MeasureTheory.Integrable.mono' (μ := μ)
    (f := fun x : GaussianSpaceEuc n => Real.exp (t * g x))
    (g := fun x : GaussianSpaceEuc n => Real.exp (|t| * |g 0|) * Real.exp (c * ‖x‖))
    hmul ?_ ?_
  · have hg_meas : Measurable g := hg_lip.continuous.measurable
    have : Measurable (fun x : GaussianSpaceEuc n => Real.exp (t * g x)) := by
      fun_prop
    exact this.aestronglyMeasurable
  refine ae_of_all _ (fun x => ?_)
  have hx := hdom x
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hx

/-- Lemma 4.4 of Mossel–Neeman in the Euclidean metric: if `v` is measurable and `L`-Lipschitz on
`GaussianSpaceEuc n` with median `M`, and `0 ≤ λ` with `λ L² < 1`, then
`E[exp(λ v²/2)] ≤ (2/√(1 - λL²)) * exp(λM²/(2(1 - λL²)))`. -/
theorem lipschitz_exp_sq_moment_bound_gaussianMeasureEuc
    (v : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    (∫ x, Real.exp (lambda * (v x) ^ 2 / 2) ∂(gaussianMeasureEuc n)) ≤
      (2 / Real.sqrt (1 - lambda * L ^ 2)) *
        Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
  classical
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : IsProbabilityMeasure μ := by
    -- `gaussianMeasureEuc n` is a pushforward of the product Gaussian on `Fin n → ℝ`.
    have : IsProbabilityMeasure (coordinateGaussian n) := by
      simpa [coordinateGaussian] using
        (MeasureTheory.Measure.pi.instIsProbabilityMeasure
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
    have hmap : IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)) := by
      infer_instance
    simpa [μ, gaussianMeasureEuc_eq_map] using hmap
  have : IsFiniteMeasure μ := by infer_instance
  -- Center at the median `M`.
  let g : GaussianSpaceEuc n → ℝ := fun x => v x - M
  have hg_meas : Measurable g := hv_meas.sub measurable_const
  have hg_lip : LipschitzWith ⟨L, hL.le⟩ g := by
    exact fun x y => by
      simpa [g] using hv_lip x y
  have hg_med : (1 / 2 : ENNReal) ≤ μ {x | g x ≤ 0} := by
    simpa [g, sub_le_iff_le_add, add_zero] using h_median_le
  have hg_med_neg : (1 / 2 : ENNReal) ≤ μ {x | (-g x) ≤ 0} := by
    simpa [g] using h_median_ge

  have h_tail : ∀ s : ℝ, 0 < s → μ {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero_euc (n := n) g L hL hg_meas hg_lip hg_med s hs
  have h_tail_neg :
      ∀ s : ℝ, 0 < s → μ {x | -g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero_euc (n := n) (fun x => -g x) L hL
        (hg_meas.neg) (hg_lip.neg) hg_med_neg s hs
  have hg_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * g x)) μ := by
    intro t
    exact integrable_exp_mul_of_lipschitz_gaussianMeasureEuc (n := n) g L hL.le hg_lip t

  have hpair :=
    LipschitzExpSq.subgaussian_exp_sq_moment_with_median μ g L hL M hg_meas h_tail h_tail_neg hg_int
      lambda hlambda0 hlambda
  -- `g + M = v`.
  simpa [g, μ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpair.2

/-- Under the hypotheses of `lipschitz_exp_sq_moment_bound_gaussianMeasureEuc`, `exp(λ v²/2)` is
integrable under `gaussianMeasureEuc n`. -/
lemma lipschitz_exp_sq_integrable_gaussianMeasureEuc
    (v : GaussianSpaceEuc n → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (gaussianMeasureEuc n) {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    Integrable (fun x : GaussianSpaceEuc n => Real.exp (lambda * (v x) ^ 2 / 2))
      (gaussianMeasureEuc n) := by
  classical
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (coordinateGaussian n) := by
      simpa [coordinateGaussian] using
        (MeasureTheory.Measure.pi.instIsProbabilityMeasure
          (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
    have hmap : IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)) := by
      infer_instance
    simpa [μ, gaussianMeasureEuc_eq_map] using hmap
  have : IsFiniteMeasure μ := by infer_instance
  let g : GaussianSpaceEuc n → ℝ := fun x => v x - M
  have hg_meas : Measurable g := hv_meas.sub measurable_const
  have hg_lip : LipschitzWith ⟨L, hL.le⟩ g := by
    exact fun x y => by
      simpa [g] using hv_lip x y
  have hg_med : (1 / 2 : ENNReal) ≤ μ {x | g x ≤ 0} := by
    simpa [g, sub_le_iff_le_add, add_zero] using h_median_le
  have hg_med_neg : (1 / 2 : ENNReal) ≤ μ {x | (-g x) ≤ 0} := by
    simpa [g] using h_median_ge
  have h_tail : ∀ s : ℝ, 0 < s → μ {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero_euc (n := n) g L hL hg_meas hg_lip hg_med s hs
  have h_tail_neg :
      ∀ s : ℝ, 0 < s → μ {x | -g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero_euc (n := n) (fun x => -g x) L hL
        (hg_meas.neg) (hg_lip.neg) hg_med_neg s hs
  have hg_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * g x)) μ := by
    intro t
    exact integrable_exp_mul_of_lipschitz_gaussianMeasureEuc (n := n) g L hL.le hg_lip t
  have hpair :=
    LipschitzExpSq.subgaussian_exp_sq_moment_with_median μ g L hL M hg_meas h_tail h_tail_neg hg_int
      lambda hlambda0 hlambda
  -- `g + M = v`.
  simpa [g, μ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpair.1

end LipschitzExpSqEuc

end DerivativeLowerBound

end

end Gaussian.RobustBorell
