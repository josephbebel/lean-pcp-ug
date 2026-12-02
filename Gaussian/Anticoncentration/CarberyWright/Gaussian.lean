import Gaussian.Anticoncentration.CarberyWright.LogConcave
import Gaussian.Measure.Basic

/-!
# The Gaussian second-moment/sublevel inequality from compactly supported log-concave weights

For a multilinear polynomial `q` of degree at most `d`,
`(E (q - x)²)^(1/2d) · γ{|q - x| ≤ ε} ≤ C d ε^(1/d)`
(`gaussian_secondMoment_smallBall_of_logconcave`). The proof applies
`logconcave_secondMoment_sublevel` to the weight `F = (Gaussian density) · 1_{closedBall 0 R}`,
which is log-concave with compact support, and lets `R → ∞`.
-/

namespace Gaussian
section
namespace CarberyWright
open Boolean

open _root_.MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Lebesgue density of `gaussianPi n`. -/
def gaussDens (n : ℕ) (z : Fin n → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (z i)

theorem gaussDens_nonneg (n : ℕ) (z : Fin n → ℝ) : 0 ≤ gaussDens n z :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem measurable_gaussDens (n : ℕ) : Measurable (gaussDens n) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

theorem integrable_gaussDens (n : ℕ) : Integrable (gaussDens n) volume :=
  Integrable.fintype_prod (f := fun _ : Fin n => gaussianPDFReal 0 1)
    (fun _ => integrable_gaussianPDFReal 0 1)

/-- `gaussianPi n` is Lebesgue measure with density `gaussDens n`. -/
theorem gaussianPi_eq_withDensity (n : ℕ) :
    gaussianPi n = volume.withDensity (fun z => ENNReal.ofReal (gaussDens n z)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDens n).restrict
      (Filter.Eventually.of_forall fun z => gaussDens_nonneg n z)]
  have h1 : ∫ z in Set.univ.pi s, gaussDens n z =
      ∏ i, ∫ x in s i, gaussianPDFReal 0 1 x := by
    rw [← integral_indicator hS]
    have h2 : (Set.univ.pi s).indicator (gaussDens n) =
        fun z => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i) := by
      ext z
      by_cases hz : z ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hz]
        unfold gaussDens
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hz i)]
      · rw [Set.indicator_of_notMem hz]
        obtain ⟨i, hi⟩ : ∃ i, z i ∉ s i := by
          by_contra h
          push Not at h
          exact hz (Set.mem_univ_pi.mpr h)
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])).symm
    rw [h2, integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator (gaussianPDFReal 0 1))]
    exact Finset.prod_congr rfl fun i _ => integral_indicator (hs i)
  rw [h1, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  exact Finset.prod_congr rfl fun i _ =>
    (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

/-- Integrals against `gaussianPi n` are Lebesgue integrals against `gaussDens n`. -/
theorem integral_gaussianPi_eq (n : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    ∫ z, φ z ∂(gaussianPi n) = ∫ z, gaussDens n z * φ z := by
  rw [gaussianPi_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussDens n).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (gaussDens_nonneg n z)]

/-- One-dimensional log-concavity of the Gaussian density. -/
theorem gaussianPDFReal_logconcave (x y s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    gaussianPDFReal 0 1 x ^ s * gaussianPDFReal 0 1 y ^ t ≤ gaussianPDFReal 0 1 (s * x + t * y) := by
  have hc : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have hf : ∀ u : ℝ, gaussianPDFReal 0 1 u = (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
    intro u; simp [gaussianPDFReal_def]
  rw [hf, hf, hf, Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have e1 : (√(2 * Real.pi))⁻¹ ^ s * (√(2 * Real.pi))⁻¹ ^ t = (√(2 * Real.pi))⁻¹ := by
    rw [← Real.rpow_add hc, hst, Real.rpow_one]
  calc (√(2 * Real.pi))⁻¹ ^ s * Real.exp (-(x ^ 2) / 2 * s) *
        ((√(2 * Real.pi))⁻¹ ^ t * Real.exp (-(y ^ 2) / 2 * t))
      = ((√(2 * Real.pi))⁻¹ ^ s * (√(2 * Real.pi))⁻¹ ^ t) *
          Real.exp (-(x ^ 2) / 2 * s + -(y ^ 2) / 2 * t) := by
        rw [Real.exp_add]; ring
    _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-((s * x + t * y) ^ 2) / 2) := by
        rw [e1]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
        have ht' : t = 1 - s := by linarith
        subst ht'
        nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) (sq_nonneg (x - y))]

theorem gaussDens_logconcave (n : ℕ) (x y : Fin n → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) :
    gaussDens n x ^ s * gaussDens n y ^ t ≤ gaussDens n (s • x + t • y) := by
  unfold gaussDens
  rw [← Real.finsetProd_rpow Finset.univ (fun i => gaussianPDFReal 0 1 (x i))
      (fun i _ => gaussianPDFReal_nonneg _ _ _) s,
    ← Real.finsetProd_rpow Finset.univ (fun i => gaussianPDFReal 0 1 (y i))
      (fun i _ => gaussianPDFReal_nonneg _ _ _) t, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · exact mul_nonneg (Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _)
      (Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _)
  · simpa using gaussianPDFReal_logconcave (x i) (y i) s t hs ht hst

/-- Truncated Gaussian density `g · 1_{closedBall 0 R}`. -/
def truncDens (n : ℕ) (R : ℝ) (z : Fin n → ℝ) : ℝ :=
  gaussDens n z * (Metric.closedBall (0 : Fin n → ℝ) R).indicator (fun _ => (1 : ℝ)) z

theorem truncDens_logconcave (n : ℕ) (R : ℝ) : IsLogConcaveFun (truncDens n R) := by
  refine ⟨fun z => mul_nonneg (gaussDens_nonneg n z) (Set.indicator_nonneg (fun _ _ => zero_le_one) _),
    fun x y s t hs ht hst => ?_⟩
  have hnn : 0 ≤ truncDens n R (s • x + t • y) :=
    mul_nonneg (gaussDens_nonneg n _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · by_cases hy : y ∈ Metric.closedBall (0 : Fin n → ℝ) R
    · have hm : s • x + t • y ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
        (convex_closedBall (0 : Fin n → ℝ) R) hx hy hs.le ht.le hst
      simp only [truncDens, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem hm, mul_one]
      exact gaussDens_logconcave n x y s t hs ht hst
    · simp only [truncDens, Set.indicator_of_notMem hy, mul_zero]
      rw [Real.zero_rpow ht.ne', mul_zero]; exact hnn
  · simp only [truncDens, Set.indicator_of_notMem hx, mul_zero]
    rw [Real.zero_rpow hs.ne', zero_mul]; exact hnn

theorem measurable_truncDens (n : ℕ) (R : ℝ) : Measurable (truncDens n R) :=
  (measurable_gaussDens n).mul
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)

theorem isBounded_support_truncDens (n : ℕ) (R : ℝ) :
    Bornology.IsBounded (Function.support (truncDens n R)) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun z hz => ?_
  by_contra h
  exact hz (by simp [truncDens, Set.indicator_of_notMem h])

theorem truncDens_mul_eq (n : ℕ) (R : ℝ) (φ : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    truncDens n R z * φ z =
      gaussDens n z * (Metric.closedBall (0 : Fin n → ℝ) R).indicator φ z := by
  by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · simp [truncDens, Set.indicator_of_mem hz]
  · simp [truncDens, Set.indicator_of_notMem hz]

theorem integral_truncDens_mul (n : ℕ) (R : ℝ) (φ : (Fin n → ℝ) → ℝ) :
    ∫ z, truncDens n R z * φ z = ∫ z in Metric.closedBall (0 : Fin n → ℝ) R, φ z ∂(gaussianPi n) := by
  simp_rw [truncDens_mul_eq]
  rw [← integral_gaussianPi_eq n ((Metric.closedBall (0 : Fin n → ℝ) R).indicator φ),
    integral_indicator Metric.isClosed_closedBall.measurableSet]

theorem setIntegral_indicator_one_eq {n : ℕ} (μ : Measure (Fin n → ℝ)) (E B : Set (Fin n → ℝ))
    (hE : MeasurableSet E) :
    ∫ z in B, E.indicator (fun _ => (1 : ℝ)) z ∂μ = μ.real (E ∩ B) := by
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.restrict_apply hE]

/-- The inequality restricted to the closed ball of radius `R`:
`(∫_{B_R} (q - x)² dγ)^(1/2d) · γ({|q - x| ≤ ε} ∩ B_R) ≤ C d ε^(1/d)`. -/
theorem gaussian_truncated_bound {n : ℕ} (q : MultilinearPoly n) (d : ℕ)
    (hd : 0 < d) (hq : q.hasDegreeAtMost d) (x ε : ℝ) (hε : 0 < ε) (R : ℝ)
    (hE : MeasurableSet {z : Fin n → ℝ | |q.eval z - x| ≤ ε}) :
    (∫ z in Metric.closedBall (0 : Fin n → ℝ) R, (q.eval z - x) ^ 2 ∂(gaussianPi n)) ^
          (1 / (2 * (d : ℝ))) *
        (gaussianPi n).real ({z : Fin n → ℝ | |q.eval z - x| ≤ ε} ∩
          Metric.closedBall (0 : Fin n → ℝ) R) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hbb := logconcave_secondMoment_sublevel (truncDens n R) (truncDens_logconcave n R)
    (measurable_truncDens n R) (isBounded_support_truncDens n R) q d hd hq x ε hε
  rw [integral_truncDens_mul, integral_truncDens_mul, setIntegral_indicator_one_eq _ _ _ hE] at hbb
  have h3 : ∫ z, truncDens n R z = (gaussianPi n).real (Metric.closedBall (0 : Fin n → ℝ) R) := by
    have := integral_truncDens_mul n R (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, setIntegral_const, smul_eq_mul, mul_one]
  rw [h3] at hbb
  have hα : 0 < 1 + 1 / (2 * (d : ℝ)) := by positivity
  have hC : 0 ≤ cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  refine hbb.trans ?_
  have h1 : (gaussianPi n).real (Metric.closedBall (0 : Fin n → ℝ) R) ^ (1 + 1 / (2 * (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one measureReal_nonneg measureReal_le_one hα.le
  calc _ ≤ cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 hC
    _ = _ := mul_one _

/-- Gaussian Carbery–Wright at `s = 2d`: for a multilinear polynomial `q` of degree at most `d`,
`(E (q - x)²)^(1/2d) · γ{|q - x| ≤ ε} ≤ C d ε^(1/d)` with `C = cwNeedleConst`. -/
theorem gaussian_secondMoment_smallBall_of_logconcave {n : ℕ} (q : MultilinearPoly n) (d : ℕ)
    (hd : 0 < d) (hq : q.hasDegreeAtMost d) (x ε : ℝ) (hε : 0 < ε) :
    (∫ z, (q.eval z - x) ^ 2 ∂(gaussianPi n)) ^ (1 / (2 * (d : ℝ))) *
        (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hαpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
  have hC : 0 ≤ cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  have hmeas : Measurable fun z : Fin n → ℝ => q.eval z - x := q.measurable_eval.sub_const x
  have hE : MeasurableSet {z : Fin n → ℝ | |q.eval z - x| ≤ ε} :=
    measurableSet_le hmeas.abs measurable_const
  by_cases hint : Integrable (fun z : Fin n → ℝ => (q.eval z - x) ^ 2) (gaussianPi n)
  swap
  · rw [integral_undef hint, Real.zero_rpow hαpos.ne', zero_mul]; exact hC
  set B : ℕ → Set (Fin n → ℝ) := fun k => Metric.closedBall (0 : Fin n → ℝ) (k : ℝ) with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => Metric.isClosed_closedBall.measurableSet
  have hBmono : Monotone B := fun j k hjk =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hjk)
  have hBU : ⋃ k, B k = Set.univ := Metric.iUnion_closedBall_nat _
  have ha : Filter.Tendsto
      (fun k : ℕ => ∫ z in B k, (q.eval z - x) ^ 2 ∂(gaussianPi n)) Filter.atTop
      (nhds (∫ z, (q.eval z - x) ^ 2 ∂(gaussianPi n))) := by
    have := tendsto_setIntegral_of_monotone (μ := gaussianPi n)
      (f := fun z : Fin n → ℝ => (q.eval z - x) ^ 2) hBm hBmono
      (by rw [hBU]; exact hint.integrableOn)
    rwa [hBU, setIntegral_univ] at this
  have hb : Filter.Tendsto
      (fun k : ℕ => (gaussianPi n).real ({z : Fin n → ℝ | |q.eval z - x| ≤ ε} ∩ B k))
      Filter.atTop (nhds ((gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε})) := by
    have hm : Monotone fun k => {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ∩ B k :=
      fun j k hjk => Set.inter_subset_inter_right _ (hBmono hjk)
    have := tendsto_measure_iUnion_atTop (μ := gaussianPi n) hm
    have hU : (⋃ k, {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ∩ B k) =
        {z : Fin n → ℝ | |q.eval z - x| ≤ ε} := by
      rw [← Set.inter_iUnion, hBU, Set.inter_univ]
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hlim := (ha.rpow_const (Or.inr hαpos.le)).mul hb
  exact le_of_tendsto' hlim fun k => gaussian_truncated_bound q d hd hq x ε hε k hE

end

end CarberyWright
end
end Gaussian
