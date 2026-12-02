import Gaussian.Anticoncentration.CarberyWright.ConvexBody
import Gaussian.Anticoncentration.CarberyWright.Lyapunov

/-!
# Carbery–Wright for the `L^q` norm, `q ≥ 2 d`

Theorem 8 (Section 6) of Carbery–Wright, *Distributional and `L^q` norm inequalities for
polynomials over convex bodies in `ℝⁿ`*, for log-concave measures, in the regime `q ≥ 2d`:
`(∫ |f - x|^(q/d))^(1/q) · μ{|f - x| ≤ ε} ≤ C q ε^(1/d)` with a universal `C`.

The proof needs no univariate analysis beyond the case `q = 2d`: for `q = 2kd` apply the `q = 2d`
inequality to the function `(f - x)^k`, of line-degree `k d`, at level `ε^k`; the sublevel set
`{|(f-x)^k| ≤ ε^k}` is `{|f - x| ≤ ε}` and `(ε^k)^(1/(kd)) = ε^(1/d)`. For general `q ≥ 2d` take
`k = ⌈q/2d⌉` and use the Lyapunov inequality (monotonicity of normalized `L^q` norms) on a
bounded-support weight, then remove the support hypothesis by truncation (`truncation_limit`).

The range `q < 2d` needs the univariate Proposition 2 at general `q`; it is treated in
`Gaussian.Anticoncentration.CarberyWright.AllQ`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Polynomial

noncomputable section

theorem LinePolyDeg.sub_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} {d : ℕ} (hf : LinePolyDeg f d)
    (x : ℝ) : LinePolyDeg (fun z => f z - x) d := by
  refine ⟨hf.1.sub continuous_const, fun a v => ?_⟩
  obtain ⟨P, hPd, hP⟩ := hf.2 a v
  refine ⟨P - C x, ?_, fun t => ?_⟩
  · rw [natDegree_sub_C]; exact hPd
  · simp [hP]

theorem LinePolyDeg.pow {n : ℕ} {f : (Fin n → ℝ) → ℝ} {d : ℕ} (hf : LinePolyDeg f d)
    (k : ℕ) : LinePolyDeg (fun z => f z ^ k) (k * d) := by
  refine ⟨hf.1.pow k, fun a v => ?_⟩
  obtain ⟨P, hPd, hP⟩ := hf.2 a v
  refine ⟨P ^ k, ?_, fun t => ?_⟩
  · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left k hPd)
  · simp [hP]


theorem abs_rpow_two_mul_nat (g : ℝ) (k : ℕ) :
    |g| ^ ((2 * k : ℕ) : ℝ) = (g ^ k - 0) ^ 2 := by
  rw [Real.rpow_natCast, sub_zero, ← sq_abs (g ^ k), abs_pow, ← pow_mul, mul_comm]

theorem abs_pow_le_iff {g ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k) :
    |g ^ k - 0| ≤ ε ^ k ↔ |g| ≤ ε := by
  rw [sub_zero, abs_pow]
  exact pow_le_pow_iff_left₀ (abs_nonneg _) hε hk.ne'

/-- **Carbery–Wright, `q = 2 k d`**: for an integrable log-concave density `F` and `k ≥ 1`,
`(∫ F |f - x|^(2k))^(1/2kd) · ∫_{|f - x| ≤ ε} F ≤ C k d ε^(1/d) (∫ F)^(1 + 1/2kd)`. -/
theorem logconcave_moment_sublevel_nat {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F) (hFint : Integrable F)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (k : ℕ) (hk : 0 < k) :
    (∫ z, F z * |f z - x| ^ ((2 * k * d : ℝ) / d)) ^ (1 / (2 * k * d : ℝ)) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * ((k : ℝ) * d) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * k * d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hf' := (hf.sub_const x).pow k
  have h := logconcave_secondMoment_sublevel_integrable F hF hFm hFint
    (fun z => (f z - x) ^ k) (k * d) (Nat.mul_pos hk hd) hf' 0 (ε ^ k) (pow_pos hε k)
  have e1 : (2 * k * d : ℝ) / d = ((2 * k : ℕ) : ℝ) := by
    push_cast; field_simp
  have e2 : (2 * ((k * d : ℕ) : ℝ)) = 2 * k * d := by push_cast; ring
  have e3 : ((ε ^ k) ^ (1 / (((k * d : ℕ) : ℝ)))) = ε ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    push_cast
    field_simp
  have eE : {z : Fin n → ℝ | |(f z - x) ^ k - 0| ≤ ε ^ k} = {z : Fin n → ℝ | |f z - x| ≤ ε} := by
    ext z
    exact abs_pow_le_iff hε.le hk
  rw [e2, e3, eE] at h
  simp only [e1, abs_rpow_two_mul_nat]
  simpa [mul_assoc] using h


theorem integrable_of_bdd_support {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F)
    (hFm : Measurable F) (hFb : Bornology.IsBounded (Function.support F)) : Integrable F := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · exact (integrable_zero _ _ _).congr (by filter_upwards [hnull] with z hz; simp [hz])
  · obtain ⟨D, hD⟩ := hFb.subset_closedBall (0 : Fin n → ℝ)
    refine (integrableOn_iff_integrable_of_support_subset hD).mp ?_
    refine Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne
      hFm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hF.1 z)]
    exact hM z

theorem integrable_mul_continuous_bdd_support {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hFint : Integrable F) (hFb : Bornology.IsBounded (Function.support F))
    {u : (Fin n → ℝ) → ℝ} (hu : Continuous u) : Integrable (fun z => F z * u z) := by
  obtain ⟨D, hD⟩ := hFb.subset_closedBall (0 : Fin n → ℝ)
  refine (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left F u).trans hD)).mp ?_
  exact hFint.integrableOn.mul_continuousOn hu.continuousOn (isCompact_closedBall _ _)

/-- **Carbery–Wright, real `q ≥ 2d`, bounded-support weights**: for a log-concave `F` with
bounded support,
`(∫ F |f - x|^(q/d))^(1/q) · ∫_{|f - x| ≤ ε} F ≤ C q ε^(1/d) (∫ F)^(1 + 1/q)`. -/
theorem logconcave_moment_sublevel_bdd {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (q : ℝ) (hq : 2 * (d : ℝ) ≤ q) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * q * ε ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := by linarith
  have hFint := integrable_of_bdd_support hF hFm hFb
  set k : ℕ := ⌈q / (2 * d)⌉₊ with hkdef
  have hk1 : 1 ≤ q / (2 * d) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hkq : q ≤ 2 * k * d := by
    have := Nat.le_ceil (q / (2 * d))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hkq2 : (k : ℝ) * d ≤ q := by
    have h1 : (k : ℝ) < q / (2 * d) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (k : ℝ) * (2 * d) < q + 2 * d := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mp (by linarith : (k : ℝ) - 1 < q / (2 * d))
      linarith
    linarith
  set q' : ℝ := 2 * k * d with hq'
  have hq'0 : 0 < q' := by have : (0 : ℝ) < k := by exact_mod_cast hkpos
                           positivity
  set I := ∫ z, F z
  set J := ∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z
  have hI0 : 0 ≤ I := integral_nonneg hF.1
  -- the integer-`k` inequality
  have hint := logconcave_moment_sublevel_nat F hF hFm hFint f d hd hf x ε hε k hkpos
  -- Lyapunov
  have hgc : Continuous fun z => |f z - x| := (hf.1.sub continuous_const).abs
  have hucont : Continuous fun z => |f z - x| ^ (q' / d) :=
    hgc.rpow_const (fun _ => Or.inr (by positivity))
  have hly := lyapunov_weighted (F := F) (u := fun z => |f z - x| ^ (q' / d)) hFm hF.1
    (hucont.measurable) (fun z => Real.rpow_nonneg (abs_nonneg _) _) hFint
    (integrable_mul_continuous_bdd_support hFint hFb hucont)
    (θ := q / q') (by positivity) (by rw [div_le_one hq'0]; exact hkq)
  have hpow : ∀ z, (|f z - x| ^ (q' / d)) ^ (q / q') = |f z - x| ^ (q / d) := by
    intro z
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  simp only [hpow] at hly
  set M := ∫ z, F z * |f z - x| ^ (q / d)
  set M' := ∫ z, F z * |f z - x| ^ (q' / d)
  have hM0 : 0 ≤ M := integral_nonneg fun z => mul_nonneg (hF.1 z) (Real.rpow_nonneg (abs_nonneg _) _)
  have hM'0 : 0 ≤ M' := integral_nonneg fun z => mul_nonneg (hF.1 z) (Real.rpow_nonneg (abs_nonneg _) _)
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (hF.1 z)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have h1 : M ^ (1 / q) ≤ M' ^ (1 / q') * I ^ (1 / q - 1 / q') := by
    calc M ^ (1 / q) ≤ (M' ^ (q / q') * I ^ (1 - q / q')) ^ (1 / q) :=
          Real.rpow_le_rpow hM0 hly (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM'0,
            ← Real.rpow_mul hI0]
          congr 2
          · field_simp
          · field_simp
  have hC := cwNeedleConst_nonneg
  have hqq : 0 ≤ q - (k : ℝ) * d := by linarith
  have hIe : I ^ (1 + 1 / q') * I ^ (1 / q - 1 / q') = I ^ (1 + 1 / q) := by
    have h3 : (1 : ℝ) + 1 / q' + (1 / q - 1 / q') = 1 + 1 / q := by ring
    rw [← Real.rpow_add' hI0 (by rw [h3]; positivity), h3]
  have hq'inv : 1 / q' = 1 / (2 * k * d : ℝ) := rfl
  rw [← hq'inv] at hint
  calc M ^ (1 / q) * J ≤ (M' ^ (1 / q') * I ^ (1 / q - 1 / q')) * J :=
        mul_le_mul_of_nonneg_right h1 hJ0
    _ = (M' ^ (1 / q') * J) * I ^ (1 / q - 1 / q') := by ring
    _ ≤ (cwNeedleConst * ((k : ℝ) * d) * ε ^ (1 / (d : ℝ)) * I ^ (1 + 1 / q')) *
          I ^ (1 / q - 1 / q') :=
        mul_le_mul_of_nonneg_right hint (Real.rpow_nonneg hI0 _)
    _ = cwNeedleConst * ((k : ℝ) * d) * ε ^ (1 / (d : ℝ)) * I ^ (1 + 1 / q) := by
        rw [mul_assoc, hIe]
    _ ≤ _ := by
        have : 0 ≤ ε ^ (1 / (d : ℝ)) * I ^ (1 + 1 / q) := by positivity
        nlinarith [mul_nonneg hC this]


/-- Truncation limit: an inequality `A^α · J ≤ C · I^β` valid for every ball-truncation of a
nonnegative integrable weight `F` passes to `F` itself. -/
theorem truncation_limit {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFint : Integrable F) (g : (Fin n → ℝ) → ℝ) {E : Set (Fin n → ℝ)} (hEm : MeasurableSet E)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C)
    (H : ∀ R : ℝ, (∫ z, truncBall F R z * g z) ^ α *
        (∫ z, truncBall F R z * E.indicator (fun _ => (1 : ℝ)) z) ≤
      C * (∫ z, truncBall F R z) ^ β) :
    (∫ z, F z * g z) ^ α * (∫ z, F z * E.indicator (fun _ => (1 : ℝ)) z) ≤
      C * (∫ z, F z) ^ β := by
  have hI0 : 0 ≤ ∫ z, F z := integral_nonneg hF0
  by_cases hint : Integrable (fun z : Fin n → ℝ => F z * g z)
  swap
  · rw [integral_undef hint, Real.zero_rpow hα.ne', zero_mul]
    positivity
  have hindm : Measurable (E.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hEm
  have hint2 : Integrable (fun z => F z * E.indicator (fun _ => (1 : ℝ)) z) := by
    refine hFint.mul_bdd (c := 1) hindm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ E <;> simp [Set.indicator, h]
  set B : ℕ → Set (Fin n → ℝ) := fun k => Metric.closedBall (0 : Fin n → ℝ) (k : ℝ) with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => Metric.isClosed_closedBall.measurableSet
  have hBmono : Monotone B := fun j k hjk =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hjk)
  have hBU : ⋃ k, B k = Set.univ := Metric.iUnion_closedBall_nat _
  have lim : ∀ g : (Fin n → ℝ) → ℝ, Integrable (fun z => F z * g z) →
      Filter.Tendsto (fun k : ℕ => ∫ z in B k, F z * g z) Filter.atTop
        (nhds (∫ z, F z * g z)) := by
    intro g hg
    have := tendsto_setIntegral_of_monotone (μ := volume)
      (f := fun z : Fin n → ℝ => F z * g z) hBm hBmono (by rw [hBU]; exact hg.integrableOn)
    rwa [hBU, setIntegral_univ] at this
  have ha := lim g hint
  have hb := lim (E.indicator (fun _ => (1 : ℝ))) hint2
  have hc := lim (fun _ => (1 : ℝ)) (by simpa using hFint)
  simp only [mul_one] at hc
  have hlim := ((ha.rpow_const (Or.inr hα.le)).mul hb)
  have hlim2 := (hc.rpow_const (Or.inr hβ.le)).const_mul C
  refine le_of_tendsto_of_tendsto hlim hlim2 (Filter.Eventually.of_forall fun k => ?_)
  have := H k
  rw [integral_truncBall_mul, integral_truncBall_mul, integral_truncBall] at this
  exact this

/-- **Carbery–Wright for log-concave densities, `q ≥ 2d`** (Theorem 8 of Carbery–Wright): the
inequality of `logconcave_moment_sublevel_bdd` for every integrable log-concave `F`, with no
support hypothesis. -/
theorem logconcave_moment_sublevel_integrable {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F) (hFint : Integrable F)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (q : ℝ) (hq : 2 * (d : ℝ) ≤ q) :
    (∫ z, F z * |f z - x| ^ (q / d)) ^ (1 / q) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * q * ε ^ (1 / (d : ℝ)) * (∫ z, F z) ^ (1 + 1 / q) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := by linarith
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hC : 0 ≤ cwNeedleConst * q * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  refine truncation_limit hF.1 hFint (fun z => |f z - x| ^ (q / d)) hEm (by positivity)
    (by positivity) hC fun R => ?_
  exact logconcave_moment_sublevel_bdd (truncBall F R)
    (isLogConcaveFun_mul_indicator hF (convex_closedBall (0 : Fin n → ℝ) R))
    (measurable_truncBall hFm R) (isBounded_support_truncBall F R) f d hd hf x ε hε q hq


/-- **Carbery–Wright for log-concave probability measures, `q ≥ 2d`**:
`(∫ |f - x|^(q/d) dμ)^(1/q) · μ{|f - x| ≤ ε} ≤ C q ε^(1/d)`, `C = cwNeedleConst`. -/
theorem logconcave_prob_moment_smallBall {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hμ : μ = volume.withDensity fun z => ENNReal.ofReal (F z))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (q : ℝ) (hq : 2 * (d : ℝ) ≤ q) :
    (∫ z, |f z - x| ^ (q / d) ∂μ) ^ (1 / q) * μ.real {z : Fin n → ℝ | |f z - x| ≤ ε} ≤
      cwNeedleConst * q * ε ^ (1 / (d : ℝ)) := by
  subst hμ
  have hlint : ∫⁻ z, ENNReal.ofReal (F z) = 1 := by
    have := measure_univ (μ := volume.withDensity fun z => ENNReal.ofReal (F z))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hFint : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hF.1 _)]
    rw [hlint]; exact ENNReal.one_lt_top
  have hI : ∫ z, F z = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF.1)
      hFm.aestronglyMeasurable, hlint]; simp
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hmain := logconcave_moment_sublevel_integrable F hF hFm hFint f d hd hf x ε hε q hq
  rw [hI, Real.one_rpow, mul_one] at hmain
  rw [integral_withDensity_real hFm hF.1]
  have hreal : (volume.withDensity fun z => ENNReal.ofReal (F z)).real
      {z : Fin n → ℝ | |f z - x| ≤ ε} =
      ∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z := by
    rw [← integral_withDensity_real hFm hF.1, integral_indicator_const (1 : ℝ) hEm, smul_eq_mul,
      mul_one]
  rw [hreal]
  exact hmain

/-- **Carbery–Wright for a closed bounded convex body, `q ≥ 2d`**:
`(∫_K |f - x|^(q/d))^(1/q) · |{|f - x| ≤ ε} ∩ K| ≤ C q ε^(1/d) |K|^(1 + 1/q)`. -/
theorem closedConvexBody_moment_smallBall {n : ℕ} (K : Set (Fin n → ℝ))
    (hKc : IsClosed K) (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (q : ℝ) (hq : 2 * (d : ℝ) ≤ q) :
    (∫ z in K, |f z - x| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * q * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hFint : Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKcomp.measure_lt_top.ne)
  have hmain := logconcave_moment_sublevel_integrable (K.indicator fun _ => (1 : ℝ))
    (isLogConcaveFun_indicator hK) (measurable_const.indicator hKm) hFint f d hd hf x ε hε q hq
  have e1 : ∀ g : (Fin n → ℝ) → ℝ, (∫ z, K.indicator (fun _ => (1 : ℝ)) z * g z) =
      ∫ z in K, g z := by
    intro g
    rw [← integral_indicator hKm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K <;> simp [Set.indicator, hz]
  have e2 : (∫ z, K.indicator (fun _ => (1 : ℝ)) z) = volume.real K := by
    rw [integral_indicator_const (1 : ℝ) hKm, smul_eq_mul, mul_one]
  have e3 : (∫ z, K.indicator (fun _ => (1 : ℝ)) z *
      Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) =
      volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) := by
    rw [e1, setIntegral_indicator_one_eq' _ _ _ hEm]
  rw [e1, e2, e3] at hmain
  exact hmain

/-- **Carbery–Wright for a bounded convex body, `q ≥ 2d`** (Theorem 8, Section 6, in the
dimension-free regime), for any `f` with `LinePolyDeg f d`, e.g. multilinear polynomials and
`MvPolynomial`s of total degree at most `d`:
`(∫_K |f - x|^(q/d))^(1/q) · |{|f - x| ≤ ε} ∩ K| ≤ C q ε^(1/d) |K|^(1 + 1/q)`.
For `volume K = 1` the right side is `C q ε^(1/d)`. -/
theorem convexBody_moment_smallBall {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) (q : ℝ) (hq : 2 * (d : ℝ) ≤ q) :
    (∫ z in K, |f z - x| ^ (q / d)) ^ (1 / q) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * q * ε ^ (1 / (d : ℝ)) * volume.real K ^ (1 + 1 / q) := by
  have h := convex_ae_eq_closure hK
  have hs : ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) =ᵐ[volume]
      ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ closure K) := by
    filter_upwards [h] with z hz
    simp only [Set.mem_inter_iff, hz]
  have := closedConvexBody_moment_smallBall (closure K) isClosed_closure hK.closure
    hKb.closure f d hd hf x ε hε q hq
  rwa [← setIntegral_congr_set h, ← measureReal_congr h,
    ← measureReal_congr hs] at this

end

end CarberyWright
end
end Gaussian
