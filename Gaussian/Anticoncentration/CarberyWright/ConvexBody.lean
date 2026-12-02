import Gaussian.Anticoncentration.CarberyWright.GeneralPoly

/-!
# Carbery–Wright second-moment/sublevel inequality for log-concave measures and convex bodies

Theorem 8 (Section 6) of Carbery–Wright, *Distributional and `L^q` norm inequalities for
polynomials over convex bodies in `ℝⁿ`*, at norm parameter `s = 2d` (the dimension-free bound of
the log-concave case). The statements here are for

* any integrable measurable log-concave density `F` on `ℝⁿ` (no support hypothesis; the support
  is truncated to balls and the radius sent to infinity),
* probability measures with such a density, and
* Lebesgue measure on a bounded convex body,

and for any `f : ℝⁿ → ℝ` satisfying `LinePolyDeg f d`, in particular multilinear polynomials and
`MvPolynomial`s of total degree at most `d`.

The constant is the universal `cwNeedleConst`, independent of `n`, `d`, `f`, `x`, `ε` and the
measure. The paper's printed bound `C·s` is false as `s → 0` (constant `p ≡ 1`, `α = 1`); at
`s = 2d ≥ 2` the issue does not arise.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory

noncomputable section

/-- Multiplying a log-concave function by the indicator of a convex set keeps it log-concave. -/
theorem isLogConcaveFun_mul_indicator {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F)
    {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) :
    IsLogConcaveFun (fun z => F z * C.indicator (fun _ => (1 : ℝ)) z) := by
  have hnn : ∀ z, 0 ≤ F z * C.indicator (fun _ => (1 : ℝ)) z := fun z =>
    mul_nonneg (hF.1 z) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  refine ⟨hnn, fun x y s t hs ht hst => ?_⟩
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · have hm : s • x + t • y ∈ C := hC hx hy hs.le ht.le hst
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hm,
        mul_one]
      exact hF.2 x y s t hs ht hst
    · simp only [Set.indicator_of_notMem hy, mul_zero]
      rw [Real.zero_rpow ht.ne', mul_zero]; exact hnn _
  · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [Real.zero_rpow hs.ne', zero_mul]; exact hnn _

/-- The indicator of a convex set is log-concave. -/
theorem isLogConcaveFun_indicator {n : ℕ} {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) :
    IsLogConcaveFun (C.indicator (fun _ => (1 : ℝ))) := by
  have h1 : IsLogConcaveFun (fun _ : Fin n → ℝ => (1 : ℝ)) :=
    ⟨fun _ => zero_le_one, fun x y s t _ _ hst => by simp⟩
  simpa using isLogConcaveFun_mul_indicator h1 hC

/-- The truncation `F · 1_{closedBall 0 R}` of a density to the closed ball of radius `R`. -/
def truncBall {n : ℕ} (F : (Fin n → ℝ) → ℝ) (R : ℝ) (z : Fin n → ℝ) : ℝ :=
  F z * (Metric.closedBall (0 : Fin n → ℝ) R).indicator (fun _ => (1 : ℝ)) z

theorem truncBall_mul {n : ℕ} (F g : (Fin n → ℝ) → ℝ) (R : ℝ) :
    (fun z => truncBall F R z * g z) =
      (Metric.closedBall (0 : Fin n → ℝ) R).indicator (fun z => F z * g z) := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · simp [truncBall, Set.indicator_of_mem hz]
  · simp [truncBall, Set.indicator_of_notMem hz]

theorem integral_truncBall_mul {n : ℕ} (F g : (Fin n → ℝ) → ℝ) (R : ℝ) :
    ∫ z, truncBall F R z * g z = ∫ z in Metric.closedBall (0 : Fin n → ℝ) R, F z * g z := by
  rw [truncBall_mul, integral_indicator Metric.isClosed_closedBall.measurableSet]

theorem integral_truncBall {n : ℕ} (F : (Fin n → ℝ) → ℝ) (R : ℝ) :
    ∫ z, truncBall F R z = ∫ z in Metric.closedBall (0 : Fin n → ℝ) R, F z := by
  simpa using integral_truncBall_mul F (fun _ => (1 : ℝ)) R

theorem isBounded_support_truncBall {n : ℕ} (F : (Fin n → ℝ) → ℝ) (R : ℝ) :
    Bornology.IsBounded (Function.support (truncBall F R)) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun z hz => ?_
  by_contra h
  exact hz (by simp [truncBall, Set.indicator_of_notMem h])

theorem measurable_truncBall {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hFm : Measurable F) (R : ℝ) :
    Measurable (truncBall F R) :=
  hFm.mul (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)

/-- Carbery–Wright for an integrable log-concave density `F`, with no support hypothesis:
`(∫ F (f - x)²)^(1/2d) · ∫_{|f - x| ≤ ε} F ≤ C d ε^(1/d) (∫ F)^(1 + 1/2d)`,
`C = cwNeedleConst`. -/
theorem logconcave_secondMoment_sublevel_integrable {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F) (hFint : Integrable F)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, F z * (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        (∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        (∫ z, F z) ^ (1 + 1 / (2 * (d : ℝ))) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hαpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
  have hβpos : 0 < 1 + 1 / (2 * (d : ℝ)) := by positivity
  have hC : 0 ≤ cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
    have := cwNeedleConst_nonneg; positivity
  have hI0 : 0 ≤ ∫ z, F z := integral_nonneg hF.1
  by_cases hint : Integrable (fun z : Fin n → ℝ => F z * (f z - x) ^ 2)
  swap
  · rw [integral_undef hint, Real.zero_rpow hαpos.ne', zero_mul]
    have : 0 ≤ ∫ z, F z := hI0
    positivity
  set E : Set (Fin n → ℝ) := {z | |f z - x| ≤ ε} with hE
  have hEm : MeasurableSet E :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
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
  have ha := lim (fun z => (f z - x) ^ 2) hint
  have hb := lim (E.indicator (fun _ => (1 : ℝ))) hint2
  have hc := lim (fun _ => (1 : ℝ)) (by simpa using hFint)
  simp only [mul_one] at hc
  have hlim := ((ha.rpow_const (Or.inr hαpos.le)).mul hb)
  have hlim2 := (hc.rpow_const (Or.inr hβpos.le)).const_mul
    (cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)))
  refine le_of_tendsto_of_tendsto hlim hlim2 (Filter.Eventually.of_forall fun k => ?_)
  have hbb := logconcave_secondMoment_sublevelG (truncBall F k) 
    (isLogConcaveFun_mul_indicator hF (convex_closedBall (0 : Fin n → ℝ) (k : ℝ)))
    (measurable_truncBall hFm k) (isBounded_support_truncBall F k) f d hd hf x ε hε
  rw [integral_truncBall_mul, integral_truncBall_mul, integral_truncBall] at hbb
  simpa only [mul_assoc] using hbb


/-- Integrals against the measure with Lebesgue density `F ≥ 0`: `∫ φ d(F dz) = ∫ F φ dz`. -/
theorem integral_withDensity_real {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) (φ : (Fin n → ℝ) → ℝ) :
    ∫ z, φ z ∂(volume.withDensity fun z => ENNReal.ofReal (F z)) = ∫ z, F z * φ z := by
  rw [integral_withDensity_eq_integral_toReal_smul hFm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hF0 z)]

/-- **Carbery–Wright for log-concave probability measures** (Theorem 8 at `s = 2 d`, in the
dimension-free regime): for a probability measure with a log-concave Lebesgue density and any
`f` of line-degree at most `d`,
`(E (f - x)²)^(1/2d) · μ{|f - x| ≤ ε} ≤ C d ε^(1/d)` with `C = cwNeedleConst` universal. -/
theorem logconcave_prob_secondMoment_smallBall {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hμ : μ = volume.withDensity fun z => ENNReal.ofReal (F z))
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z, (f z - x) ^ 2 ∂μ) ^ (1 / (2 * (d : ℝ))) *
        μ.real {z : Fin n → ℝ | |f z - x| ≤ ε} ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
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
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF.1) hFm.aestronglyMeasurable,
      hlint]; simp
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hmain := logconcave_secondMoment_sublevel_integrable F hF hFm hFint f d hd hf x ε hε
  rw [hI, Real.one_rpow, mul_one] at hmain
  rw [integral_withDensity_real hFm hF.1]
  have hreal : (volume.withDensity fun z => ENNReal.ofReal (F z)).real
      {z : Fin n → ℝ | |f z - x| ≤ ε} =
      ∫ z, F z * Set.indicator {z : Fin n → ℝ | |f z - x| ≤ ε} (fun _ => (1 : ℝ)) z := by
    rw [← integral_withDensity_real hFm hF.1, integral_indicator_const (1 : ℝ) hEm, smul_eq_mul,
      mul_one]
  rw [hreal]
  exact hmain

theorem setIntegral_indicator_one_eq' {n : ℕ} (μ : Measure (Fin n → ℝ)) (E B : Set (Fin n → ℝ))
    (hE : MeasurableSet E) :
    ∫ z in B, E.indicator (fun _ => (1 : ℝ)) z ∂μ = μ.real (E ∩ B) := by
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.restrict_apply hE]

/-- **Carbery–Wright for a closed bounded convex body**, in the measure form: for `K` compact
convex and `f` of line-degree at most `d`,
`(∫_K (f - x)²)^(1/2d) · |K ∩ {|f - x| ≤ ε}| ≤ C d ε^(1/d) |K|^(1 + 1/2d)`. -/
theorem closedConvexBody_secondMoment_smallBall {n : ℕ} (K : Set (Fin n → ℝ))
    (hKc : IsClosed K) (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z in K, (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        volume.real K ^ (1 + 1 / (2 * (d : ℝ))) := by
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hEm : MeasurableSet {z : Fin n → ℝ | |f z - x| ≤ ε} :=
    (isClosed_le (by have := hf.1; fun_prop) continuous_const).measurableSet
  have hFint : Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKcomp.measure_lt_top.ne)
  have hmain := logconcave_secondMoment_sublevel_integrable (K.indicator fun _ => (1 : ℝ))
    (isLogConcaveFun_indicator hK) (measurable_const.indicator hKm) hFint f d hd hf x ε hε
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


/-- A convex set is almost equal to its closure (its frontier is Lebesgue-null). -/
theorem convex_ae_eq_closure {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) :
    K =ᵐ[volume] closure K := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr subset_closure, measure_empty]
  · refine measure_mono_null (fun z hz => ?_) (hK.addHaar_frontier (μ := volume))
    exact ⟨hz.1, fun hi => hz.2 (interior_subset hi)⟩

/-- **Carbery–Wright for a bounded convex body** (no closedness or measurability needed):
`(∫_K (f - x)²)^(1/2d) · |K ∩ {|f - x| ≤ ε}| ≤ C d ε^(1/d) |K|^(1 + 1/2d)`. The proof passes
to the closure of `K`, which differs from `K` by a null set. -/
theorem convexBody_secondMoment_smallBall {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z in K, (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        volume.real K ^ (1 + 1 / (2 * (d : ℝ))) := by
  have h := convex_ae_eq_closure hK
  have hs : ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) =ᵐ[volume]
      ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ closure K) := by
    filter_upwards [h] with z hz
    simp only [Set.mem_inter_iff, hz]
  have := closedConvexBody_secondMoment_smallBall (closure K) isClosed_closure hK.closure
    hKb.closure f d hd hf x ε hε
  rwa [← setIntegral_congr_set h, ← measureReal_congr h,
    ← measureReal_congr hs] at this


/-- Unit-volume form: for a bounded convex body of volume one,
`(∫_K (f - x)²)^(1/2d) · |K ∩ {|f - x| ≤ ε}| ≤ C d ε^(1/d)`. -/
theorem convexBody_secondMoment_smallBall_volume_one {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K) (hvol : volume.real K = 1)
    (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d) (hf : LinePolyDeg f d) (x ε : ℝ)
    (hε : 0 < ε) :
    (∫ z in K, (f z - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        volume.real ({z : Fin n → ℝ | |f z - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have := convexBody_secondMoment_smallBall K hK hKb f d hd hf x ε hε
  rwa [hvol, Real.one_rpow, mul_one] at this

/-- The inequality of `convexBody_secondMoment_smallBall` for `MvPolynomial`s of total degree
at most `d` (not necessarily multilinear, e.g. `X 0 ^ d`). -/
theorem convexBody_secondMoment_smallBall_mvPolynomial {n : ℕ} (K : Set (Fin n → ℝ))
    (hK : Convex ℝ K) (hKb : Bornology.IsBounded K) (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hd : 0 < d) (hp : p.totalDegree ≤ d) (x ε : ℝ) (hε : 0 < ε) :
    (∫ z in K, (MvPolynomial.eval z p - x) ^ 2) ^ (1 / (2 * (d : ℝ))) *
        volume.real ({z : Fin n → ℝ | |MvPolynomial.eval z p - x| ≤ ε} ∩ K) ≤
      cwNeedleConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) *
        volume.real K ^ (1 + 1 / (2 * (d : ℝ))) :=
  convexBody_secondMoment_smallBall K hK hKb _ d hd (linePolyDeg_mvPolynomial p d hp) x ε hε

end

end CarberyWright
end
end Gaussian
