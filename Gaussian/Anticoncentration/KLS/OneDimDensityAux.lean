import Mathlib
import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure

/-!
# The support and distribution function of a log-concave measure on `ℝ`

For a log-concave probability measure `ν` on `ℝ`: its support is convex, and if `ν` is nonatomic
with bounded support it is a nondegenerate interval `[a, b]`. On `(a, ∞)` the logarithm of the
distribution function `cdfR ν` is concave, so `cdfR ν` has a right derivative `dens ν` there, which
is the limit of the difference quotients; `cdfR ν` is continuous on `[a, y₁]`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Set Filter Topology Pointwise

noncomputable section

namespace OneDim

set_option linter.unusedSectionVars false

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Two positive-mass compact sets have a positive-mass convex combination. -/
theorem pos_of_logConcave (hν : IsLogConcaveMeasure ν) {A B : Set ℝ} (hA : IsCompact A)
    (hB : IsCompact B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hA0 : 0 < ν A) (hB0 : 0 < ν B) : 0 < ν (s • A + t • B) := by
  have h := hν A B hA hB s t hs ht hst
  have h1 : 0 < ν A ^ s := ENNReal.rpow_pos hA0 (measure_ne_top ν A)
  have h2 : 0 < ν B ^ t := ENNReal.rpow_pos hB0 (measure_ne_top ν B)
  exact lt_of_lt_of_le (ENNReal.mul_pos h1.ne' h2.ne') h

/-- The support of a log-concave measure on `ℝ` is convex. -/
theorem convex_support (hν : IsLogConcaveMeasure ν) : Convex ℝ ν.support := by
  intro x hx z hz s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · have : t = 1 := by linarith
    subst this; simpa using hz
  rcases ht.eq_or_lt with rfl | ht'
  · have : s = 1 := by linarith
    subst this; simpa using hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp hU
  set y : ℝ := s • x + t • z with hy
  set A : Set ℝ := Icc (x - η / 2) (x + η / 2) with hAdef
  set B : Set ℝ := Icc (z - η / 2) (z + η / 2) with hBdef
  have hA0 : 0 < ν A := by
    refine (Measure.mem_support_iff_forall x |>.mp hx) A ?_
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hB0 : 0 < ν B := by
    refine (Measure.mem_support_iff_forall z |>.mp hz) B ?_
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hpos := pos_of_logConcave hν isCompact_Icc isCompact_Icc hs' ht' hst hA0 hB0
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  intro w hw
  obtain ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩ := hw
  apply hηU
  rw [Metric.mem_ball, Real.dist_eq]
  simp only [smul_eq_mul]
  have hA' := ha
  have hB' := hb
  simp only [mem_Icc] at hA' hB'
  have hyy : y = s * x + t * z := by simp [hy]
  rw [abs_lt]
  constructor <;> nlinarith [hA'.1, hA'.2, hB'.1, hB'.2, hs', ht', hst]

/-- A nonatomic log-concave probability measure on `ℝ` with bounded support has support a
nondegenerate compact interval `[a, b]`, `a < b`. -/
theorem exists_support_Icc (hν : IsLogConcaveMeasure ν) (hna : ∀ x, ν {x} = 0)
    (hbdd : ∃ R : ℝ, ν (Icc (-R) R)ᶜ = 0) :
    ∃ a b : ℝ, a < b ∧ ν.support = Icc a b := by
  obtain ⟨R, hR⟩ := hbdd
  have hsub : ν.support ⊆ Icc (-R) R := by
    intro x hx
    by_contra hxn
    have hxc : x ∈ (Icc (-R) R)ᶜ := hxn
    have := Measure.subset_compl_support_of_isOpen isClosed_Icc.isOpen_compl hR hxc
    exact this hx
  have hcl : IsClosed ν.support := Measure.isClosed_support
  have hcomp : IsCompact ν.support := isCompact_Icc.of_isClosed_subset hcl hsub
  have hne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hconv := convex_support hν
  have haS : sInf ν.support ∈ ν.support := hcomp.sInf_mem hne
  have hbS : sSup ν.support ∈ ν.support := hcomp.sSup_mem hne
  have heq : ν.support = Icc (sInf ν.support) (sSup ν.support) := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
    · exact hconv.ordConnected.out haS hbS
  refine ⟨sInf ν.support, sSup ν.support, ?_, heq⟩
  rcases (show sInf ν.support ≤ sSup ν.support from csInf_le hcomp.bddBelow hbS).lt_or_eq with h | h
  · exact h
  · exfalso
    have hS : ν.support = {sInf ν.support} := by rw [heq, h]; simp
    have h0 : ν (ν.support)ᶜ = 0 := Measure.measure_compl_support
    rw [hS] at h0
    have h1 : ν {sInf ν.support} = 0 := hna _
    have : ν univ ≤ 0 := by
      calc ν univ = ν ({sInf ν.support}ᶜ ∪ {sInf ν.support}) := by rw [Set.compl_union_self]
        _ ≤ ν ({sInf ν.support}ᶜ) + ν {sInf ν.support} := measure_union_le _ _
        _ = 0 := by rw [h0, h1]; simp
    simp at this


section cdf

variable [NullSingletonClass ν] {a b : ℝ}

/-- The cumulative distribution function `y ↦ ν (-∞, y]` as a real function. -/
def cdfR (ν : Measure ℝ) (y : ℝ) : ℝ := (ν (Iic y)).toReal

theorem measure_Iio_eq_zero (hS : ν.support = Icc a b) : ν (Iio a) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (Measure.measure_compl_support (μ := ν))
  intro hx'
  rw [hS] at hx'
  exact absurd hx.out (not_lt.mpr hx'.1)

theorem measure_Ioi_eq_zero (hS : ν.support = Icc a b) : ν (Ioi b) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (Measure.measure_compl_support (μ := ν))
  intro hx'
  rw [hS] at hx'
  exact absurd hx.out (not_lt.mpr hx'.2)

theorem measure_Iic_le (hS : ν.support = Icc a b) {y : ℝ} (hy : y ≤ a) : ν (Iic y) = 0 := by
  have h1 : ν (Iic a) = 0 := by
    have : Iic a = Iio a ∪ {a} := (Iio_union_right).symm
    rw [this]
    exact measure_union_null (measure_Iio_eq_zero hS) (measure_singleton a)
  exact measure_mono_null (Iic_subset_Iic.mpr hy) h1

theorem cdfR_of_le (hS : ν.support = Icc a b) {y : ℝ} (hy : y ≤ a) : cdfR ν y = 0 := by
  simp [cdfR, measure_Iic_le hS hy]

theorem cdfR_of_ge (hS : ν.support = Icc a b) {y : ℝ} (hy : b ≤ y) : cdfR ν y = 1 := by
  have h1 : ν (Ioi y) = 0 :=
    measure_mono_null (Ioi_subset_Ioi hy) (measure_Ioi_eq_zero hS)
  have h2 : ν (Iic y) = 1 := by
    have := prob_compl_eq_one_sub (μ := ν) (measurableSet_Iic (a := y))
    rw [compl_Iic, h1] at this
    have h3 : ν (Iic y) ≤ 1 := prob_le_one
    exact (tsub_eq_zero_iff_le.mp (by simpa using this.symm)).antisymm' h3 |>.symm ▸ rfl
  simp [cdfR, h2]

theorem measure_Ioc_eq_Ioo (y y' : ℝ) : ν (Ioc y y') = ν (Ioo y y') := by
  rcases lt_or_ge y y' with h | h
  · have h1 : Ioc y y' = Ioo y y' ∪ {y'} := (Ioo_union_right h).symm
    refine le_antisymm ?_ (measure_mono Ioo_subset_Ioc_self)
    calc ν (Ioc y y') = ν (Ioo y y' ∪ {y'}) := by rw [← h1]
      _ ≤ ν (Ioo y y') + ν {y'} := measure_union_le _ _
      _ = ν (Ioo y y') := by rw [measure_singleton, add_zero]
  · simp [Ioc_eq_empty (not_lt.mpr h), Ioo_eq_empty (not_lt.mpr h)]

theorem pos_Ioo (hS : ν.support = Icc a b) {y y' : ℝ} (hy : a ≤ y) (hy' : y' ≤ b) (hlt : y < y') :
    0 < ν (Ioo y y') := by
  have hm : (y + y') / 2 ∈ ν.support := by rw [hS]; exact ⟨by linarith, by linarith⟩
  exact (Measure.mem_support_iff_forall _ |>.mp hm) (Ioo y y')
    (Ioo_mem_nhds (by linarith) (by linarith))

theorem cdfR_sub {y y' : ℝ} (h : y ≤ y') :
    cdfR ν y' - cdfR ν y = (ν (Ioc y y')).toReal := by
  have h1 : ν (Iic y') = ν (Iic y) + ν (Ioc y y') := by
    rw [← Iic_union_Ioc_eq_Iic h]
    exact measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  simp only [cdfR]
  rw [h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

theorem cdfR_mono {y y' : ℝ} (h : y ≤ y') : cdfR ν y ≤ cdfR ν y' := by
  have := cdfR_sub (ν := ν) h
  have h0 : 0 ≤ (ν (Ioc y y')).toReal := ENNReal.toReal_nonneg
  linarith

theorem cdfR_nonneg (y : ℝ) : 0 ≤ cdfR ν y := ENNReal.toReal_nonneg

theorem cdfR_strict (hS : ν.support = Icc a b) {y y' : ℝ} (hy : a ≤ y) (hy' : y' ≤ b)
    (hlt : y < y') : cdfR ν y < cdfR ν y' := by
  have h := cdfR_sub (ν := ν) hlt.le
  rw [measure_Ioc_eq_Ioo] at h
  have : 0 < (ν (Ioo y y')).toReal :=
    ENNReal.toReal_pos (pos_Ioo hS hy hy' hlt).ne' (measure_ne_top _ _)
  linarith

theorem cdfR_pos (hS : ν.support = Icc a b) (hab : a < b) {y : ℝ} (hy : a < y) :
    0 < cdfR ν y := by
  have h1 : a < min y b := lt_min hy hab
  have h2 := cdfR_strict (ν := ν) hS (le_refl a) (min_le_right y b) h1
  have h3 := cdfR_of_le (ν := ν) hS (le_refl a)
  have h4 := cdfR_mono (ν := ν) (min_le_left y b)
  linarith

theorem measure_Icc_eq_Iic (hS : ν.support = Icc a b) {y : ℝ} (hy : a ≤ y) :
    ν (Icc a y) = ν (Iic y) := by
  have hd : Disjoint (Iio a) (Icc a y) :=
    Set.disjoint_left.mpr (fun x hx hx' => absurd hx (not_lt.mpr hx'.1))
  rw [← Iio_union_Icc_eq_Iic hy, measure_union hd measurableSet_Icc, measure_Iio_eq_zero hS,
    zero_add]

theorem measure_Icc_eq_Ioc (y y' : ℝ) : ν (Icc y y') = ν (Ioc y y') :=
  (measure_congr Ioc_ae_eq_Icc).symm

theorem cdfR_logConcave (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b)
    {y y' s t : ℝ} (hy : a < y) (hy' : a < y') (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    cdfR ν y ^ s * cdfR ν y' ^ t ≤ cdfR ν (s * y + t * y') := by
  have h := hν (Icc a y) (Icc a y') isCompact_Icc isCompact_Icc s t hs ht hst
  rw [measure_Icc_eq_Iic hS hy.le, measure_Icc_eq_Iic hS hy'.le] at h
  have hsub : s • Icc a y + t • Icc a y' ⊆ Iic (s * y + t * y') := by
    rintro w ⟨u, ⟨p, hp, rfl⟩, v, ⟨q, hq, rfl⟩, rfl⟩
    simp only [smul_eq_mul, mem_Iic]
    nlinarith [mul_le_mul_of_nonneg_left hp.2 hs.le, mul_le_mul_of_nonneg_left hq.2 ht.le]
  have h2 := h.trans (measure_mono hsub)
  have h3 := ENNReal.toReal_mono (measure_ne_top ν _) h2
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h3
  simpa [cdfR] using h3

/-- `log ∘ cdf` is concave on `(a, ∞)`. -/
theorem concaveOn_log_cdfR (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b) (hab : a < b) :
    ConcaveOn ℝ (Ioi a) (fun y => Real.log (cdfR ν y)) := by
  refine ⟨convex_Ioi a, ?_⟩
  intro x hx y hy s t hs ht hst
  simp only [smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · have : t = 1 := by linarith
    subst this; simp
  rcases ht.eq_or_lt with rfl | ht'
  · have : s = 1 := by linarith
    subst this; simp
  have hx0 := cdfR_pos hS hab hx
  have hy0 := cdfR_pos hS hab hy
  have h := cdfR_logConcave hν hS hx hy hs' ht' hst
  have hz : s * x + t * y ∈ Ioi a := by
    have := (convex_Ioi a) hx hy hs ht hst
    simpa using this
  have hz0 := cdfR_pos hS hab hz
  calc s * Real.log (cdfR ν x) + t * Real.log (cdfR ν y)
      = Real.log (cdfR ν x ^ s * cdfR ν y ^ t) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow hy0]
    _ ≤ Real.log (cdfR ν (s * x + t * y)) := Real.log_le_log (by positivity) h

/-- The right derivative of the CDF exists at every point of `(a, ∞)`. -/
theorem hasDerivWithinAt_cdfR (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b)
    (hab : a < b) {x : ℝ} (hx : a < x) :
    HasDerivWithinAt (cdfR ν)
      (cdfR ν x * derivWithin (fun y => Real.log (cdfR ν y)) (Ioi x) x) (Ici x) x := by
  have hconc := concaveOn_log_cdfR hν hS hab
  have hd : DifferentiableWithinAt ℝ (fun y => Real.log (cdfR ν y)) (Ioi x) x := by
    have h := (hconc.neg).differentiableWithinAt_Ioi_of_mem_interior (x := x) (by simpa using hx)
    simpa using h.neg
  have h1 := hd.hasDerivWithinAt.exp
  have h2 : HasDerivWithinAt (cdfR ν)
      (Real.exp (Real.log (cdfR ν x)) * derivWithin (fun y => Real.log (cdfR ν y)) (Ioi x) x)
      (Ioi x) x := by
    refine h1.congr (fun y hy => ?_) ?_
    · exact (Real.exp_log (cdfR_pos hS hab (lt_trans hx hy))).symm
    · exact (Real.exp_log (cdfR_pos hS hab hx)).symm
  rw [Real.exp_log (cdfR_pos hS hab hx)] at h2
  exact hasDerivWithinAt_Ioi_iff_Ici.mp h2

/-- The density of `ν` at `x`: the right derivative of `cdfR ν` at `x`. -/
def dens (ν : Measure ℝ) (x : ℝ) : ℝ := derivWithin (cdfR ν) (Ici x) x

theorem dens_eq (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b)
    (hab : a < b) {x : ℝ} (hx : a < x) :
    dens ν x = cdfR ν x * derivWithin (fun y => Real.log (cdfR ν y)) (Ioi x) x :=
  (hasDerivWithinAt_cdfR hν hS hab hx).derivWithin (uniqueDiffWithinAt_Ici x)

theorem hasDerivWithinAt_dens (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b)
    (hab : a < b) {x : ℝ} (hx : a < x) : HasDerivWithinAt (cdfR ν) (dens ν x) (Ici x) x := by
  rw [dens_eq hν hS hab hx]; exact hasDerivWithinAt_cdfR hν hS hab hx

theorem dens_pos (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b) (hab : a < b) {x : ℝ}
    (hx : a < x) (hxb : x < b) : 0 < dens ν x := by
  have hconc := concaveOn_log_cdfR hν hS hab
  have hd : DifferentiableWithinAt ℝ (fun y => Real.log (cdfR ν y)) (Ioi x) x := by
    have h := (hconc.neg).differentiableWithinAt_Ioi_of_mem_interior (x := x) (by simpa using hx)
    simpa using h.neg
  have hsl := hconc.slope_le_rightDeriv (x := x) (y := b) hx (show b ∈ Ioi a from hab) hxb hd
  have hFb : cdfR ν b = 1 := cdfR_of_ge hS le_rfl
  have hF : cdfR ν x < 1 := by
    have := cdfR_strict hS hx.le (le_refl b) hxb
    rwa [hFb] at this
  have hFx := cdfR_pos hS hab hx
  have hneg : Real.log (cdfR ν x) < 0 := Real.log_neg hFx hF
  have hslope : 0 < slope (fun y => Real.log (cdfR ν y)) x b := by
    rw [slope_def_field, hFb, Real.log_one]
    exact div_pos (by linarith) (by linarith)
  rw [dens_eq hν hS hab hx]
  exact mul_pos hFx (lt_of_lt_of_le hslope hsl)

/-- The Borell inequality for intervals of the same length `h ≥ 0`: with `F = cdfR ν` and
`z = s y + t y'`, `(F (y + h) - F y)^s (F (y' + h) - F y')^t ≤ F (z + h) - F z`. -/
theorem interval_ineq (hν : IsLogConcaveMeasure ν) {y y' s t h : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) (hh : 0 ≤ h) :
    (cdfR ν (y + h) - cdfR ν y) ^ s * (cdfR ν (y' + h) - cdfR ν y') ^ t ≤
      cdfR ν ((s * y + t * y') + h) - cdfR ν (s * y + t * y') := by
  have hmain := hν (Icc y (y + h)) (Icc y' (y' + h)) isCompact_Icc isCompact_Icc s t hs ht hst
  have hsub : s • Icc y (y + h) + t • Icc y' (y' + h) ⊆
      Icc (s * y + t * y') ((s * y + t * y') + h) := by
    rintro w ⟨u, ⟨p, hp, rfl⟩, v, ⟨q, hq, rfl⟩, rfl⟩
    simp only [smul_eq_mul, mem_Icc]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hp.1 hs.le, mul_le_mul_of_nonneg_left hq.1 ht.le]
    · nlinarith [mul_le_mul_of_nonneg_left hp.2 hs.le, mul_le_mul_of_nonneg_left hq.2 ht.le]
  have h2 := hmain.trans (measure_mono hsub)
  rw [measure_Icc_eq_Ioc, measure_Icc_eq_Ioc, measure_Icc_eq_Ioc] at h2
  have h3 := ENNReal.toReal_mono (measure_ne_top ν _) h2
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h3
  rw [cdfR_sub (y := y) (y' := y + h) (by linarith),
    cdfR_sub (y := y') (y' := y' + h) (by linarith),
    cdfR_sub (y := s * y + t * y') (y' := (s * y + t * y') + h) (by linarith)]
  exact h3

/-- Difference quotients of the CDF converge to the density. -/
theorem tendsto_diffQuot (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b) (hab : a < b)
    {w : ℝ} (hw : a < w) :
    Tendsto (fun h : ℝ => h⁻¹ * (cdfR ν (w + h) - cdfR ν w)) (𝓝[>] 0) (𝓝 (dens ν w)) := by
  have hd := (hasDerivWithinAt_dens hν hS hab hw).mono Ioi_subset_Ici_self
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [sdiff_singleton_eq_self (by simp)] at hsl
  have hmap : Tendsto (fun h : ℝ => w + h) (𝓝[>] 0) (𝓝[>] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun h : ℝ => w + h) (𝓝 0) (𝓝 (w + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun h hh => by simpa using hh)
  refine (hsl.comp hmap).congr (fun h => ?_)
  simp [slope_def_field, div_eq_inv_mul]

theorem dens_logConcave (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b) (hab : a < b)
    {y y' s t : ℝ} (hy : a < y) (hy' : a < y') (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    dens ν y ^ s * dens ν y' ^ t ≤ dens ν (s * y + t * y') := by
  have hz : a < s * y + t * y' := by
    have := (convex_Ioi a) (show y ∈ Ioi a from hy) (show y' ∈ Ioi a from hy') hs.le ht.le hst
    simpa using this
  have h1 := (tendsto_diffQuot hν hS hab hy).rpow_const (Or.inr hs.le)
  have h2 := (tendsto_diffQuot hν hS hab hy').rpow_const (Or.inr ht.le)
  have h3 := tendsto_diffQuot hν hS hab hz
  refine le_of_tendsto_of_tendsto (h1.mul h2) h3 ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hq0 : 0 ≤ cdfR ν (y + h) - cdfR ν y := by
    have := cdfR_mono (ν := ν) (show y ≤ y + h by linarith); linarith
  have hq1 : 0 ≤ cdfR ν (y' + h) - cdfR ν y' := by
    have := cdfR_mono (ν := ν) (show y' ≤ y' + h by linarith); linarith
  have hI := interval_ineq hν (y := y) (y' := y') hs ht hst hh'.le
  have hinv : 0 < h⁻¹ := inv_pos.mpr hh'
  calc (h⁻¹ * (cdfR ν (y + h) - cdfR ν y)) ^ s * (h⁻¹ * (cdfR ν (y' + h) - cdfR ν y')) ^ t
      = h⁻¹ * ((cdfR ν (y + h) - cdfR ν y) ^ s * (cdfR ν (y' + h) - cdfR ν y') ^ t) := by
        rw [Real.mul_rpow hinv.le hq0, Real.mul_rpow hinv.le hq1]
        have : h⁻¹ ^ s * h⁻¹ ^ t = h⁻¹ := by
          rw [← Real.rpow_add hinv, hst, Real.rpow_one]
        calc h⁻¹ ^ s * (cdfR ν (y + h) - cdfR ν y) ^ s * (h⁻¹ ^ t * (cdfR ν (y' + h) - cdfR ν y') ^ t)
            = (h⁻¹ ^ s * h⁻¹ ^ t) * ((cdfR ν (y + h) - cdfR ν y) ^ s * (cdfR ν (y' + h) - cdfR ν y') ^ t) := by ring
          _ = _ := by rw [this]
    _ ≤ h⁻¹ * (cdfR ν ((s * y + t * y') + h) - cdfR ν (s * y + t * y')) :=
        mul_le_mul_of_nonneg_left hI hinv.le

/-- Continuity of the CDF on `[a, y₁]`. -/
theorem continuousOn_cdfR (hν : IsLogConcaveMeasure ν) (hS : ν.support = Icc a b) (hab : a < b)
    (y₁ : ℝ) : ContinuousOn (cdfR ν) (Icc a y₁) := by
  have hconc := concaveOn_log_cdfR hν hS hab
  have hlog : ContinuousOn (fun y => Real.log (cdfR ν y)) (Ioi a) :=
    (hconc.neg.continuousOn isOpen_Ioi).neg |> fun h => by simpa using h
  have hexp : ContinuousOn (cdfR ν) (Ioi a) := by
    refine (hlog.rexp).congr (fun y hy => ?_)
    exact (Real.exp_log (cdfR_pos hS hab hy)).symm
  intro x hx
  rcases hx.1.eq_or_lt with h | hxa
  · rw [← h]
    have hr : ContinuousWithinAt (ProbabilityTheory.cdf ν) (Ici a) a :=
      (ProbabilityTheory.cdf ν).right_continuous a
    have heq : (cdfR ν) = ⇑(ProbabilityTheory.cdf ν) := by
      funext y
      rw [ProbabilityTheory.cdf_eq_real, cdfR, Measure.real]
    rw [heq]
    exact hr.mono Icc_subset_Ici_self
  · exact (hexp.continuousAt (isOpen_Ioi.mem_nhds hxa)).continuousWithinAt

end cdf

end OneDim

end

end CarberyWright
end
end Gaussian
