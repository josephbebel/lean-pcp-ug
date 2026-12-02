import Mathlib
import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.PrekopaLeindler
import Gaussian.Anticoncentration.KLS.Maximizer
import Gaussian.Anticoncentration.KLS.Cuts
import Gaussian.Anticoncentration.KLS.OneDimDensity
import Gaussian.Anticoncentration.KLS.TiltCut

/-!
# Kannan–Lovász–Simonovits localization, exponential-needle form

Theorem 2.7 of Kannan, Lovász, Simonovits, *Isoperimetric Problems for Convex Bodies and a
Localization Lemma* (1995): for four nonnegative continuous functions `f₁ … f₄` on `ℝⁿ` and
`α, β > 0`, the product inequality `(∫ F f₁)^α (∫ F f₂)^β ≤ (∫ F f₃)^α (∫ F f₄)^β` holds for every
measurable log-concave `F` with bounded support as soon as it holds on every exponential needle
(`kls_exponential_localization`). It is proved here from the two-functional localization lemma
`exponential_needle_localization`: if `∫ F g > 0` and `∫ F h > 0`, some exponential needle gives
both `g` and `h` positive integral. That lemma takes an indecomposable maximizer
(`exists_indecomposable_maximizer`), which is either a Dirac mass or carried by a line
(`Indecomposable.dirac_or_line`), and in the line case is a multiple of an exponential needle
(`line_case_needle`).

A needle is parametrized as `t ↦ a + t • v` on `[0, L]` with a nonzero direction `v` (the
unit-speed form of the paper is recovered by rescaling `t`, `L` and `γ`; both sides are
homogeneous of degree `α + β` in the rescaling). The dimension must be positive: for `n = 0`
there is no nonzero direction, the needle hypothesis is vacuous, and the conclusion is false.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Pointwise

noncomputable section

/-- The integral of `f` over the exponential needle `t ↦ a + t • v`, `t ∈ [0, L]`, with weight
`exp (γ t)`. -/
def needleIntegral {n : ℕ} (f : (Fin n → ℝ) → ℝ) (a v : Fin n → ℝ) (γ L : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) L, f (a + t • v) * Real.exp (γ * t)

theorem IsLogConcaveFun.convex_support {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F) :
    Convex ℝ (Function.support F) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    subst this; simpa using hx
  have hx' : 0 < F x := lt_of_le_of_ne (hF.1 x) (Ne.symm hx)
  have hy' : 0 < F y := lt_of_le_of_ne (hF.1 y) (Ne.symm hy)
  have h := hF.2 x y a b ha' hb' hab
  have : 0 < F x ^ a * F y ^ b := mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)
  exact (this.trans_le h).ne'

theorem IsLogConcaveFun.concaveOn_log {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F) :
    ConcaveOn ℝ (Function.support F) (fun z => Real.log (F z)) := by
  refine ⟨hF.convex_support, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simp
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    subst this; simp
  have hx' : 0 < F x := lt_of_le_of_ne (hF.1 x) (Ne.symm hx)
  have hy' : 0 < F y := lt_of_le_of_ne (hF.1 y) (Ne.symm hy)
  have h := hF.2 x y a b ha' hb' hab
  have hpos : 0 < F x ^ a * F y ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)
  have := Real.log_le_log hpos h
  rwa [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
    Real.log_rpow hx', Real.log_rpow hy'] at this

/-- A log-concave function with bounded support is a.e. zero (degenerate support) or bounded. -/
theorem IsLogConcaveFun.null_or_bounded {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F)
    (hFb : Bornology.IsBounded (Function.support F)) :
    (∀ᵐ z ∂(volume : Measure (Fin n → ℝ)), F z = 0) ∨ ∃ M, ∀ z, F z ≤ M := by
  set K := Function.support F with hK
  by_cases hint : (interior K).Nonempty
  · right
    obtain ⟨w, hw⟩ := hint
    have hca : ContinuousAt (fun z => Real.log (F z)) w :=
      hF.concaveOn_log.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hw)
    have hwK : w ∈ K := interior_subset hw
    have hFw : 0 < F w := lt_of_le_of_ne (hF.1 w) (Ne.symm hwK)
    have hnb : ∀ᶠ z in nhds w, Real.log (F w) - 1 < Real.log (F z) :=
      hca.eventually (lt_mem_nhds (by linarith))
    obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.mp
      (hnb.and (isOpen_interior.mem_nhds hw))
    set m := Real.exp (Real.log (F w) - 1) with hm
    have hm0 : 0 < m := Real.exp_pos _
    have hmu : ∀ u, dist u w < r0 → m ≤ F u := by
      intro u hu
      obtain ⟨h1, h2⟩ := hball hu
      have hFu : 0 < F u := lt_of_le_of_ne (hF.1 u) (Ne.symm (interior_subset h2))
      exact ((Real.lt_log_iff_exp_lt hFu).mp h1).le
    obtain ⟨D, hD⟩ := hFb.subset_closedBall w
    have hD0 : 0 ≤ D := by
      have := hD hwK
      simpa using this
    set s := min (1 / 2 : ℝ) (r0 / (4 * (D + 1))) with hs
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs1 : s ≤ 1 / 2 := min_le_left _ _
    have hs2 : s ≤ r0 / (4 * (D + 1)) := min_le_right _ _
    have ht0 : 0 < 1 - s := by linarith
    refine ⟨(F w / m ^ (1 - s)) ^ (1 / s), fun x => ?_⟩
    by_cases hx : x ∈ K
    · set u : Fin n → ℝ := (1 - s)⁻¹ • (w - s • x) with hu
      have hcomb : s • x + (1 - s) • u = w := by
        rw [hu, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
      have hdist : dist u w < r0 := by
        have key : ∀ c : ℝ, c = 1 + c * s → c • (w - s • x) - w = (c * s) • (w - x) := by
          intro c hc
          calc c • (w - s • x) - w = (c - 1) • w - (c * s) • x := by module
            _ = (c * s) • w - (c * s) • x := by rw [show c - 1 = c * s by linarith]
            _ = (c * s) • (w - x) := by module
        have h1 : u - w = ((1 - s)⁻¹ * s) • (w - x) :=
          key _ (by field_simp; ring)
        rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hxw : ‖w - x‖ ≤ D := by
          rw [← dist_eq_norm, dist_comm]; simpa using hD hx
        have hinv : (1 - s)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ ht0 (by norm_num)]; linarith
        calc (1 - s)⁻¹ * s * ‖w - x‖ ≤ 2 * s * D := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hinv hs0.le) hxw (norm_nonneg _)
                (by positivity)
          _ ≤ 2 * (r0 / (4 * (D + 1))) * D := by gcongr
          _ = r0 * (D / (2 * (D + 1))) := by field_simp; ring
          _ < r0 := by
              have : D / (2 * (D + 1)) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              nlinarith
      have hlc := hF.2 x u s (1 - s) hs0 ht0 (by ring)
      rw [hcomb] at hlc
      have hFu : m ^ (1 - s) ≤ F u ^ (1 - s) :=
        Real.rpow_le_rpow hm0.le (hmu u hdist) ht0.le
      have hxpos : 0 ≤ F x := hF.1 x
      have h2 : F x ^ s * m ^ (1 - s) ≤ F w :=
        le_trans (mul_le_mul_of_nonneg_left hFu (by positivity)) hlc
      have hmp : 0 < m ^ (1 - s) := Real.rpow_pos_of_pos hm0 _
      have h3 : F x ^ s ≤ F w / m ^ (1 - s) := by rwa [le_div_iff₀ hmp]
      calc F x = (F x ^ s) ^ (1 / s) := by
            rw [← Real.rpow_mul hxpos, mul_one_div_cancel hs0.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    · have : F x = 0 := by simpa [hK, Function.mem_support] using hx
      rw [this]
      exact Real.rpow_nonneg (div_nonneg hFw.le (by positivity)) _
  · left
    have hempty : interior K = ∅ := Set.not_nonempty_iff_eq_empty.mp hint
    have hfr : K ⊆ frontier K := by
      intro x hx
      refine ⟨subset_closure hx, ?_⟩
      rw [hempty]; exact Set.notMem_empty x
    have h0 : (volume : Measure (Fin n → ℝ)) K = 0 :=
      measure_mono_null hfr (hF.convex_support.addHaar_frontier volume)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz
    simpa [hK, Function.mem_support] using hz

theorem needleIntegral_integrableOn {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (a v : Fin n → ℝ) (γ L : ℝ) :
    IntegrableOn (fun t : ℝ => f (a + t • v) * Real.exp (γ * t)) (Set.Icc 0 L) := by
  refine Continuous.integrableOn_Icc ?_
  have : Continuous fun t : ℝ => a + t • v := by fun_prop
  exact (hf.comp this).mul (by fun_prop)

theorem needleIntegral_sub_smul {n : ℕ} {f₁ f₃ : (Fin n → ℝ) → ℝ} (h₁ : Continuous f₁)
    (h₃ : Continuous f₃) (s : ℝ) (a v : Fin n → ℝ) (γ L : ℝ) :
    needleIntegral (fun x => f₁ x - s * f₃ x) a v γ L =
      needleIntegral f₁ a v γ L - s * needleIntegral f₃ a v γ L := by
  unfold needleIntegral
  rw [← integral_const_mul, ← integral_sub (needleIntegral_integrableOn h₁ a v γ L)
    ((needleIntegral_integrableOn h₃ a v γ L).const_mul s)]
  congr 1
  ext t
  ring

theorem needleIntegral_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (a v : Fin n → ℝ) (γ L : ℝ) : 0 ≤ needleIntegral f a v γ L :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => mul_nonneg (hf _) (Real.exp_pos _).le

/-- Integrability of `F * f` for log-concave `F` of bounded support, bounded above, and
continuous `f`. -/
theorem integrable_mul_continuous {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : IsLogConcaveFun F)
    (hFm : Measurable F) (hFb : Bornology.IsBounded (Function.support F)) {M : ℝ}
    (hM : ∀ z, F z ≤ M) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun x => F x * f x) := by
  obtain ⟨R, hR⟩ := hFb.subset_closedBall 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
    hf.continuousOn
  have hM0 : 0 ≤ M := (hF.1 0).trans (hM 0)
  have hint : Integrable ((Metric.closedBall (0 : Fin n → ℝ) R).indicator
      (fun _ => M * C)) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact integrableOn_const (measure_closedBall_lt_top.ne)
  refine hint.mono' (hFm.mul hf.measurable).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.1 x)]
    exact mul_le_mul (hM x) (hC x hx) (abs_nonneg _) hM0
  · have : F x = 0 := by
      by_contra hne
      exact hx (hR (Function.mem_support.mpr hne))
    rw [Set.indicator_of_notMem hx, this]
    simp

/-- A continuous integrand that is positive along the needle gives a positive needle integral. -/
theorem needleIntegral_pos_of_pos_on {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (a v : Fin n → ℝ) (γ L : ℝ) (hL : 0 < L) (hpos : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < f (a + t • v)) :
    0 < needleIntegral f a v γ L := by
  unfold needleIntegral
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hL
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr (needleIntegral_integrableOn hf a v γ L)
  · exact mul_pos (hpos t ⟨ht.1.le, ht.2.le⟩) (Real.exp_pos _)

/-- If `g p > 0` and `h p > 0`, a short needle through `p` (with `γ = 0`) has positive `g`- and
`h`-integrals. -/
theorem dirac_case_needle {n : ℕ} (hn : 0 < n) (g h : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    (hh : Continuous h) (p : Fin n → ℝ) (hgp : 0 < g p) (hhp : 0 < h p) :
    ∃ (a v : Fin n → ℝ) (γ L : ℝ), v ≠ 0 ∧ 0 ≤ L ∧ 0 < needleIntegral g a v γ L ∧
      0 < needleIntegral h a v γ L := by
  set v : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ) with hvdef
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [hvdef] at this
  have hlin : Continuous fun t : ℝ => p + t • v := by fun_prop
  have hopen : IsOpen {t : ℝ | 0 < g (p + t • v) ∧ 0 < h (p + t • v)} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (hg.comp hlin)).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (hh.comp hlin))
  have h0 : (0 : ℝ) ∈ {t : ℝ | 0 < g (p + t • v) ∧ 0 < h (p + t • v)} := by
    simp [hgp, hhp]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hL : 0 < ε / 2 := by positivity
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) (ε / 2), 0 < g (p + t • v) ∧ 0 < h (p + t • v) := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨p, v, 0, ε / 2, hv, hL.le, ?_, ?_⟩
  · exact needleIntegral_pos_of_pos_on hg p v 0 _ hL fun t ht => (hmem t ht).1
  · exact needleIntegral_pos_of_pos_on hh p v 0 _ hL fun t ht => (hmem t ht).2

/-- The normalized log-concave probability measure `F dx / ∫ F` is admissible, and integrates
continuous functions as `∫ F f / ∫ F`. -/
theorem exists_start_measure {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F)
    (hFm : Measurable F) (hFb : Bornology.IsBounded (Function.support F)) {M : ℝ}
    (hM : ∀ z, F z ≤ M) (g : (Fin n → ℝ) → ℝ)
    (hFg : 0 < ∫ x, F x * g x) :
    0 < ∫ x, F x ∧ ∃ (K : Set (Fin n → ℝ)) (μ : Measure (Fin n → ℝ)), IsCompact K ∧
      Admissible K g ((∫ x, F x * g x) / ∫ x, F x) μ ∧
      ∀ f : (Fin n → ℝ) → ℝ, Continuous f → ∫ x, f x ∂μ = (∫ x, F x * f x) / ∫ x, F x := by
  have hI1 : Integrable F := by
    simpa using integrable_mul_continuous hF hFm hFb hM (continuous_const (y := (1 : ℝ)))
  have hZ0 : 0 ≤ ∫ x, F x := integral_nonneg hF.1
  have hZ : 0 < ∫ x, F x := by
    rcases hZ0.eq_or_lt with h | h
    · exfalso
      have hae : F =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hF.1 hI1).mp h.symm
      have : ∫ x, F x * g x = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))
          (by filter_upwards [hae] with z hz; simp [hz])]
        simp
      linarith
    · exact h
  refine ⟨hZ, ?_⟩
  set Z := ∫ x, F x with hZdef
  obtain ⟨R, hR⟩ := hFb.subset_closedBall (0 : Fin n → ℝ)
  set K : Set (Fin n → ℝ) := Metric.closedBall 0 R with hKdef
  set μ0 : Measure (Fin n → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (F x)) with hμ0
  set μ : Measure (Fin n → ℝ) := ENNReal.ofReal Z⁻¹ • μ0 with hμ
  have hform : ∀ f : (Fin n → ℝ) → ℝ, ∫ x, f x ∂μ = Z⁻¹ * ∫ x, F x * f x := by
    intro f
    rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hμ0,
      integral_withDensity_eq_integral_toReal_smul (hFm.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hF.1 _)]
  have hμuniv : μ Set.univ = 1 := by
    rw [hμ, Measure.smul_apply, hμ0, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI1 (Filter.Eventually.of_forall hF.1),
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  have hKc : μ (K)ᶜ = 0 := by
    rw [hμ, Measure.smul_apply, hμ0, withDensity_apply _ (Metric.isClosed_closedBall.measurableSet.compl)]
    have : ∫⁻ x in (K)ᶜ, ENNReal.ofReal (F x) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (Metric.isClosed_closedBall.measurableSet.compl)
        (fun x hx => by
          have : F x = 0 := by
            by_contra hne
            exact hx (hR (Function.mem_support.mpr hne))
          simp [this])]
      simp
    rw [this]; simp
  refine ⟨K, μ, isCompact_closedBall _ _, ⟨⟨hμuniv⟩, hKc, ?_, ?_⟩, fun f hf => ?_⟩
  · exact (isLogConcaveMeasure_withDensity F hF hFm).smul
      (by simpa using hZ) ENNReal.ofReal_ne_top
  · rw [hform g, inv_mul_eq_div]
  · rw [hform f, inv_mul_eq_div]

theorem continuous_lineCoord {n : ℕ} (p v : Fin n → ℝ) : Continuous (lineCoord p v) := by
  unfold lineCoord; fun_prop

/-- Structure theorem for a nonatomic admissible indecomposable measure on a line: it is a positive
multiple of an exponential needle, uniformly for continuous integrands. -/
theorem line_case_needle {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hg : Continuous g) (hK : IsCompact K) {νh : Measure (Fin n → ℝ)}
    (hAdm : Admissible K g c νh) (hind : Indecomposable K g c νh) (p v : Fin n → ℝ) (hv : v ≠ 0)
    (hsupp : νh {x | ∃ τ : ℝ, x = lineMap p v τ}ᶜ = 0) (hna : ∀ x, νh {x} = 0)
    (hδ : ∫ x, (g x - c) ∂νh = 0) :
    ∃ (a' : Fin n → ℝ) (γ L C : ℝ), 0 < C ∧ 0 ≤ L ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, Continuous ψ → needleIntegral ψ a' v γ L = C * ∫ x, ψ x ∂νh := by
  have : IsProbabilityMeasure νh := hAdm.1
  set lm := lineMap p v with hlm
  set τ := lineCoord p v with hτ
  have hlm_m : Measurable lm := measurable_lineMap p v
  have hτ_m : Measurable τ := (continuous_lineCoord p v).measurable
  have hline : ∀ᵐ x ∂νh, lm (τ x) = x := by
    have := measure_eq_zero_iff_ae_notMem.mp hsupp
    filter_upwards [this] with x hx
    simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hx
    obtain ⟨σ, rfl⟩ := hx
    rw [hτ, hlm, lineCoord_lineMap p v hv]
  set ν₀ : Measure ℝ := νh.map τ with hν₀
  have h1 : νh = ν₀.map lm := by
    rw [hν₀, Measure.map_map hlm_m hτ_m]
    have : (lm ∘ τ) =ᵐ[νh] id := by filter_upwards [hline] with x hx using hx
    rw [Measure.map_congr this, Measure.map_id]
  have : IsProbabilityMeasure ν₀ := by rw [hν₀]; infer_instance
  have hlc : IsLogConcaveMeasure ν₀ :=
    (isLogConcaveMeasure_map_lineMap_iff p v hv ν₀).2 (h1 ▸ hAdm.2.2.1)
  have hna₀ : ∀ x, ν₀ {x} = 0 := by
    intro x
    rw [hν₀, Measure.map_apply hτ_m (measurableSet_singleton x)]
    refine measure_mono_null (t := {lm x} ∪ {x | ∃ τ : ℝ, x = lineMap p v τ}ᶜ) ?_
      (measure_union_null (hna _) hsupp)
    intro z hz
    by_cases hzl : ∃ σ : ℝ, z = lineMap p v σ
    · left
      obtain ⟨σ, rfl⟩ := hzl
      have : τ (lineMap p v σ) = x := hz
      rw [hτ, lineCoord_lineMap p v hv] at this
      simp [hlm, this]
    · right; exact hzl
  have hbdd : ∃ R : ℝ, ν₀ (Set.Icc (-R) R)ᶜ = 0 := by
    obtain ⟨R, hR⟩ := ((hK.image (continuous_lineCoord p v)).isBounded).subset_closedBall 0
    refine ⟨R, ?_⟩
    rw [hν₀, Measure.map_apply hτ_m (measurableSet_Icc.compl)]
    refine measure_mono_null (fun x hx => ?_) hAdm.2.1
    by_contra hxK
    apply hx
    have := hR (Set.mem_image_of_mem τ (not_not.mp hxK))
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
  obtain ⟨a, b, f, hab, hfm, hflc, hpos, hzero, hdens⟩ := exists_logConcave_density hlc hna₀ hbdd
  have hνdef : νh = ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))).map
      (lineMap p v) := by rw [h1, hdens]
  obtain ⟨k, γ, hk, hf⟩ := Indecomposable.logAffine hg hK p v hv a b hab f hfm hflc hpos hzero νh
    hνdef hAdm hind hδ
  refine ⟨lm a, γ, b - a, Real.exp (-(γ * a)) / k, by positivity, by linarith, ?_⟩
  intro ψ hψ
  -- ∫ ψ dνh in terms of the density
  have hint : ∫ x, ψ x ∂νh = k * ∫ s in Set.Ioo a b, Real.exp (γ * s) * ψ (lm s) := by
    rw [hνdef, integral_map hlm_m.aemeasurable hψ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
    have hf0 : ∀ s, (ENNReal.ofReal (f s)).toReal = f s := fun s => ENNReal.toReal_ofReal (hflc.1 s)
    simp only [hf0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a b)
      (fun s hs => by simp [hzero s hs])]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [hf s hs]
    ring
  -- the needle integral in terms of the same integral
  have hneed : needleIntegral ψ (lm a) v γ (b - a) =
      Real.exp (-(γ * a)) * ∫ s in Set.Ioo a b, Real.exp (γ * s) * ψ (lm s) := by
    unfold needleIntegral
    have hshift : ∀ t : ℝ, lm a + t • v = lm (a + t) := by
      intro t; simp [hlm, lineMap, add_smul, add_assoc]
    simp only [hshift]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hrw : ∀ t : ℝ, ψ (lm (a + t)) * Real.exp (γ * t) =
        Real.exp (-(γ * a)) * (Real.exp (γ * (a + t)) * ψ (lm (a + t))) := by
      intro t
      have : Real.exp (γ * (a + t)) = Real.exp (γ * a) * Real.exp (γ * t) := by
        rw [mul_add, Real.exp_add]
      rw [this]
      have h2 : Real.exp (-(γ * a)) * Real.exp (γ * a) = 1 := by
        rw [← Real.exp_add]; simp
      calc ψ (lm (a + t)) * Real.exp (γ * t)
          = (Real.exp (-(γ * a)) * Real.exp (γ * a)) * (ψ (lm (a + t)) * Real.exp (γ * t)) := by
            rw [h2]; ring
        _ = _ := by ring
    simp only [hrw]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun s => Real.exp (γ * s) * ψ (lm s)) a]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ioc_eq_integral_Ioo]
    simp
  rw [hneed, hint]
  field_simp

/-- Two-functional exponential-needle localization (the Fradelizi–Guédon form of the
Lovász–Simonovits localization lemma): if `F` is a measurable log-concave function with bounded
support, `g, h` are continuous and `∫ F g > 0`, `∫ F h > 0`, then there is an exponential needle
`(a, v, γ, L)` with `v ≠ 0`, `0 ≤ L` on which both `g` and `h` have positive needle integral. -/
theorem exponential_needle_localization {n : ℕ} (hn : 0 < n) (F : (Fin n → ℝ) → ℝ)
    (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F)) (g h : (Fin n → ℝ) → ℝ)
    (hg : Continuous g) (hh : Continuous h) (hFg : 0 < ∫ x, F x * g x)
    (hFh : 0 < ∫ x, F x * h x) :
    ∃ (a v : Fin n → ℝ) (γ L : ℝ), v ≠ 0 ∧ 0 ≤ L ∧ 0 < needleIntegral g a v γ L ∧
      0 < needleIntegral h a v γ L := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · exfalso
    have : ∫ x, F x * g x = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))
        (by filter_upwards [hnull] with z hz; simp [hz])]
      simp
    linarith
  obtain ⟨hZ, K, μ, hK, hμ, hform⟩ := exists_start_measure F hF hFm hFb hM g hFg
  have hc : 0 < (∫ x, F x * g x) / ∫ x, F x := div_pos hFg hZ
  obtain ⟨νh, hAdm, hmax, hdec⟩ :=
    exists_indecomposable_maximizer K hK g h hg hh _ ⟨μ, hμ⟩
  have hind : Indecomposable K g ((∫ x, F x * g x) / ∫ x, F x) νh := hdec
  have hS : 0 < ∫ x, h x ∂νh := by
    have := hmax μ hμ
    rw [hform h hh] at this
    exact lt_of_lt_of_le (div_pos hFh hZ) this
  rcases Indecomposable.dirac_or_line hAdm hg hind hK with ⟨p, hp⟩ | ⟨p, v, hv, hsupp, hna, hδ⟩
  · have hgp : (∫ x, F x * g x) / ∫ x, F x ≤ g p := by
      have := hAdm.2.2.2
      rwa [hp, integral_dirac] at this
    have hhp : 0 < h p := by rwa [hp, integral_dirac] at hS
    exact dirac_case_needle hn g h hg hh p (lt_of_lt_of_le hc hgp) hhp
  · obtain ⟨a', γ, L, C, hC, hL, hneed⟩ :=
      line_case_needle hg hK hAdm hind p v hv hsupp hna hδ
    refine ⟨a', v, γ, L, hv, hL, ?_, ?_⟩
    · rw [hneed g hg]; exact mul_pos hC (lt_of_lt_of_le hc hAdm.2.2.2)
    · rw [hneed h hh]; exact mul_pos hC hS

/-- Theorem 2.7 of Kannan–Lovász–Simonovits, direction (b) ⇒ (a): if the inequality
`(∫ f₁)^α (∫ f₂)^β ≤ (∫ f₃)^α (∫ f₄)^β` holds for the needle integrals of every exponential
needle, then it holds with `F x dx` in place of the needle measure, for every measurable
log-concave `F` with bounded support. Here `f₁ … f₄` are continuous and nonnegative,
`α, β > 0` and `0 < n`. -/
theorem kls_exponential_localization {n : ℕ} (hn : 0 < n)
    (f₁ f₂ f₃ f₄ : (Fin n → ℝ) → ℝ)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (n₁ : ∀ x, 0 ≤ f₁ x) (n₂ : ∀ x, 0 ≤ f₂ x) (n₃ : ∀ x, 0 ≤ f₃ x) (n₄ : ∀ x, 0 ≤ f₄ x)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hneedle : ∀ (a v : Fin n → ℝ), v ≠ 0 → ∀ (γ L : ℝ), 0 ≤ L →
      needleIntegral f₁ a v γ L ^ α * needleIntegral f₂ a v γ L ^ β ≤
        needleIntegral f₃ a v γ L ^ α * needleIntegral f₄ a v γ L ^ β)
    (F : (Fin n → ℝ) → ℝ) (hF : IsLogConcaveFun F) (hFm : Measurable F)
    (hFb : Bornology.IsBounded (Function.support F)) :
    (∫ x, F x * f₁ x) ^ α * (∫ x, F x * f₂ x) ^ β ≤
      (∫ x, F x * f₃ x) ^ α * (∫ x, F x * f₄ x) ^ β := by
  rcases hF.null_or_bounded hFb with hnull | ⟨M, hM⟩
  · have h0 : ∀ f : (Fin n → ℝ) → ℝ, ∫ x, F x * f x = 0 := fun f => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))
        (by filter_upwards [hnull] with z hz; simp [hz])]
      simp
    rw [h0 f₁, h0 f₂, h0 f₃, h0 f₄]
  by_contra hlt
  push Not at hlt
  have hI : ∀ {f : (Fin n → ℝ) → ℝ}, Continuous f → Integrable (fun x => F x * f x) :=
    fun hf => integrable_mul_continuous hF hFm hFb hM hf
  have hnn : ∀ {f : (Fin n → ℝ) → ℝ}, (∀ x, 0 ≤ f x) → 0 ≤ ∫ x, F x * f x :=
    fun hf => integral_nonneg fun x => mul_nonneg (hF.1 x) (hf x)
  set X := ∫ x, F x * f₁ x with hX
  set Y := ∫ x, F x * f₂ x with hY
  set U := ∫ x, F x * f₃ x with hU
  set V := ∫ x, F x * f₄ x with hV
  have hX0 : 0 ≤ X := hnn n₁
  have hY0 : 0 ≤ Y := hnn n₂
  have hU0 : 0 ≤ U := hnn n₃
  have hV0 : 0 ≤ V := hnn n₄
  have hrhs : 0 ≤ U ^ α * V ^ β := mul_nonneg (Real.rpow_nonneg hU0 _) (Real.rpow_nonneg hV0 _)
  have hXpos : 0 < X := by
    rcases hX0.eq_or_lt with h | h
    · exfalso
      rw [← h, Real.zero_rpow hα.ne', zero_mul] at hlt
      linarith
    · exact h
  have hYpos : 0 < Y := by
    rcases hY0.eq_or_lt with h | h
    · exfalso
      rw [← h, Real.zero_rpow hβ.ne', mul_zero] at hlt
      linarith
    · exact h
  -- the shift constant `s`
  set s0 : ℝ := (V / Y) ^ (β / α) with hs0
  have hs00 : 0 ≤ s0 := Real.rpow_nonneg (div_nonneg hV0 hYpos.le) _
  have hexists : ∃ s : ℝ, s0 < s ∧ s * U < X := by
    rcases hU0.eq_or_lt with hU' | hU'
    · exact ⟨s0 + 1, by linarith, by rw [← hU']; simpa using hXpos⟩
    · have hlt' : s0 < X / U := by
        have h1 : s0 ^ α = (V / Y) ^ β := by
          rw [hs0, ← Real.rpow_mul (div_nonneg hV0 hYpos.le)]
          rw [show β / α * α = β by field_simp]
        have h2 : (V / Y) ^ β < (X / U) ^ α := by
          rw [Real.div_rpow hV0 hYpos.le, Real.div_rpow hX0 hU0,
            div_lt_div_iff₀ (Real.rpow_pos_of_pos hYpos _) (Real.rpow_pos_of_pos hU' _)]
          linarith [mul_comm (X ^ α) (Y ^ β), mul_comm (V ^ β) (U ^ α)]
        have h3 : s0 ^ α < (X / U) ^ α := h1 ▸ h2
        exact (Real.rpow_lt_rpow_iff hs00 (div_nonneg hX0 hU0) hα).mp h3
      refine ⟨(s0 + X / U) / 2, by linarith, ?_⟩
      have : (s0 + X / U) / 2 < X / U := by linarith
      calc (s0 + X / U) / 2 * U < X / U * U := mul_lt_mul_of_pos_right this hU'
        _ = X := div_mul_cancel₀ _ hU'.ne'
  obtain ⟨s, hss0, hsU⟩ := hexists
  have hspos : 0 < s := lt_of_le_of_lt hs00 hss0
  have hs2 : V < s ^ (α / β) * Y := by
    have h1 : (V / Y) ^ (β / α) < s := hss0
    have h2 : V / Y < s ^ (α / β) := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hV0 hYpos.le) _) h1
        (by positivity : 0 < α / β)
      rwa [← Real.rpow_mul (div_nonneg hV0 hYpos.le),
        show β / α * (α / β) = 1 by field_simp, Real.rpow_one] at this
    rwa [div_lt_iff₀ hYpos] at h2
  -- apply the localization lemma
  set c : ℝ := s ^ (α / β) with hc
  have hg : Continuous fun x => f₁ x - s * f₃ x := h₁.sub (continuous_const.mul h₃)
  have hh : Continuous fun x => c * f₂ x - 1 * f₄ x :=
    (continuous_const.mul h₂).sub (continuous_const.mul h₄)
  have hFg : 0 < ∫ x, F x * (f₁ x - s * f₃ x) := by
    have : ∫ x, F x * (f₁ x - s * f₃ x) = X - s * U := by
      rw [hX, hU, ← integral_const_mul, ← integral_sub (hI h₁) ((hI h₃).const_mul s)]
      congr 1; ext x; ring
    rw [this]; linarith
  have hFh : 0 < ∫ x, F x * (c * f₂ x - 1 * f₄ x) := by
    have : ∫ x, F x * (c * f₂ x - 1 * f₄ x) = c * Y - 1 * V := by
      rw [hY, hV, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((hI h₂).const_mul c) ((hI h₄).const_mul 1)]
      congr 1; ext x; ring
    rw [this]; linarith
  obtain ⟨a, v, γ, L, hv, hL, hgE, hhE⟩ :=
    exponential_needle_localization hn F hF hFm hFb _ _ hg hh hFg hFh
  rw [needleIntegral_sub_smul h₁ h₃] at hgE
  have hE2 : needleIntegral (fun x => c * f₂ x) a v γ L =
      c * needleIntegral f₂ a v γ L := by
    unfold needleIntegral
    rw [← integral_const_mul]
    congr 1; ext t; ring
  have hsub : needleIntegral (fun x => c * f₂ x - 1 * f₄ x) a v γ L =
      needleIntegral (fun x => c * f₂ x) a v γ L - 1 * needleIntegral f₄ a v γ L :=
    needleIntegral_sub_smul (f₁ := fun x => c * f₂ x) (continuous_const.mul h₂) h₄ 1 a v γ L
  rw [hsub, hE2] at hhE
  set E1 := needleIntegral f₁ a v γ L
  set E2 := needleIntegral f₂ a v γ L
  set E3 := needleIntegral f₃ a v γ L
  set E4 := needleIntegral f₄ a v γ L
  have hE3 : 0 ≤ E3 := needleIntegral_nonneg n₃ a v γ L
  have hE4 : 0 ≤ E4 := needleIntegral_nonneg n₄ a v γ L
  have hE2' : 0 ≤ E2 := needleIntegral_nonneg n₂ a v γ L
  have hP : s ^ α * E3 ^ α < E1 ^ α := by
    rw [← Real.mul_rpow hspos.le hE3]
    exact Real.rpow_lt_rpow (mul_nonneg hspos.le hE3) (by linarith) hα
  have hQ : E4 ^ β < s ^ α * E2 ^ β := by
    have h1 : E4 < c * E2 := by linarith
    have h2 := Real.rpow_lt_rpow hE4 h1 hβ
    rwa [Real.mul_rpow (by positivity) hE2', hc, ← Real.rpow_mul hspos.le,
      show α / β * β = α by field_simp] at h2
  have hA : 0 ≤ s ^ α * E3 ^ α := by positivity
  have hB : 0 ≤ E4 ^ β := Real.rpow_nonneg hE4 _
  have hprod : (s ^ α * E3 ^ α) * E4 ^ β < E1 ^ α * (s ^ α * E2 ^ β) := by
    have hQpos : 0 < s ^ α * E2 ^ β := lt_of_le_of_lt hB hQ
    calc (s ^ α * E3 ^ α) * E4 ^ β ≤ (s ^ α * E3 ^ α) * (s ^ α * E2 ^ β) :=
          mul_le_mul_of_nonneg_left hQ.le hA
      _ < E1 ^ α * (s ^ α * E2 ^ β) := mul_lt_mul_of_pos_right hP hQpos
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hspos _
  have hfin : E3 ^ α * E4 ^ β < E1 ^ α * E2 ^ β := by
    have : s ^ α * (E3 ^ α * E4 ^ β) < s ^ α * (E1 ^ α * E2 ^ β) := by nlinarith
    exact lt_of_mul_lt_mul_left this hsα.le
  exact absurd (hneedle a v hv γ L hL) (not_le.mpr hfin)

end

end CarberyWright
end
end Gaussian
