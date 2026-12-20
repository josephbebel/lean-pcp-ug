import Hardness.BhangaleKhot.AKS.IndependentSet
import Gaussian.Bivariate.Marginal
import Gaussian.Borell.J.FDeriv
import Gaussian.Borell.J.ContinuousAtBoundary
import Invariance.Mossel.MIST.Recursive.Bound
import Invariance.Mossel.GaussianThreshold.ListMonotone
import Invariance.Mossel.GaussianThreshold.Perfect
import Invariance.Mossel.GaussianThreshold.Independent

/-!
# The AKS threshold `Γ_{-p/(1-p)}` as Mossel's lower threshold stability

`IndependentSet.aksGamma p β = J(β, β; -p/(1-p))` is Borell's `Γ` at the *negative* correlation of
the pair distribution `𝒟_p` of the Austrin–Khot–Safra (AKS) graph (§4 of Bhangale–Khot,
*UG-hardness to NP-hardness by Losing Half*).  Mossel's majority-is-stablest theorem bounds noise
stability from below by `stabThrMin₂ ρ μ ν = μ - J(μ, 1 - ν; ρ)` at the *nonnegative* correlation
`ρ = p/(1-p)`.  This file connects the two and proves the analytic facts the soundness proof uses.

* `bivariateGaussian_neg`: flipping the sign of the second coordinate maps `𝒩_ρ` to `𝒩_{-ρ}`.
* `borellJ_neg_eq`: the reflection identity `J(β, β; -ρ) = β - J(β, 1 - β; ρ)` on `(0, 1)`.
* `aksGamma_eq_aksLambda`: `aksGamma p β = aksLambda (p/(1-p)) β`, where
  `aksLambda r μ := stabThrMin₂ r μ μ`, on all of `[0, 1]`.
* `aksLambda_convexOn`: `μ ↦ aksLambda r μ` is convex on `[0, 1]` for `0 ≤ r ≤ 1`; for
  `0 < r < 1` its derivative is `2 Φ(√((1+r)/(1-r)) Φ⁻¹(μ))`, which is increasing, and the
  endpoints `r = 0` (`μ²`) and `r = 1` (`max 0 (2μ - 1)`) are treated separately.
* `aksLambda_mono`, `aksLambda_mem_Icc`: `Λ_r` is monotone in `μ` and takes values in `[0, 1]`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Hardness.BhangaleKhot.IndependentSet
open Gaussian

/-! ## The sign flip of the second coordinate -/

/-- The sign flip of the second coordinate. -/
def flipSnd (q : ℝ × ℝ) : ℝ × ℝ := (q.1, -q.2)

theorem measurable_flipSnd : Measurable flipSnd := by
  unfold flipSnd; fun_prop

theorem flipSnd_comp_gaussianCoupling (ρ : ℝ) :
    flipSnd ∘ gaussianCoupling ρ = gaussianCoupling (-ρ) ∘ flipSnd := by
  funext q
  simp only [Function.comp_apply, flipSnd, gaussianCoupling_apply, neg_sq]
  ext <;> simp; ring

/-- `(X, -Y)` is a standard Gaussian pair of correlation `-ρ`. -/
theorem bivariateGaussian_neg (ρ : ℝ) :
    bivariateGaussian (-ρ) = (bivariateGaussian ρ).map flipSnd := by
  have hflip : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map flipSnd
      = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have : flipSnd = Prod.map id (fun x : ℝ => -x) := rfl
    rw [this, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  unfold bivariateGaussian
  rw [Measure.map_map measurable_flipSnd (gaussianCoupling ρ).measurable,
    flipSnd_comp_gaussianCoupling,
    ← Measure.map_map (gaussianCoupling (-ρ)).measurable measurable_flipSnd, hflip]

/-! ## The reflection identity -/

/-- `Pr[X ≤ a]` under the standard bivariate Gaussian. -/
theorem bivariateGaussian_real_Iic_univ (ρ : ℝ) (a : ℝ) :
    (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.univ) = stdNormalCDF a := by
  have h := bivariateGaussian_fst_marginal ρ
  rw [Measure.real, Set.prod_univ, ← Measure.fst_apply measurableSet_Iic, h]
  unfold stdNormalCDF
  rw [cdf_eq_real]
  rfl

/-- The second coordinate has no atoms (`|ρ| ≤ 1`). -/
theorem bivariateGaussian_real_prod_singleton (ρ : ℝ) (hρ : |ρ| ≤ 1) (s : Set ℝ) (b : ℝ) :
    (bivariateGaussian ρ) (s ×ˢ {b}) = 0 := by
  refine measure_mono_null (Set.prod_mono (Set.subset_univ s) le_rfl) ?_
  have h := bivariateGaussian_snd_marginal ρ hρ
  rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_singleton b), h]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton (a := b))

/-- **Reflection identity.**  `J(β, β; -ρ) = β - J(β, 1 - β; ρ)` for `β ∈ (0, 1)`, `|ρ| ≤ 1`. -/
theorem borellJ_neg_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    borellJ β β (-ρ) = β - borellJ β (1 - β) ρ := by
  have hb0' : ¬ (β ≤ 0 ∨ β ≤ 0) := by push_neg; exact ⟨hβ0, hβ0⟩
  have hc0 : ¬ (β ≤ 0 ∨ 1 - β ≤ 0) := by push_neg; constructor <;> linarith
  unfold borellJ
  rw [if_neg hb0', if_neg (by push_neg; intro h; linarith), if_neg (by linarith),
    if_neg (by linarith), if_neg hc0, if_neg (by push_neg; intro h; linarith),
    if_neg (by linarith), if_neg (by linarith), stdNormalQuantile_one_sub β hβ0 hβ1]
  set t := stdNormalQuantile β
  have hΦ : stdNormalCDF t = β := stdNormalQuantile_spec β hβ0 hβ1
  -- the flip
  have hL : (bivariateGaussian (-ρ)).real (Set.Iic t ×ˢ Set.Iic t)
      = (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Ici (-t)) := by
    rw [bivariateGaussian_neg, Measure.real, Measure.map_apply measurable_flipSnd
      (measurableSet_Iic.prod measurableSet_Iic)]
    congr 2
    ext q
    simp [flipSnd, neg_le]
  -- the split of `{X ≤ t}` along `Y = -t`
  have hsplit : (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Ici (-t))
      + (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Iio (-t))
      = (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.univ) := by
    rw [← measureReal_union]
    · congr 1
      ext q
      simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ici, Set.mem_Iio,
        Set.mem_univ, and_true]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        rcases le_or_gt (-t) q.2 with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
    · rw [Set.disjoint_left]
      rintro q ⟨-, h1⟩ ⟨-, h2⟩
      exact absurd (Set.mem_Ici.1 h1) (not_le.2 (Set.mem_Iio.1 h2))
    · exact measurableSet_Iic.prod measurableSet_Iio
  have hnull : (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Iio (-t))
      = (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Iic (-t)) := by
    have hu : Set.Iic t ×ˢ Set.Iic (-t)
        = Set.Iic t ×ˢ Set.Iio (-t) ∪ Set.Iic t ×ˢ {-t} := by
      rw [← Set.prod_union, Set.Iio_union_right]
    have hN := bivariateGaussian_real_prod_singleton ρ hρ (Set.Iic t) (-t)
    have heq : (bivariateGaussian ρ) (Set.Iic t ×ˢ Set.Iio (-t) ∪ Set.Iic t ×ˢ {-t})
        = (bivariateGaussian ρ) (Set.Iic t ×ˢ Set.Iio (-t)) :=
      le_antisymm ((measure_union_le _ _).trans (by rw [hN, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hu, Measure.real, Measure.real, heq]
  rw [hL]
  have hU := bivariateGaussian_real_Iic_univ ρ t
  linarith

/-! ## `aksGamma` as Mossel's lower threshold stability -/

/-- `Λ_r(μ) := StabThrmin₂(r; μ, μ) = μ - J(μ, 1 - μ; r)`. -/
def aksLambda (r μ : ℝ) : ℝ := Invariance.Mossel.stabThrMin₂ r μ μ

theorem abs_div_one_sub_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : |p / (1 - p)| ≤ 1 := by
  have hq : 0 < 1 - p := by linarith
  rw [abs_of_nonneg (div_nonneg h0 hq.le), div_le_one hq]
  linarith

/-- **`Γ_{-p/(1-p)} = Λ_{p/(1-p)}` on `[0, 1]`**, for `0 ≤ p ≤ 1/2`. -/
theorem aksGamma_eq_aksLambda {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : aksGamma p β = aksLambda (p / (1 - p)) β := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ0'
  · simp [aksGamma, aksLambda, borelGamma, borellJ, Invariance.Mossel.stabThrMin₂]
  rcases eq_or_lt_of_le hβ1 with rfl | hβ1'
  · simp [aksGamma, aksLambda, borelGamma, borellJ, Invariance.Mossel.stabThrMin₂]
  · unfold aksGamma aksLambda borelGamma Invariance.Mossel.stabThrMin₂
    exact borellJ_neg_eq hβ0' hβ1' _ (abs_div_one_sub_le_one h0 h1)

/-! ## Convexity of `Λ_r` -/

/-- The derivative of `Λ_r` on `(0, 1)`, for `0 < r < 1`. -/
theorem aksLambda_hasDerivAt {r μ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    HasDerivAt (aksLambda r)
      (2 * stdNormalCDF ((1 + r) * stdNormalQuantile μ / Real.sqrt (1 - r ^ 2))) μ := by
  have hr : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  have hJ := Gaussian.borellJ_hasFDerivAt μ (1 - μ) r hr ⟨hμ0, hμ1⟩ ⟨by linarith, by linarith⟩
  have hγ : HasDerivAt (fun x : ℝ => (x, 1 - x)) ((1 : ℝ), (0 : ℝ) - 1) μ :=
    (hasDerivAt_id μ).prodMk ((hasDerivAt_const μ (1 : ℝ)).sub (hasDerivAt_id μ))
  have hcomp := hJ.comp_hasDerivAt μ hγ
  have h : HasDerivAt (fun x => x - borellJ x (1 - x) r) _ μ := (hasDerivAt_id μ).sub hcomp
  show HasDerivAt (fun x => x - borellJ x (1 - x) r) _ μ
  refine h.congr_deriv ?_
  rw [stdNormalQuantile_one_sub μ hμ0 hμ1]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, id]
  set t := stdNormalQuantile μ
  set c := Real.sqrt (1 - r ^ 2)
  have h1 : (-t - r * t) / c = -((1 + r) * t / c) := by ring
  have h2 : (t - r * -t) / c = (1 + r) * t / c := by ring
  rw [h1, h2, stdNormalCDF_neg]
  ring

theorem aksLambda_continuousOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (aksLambda r) (Set.Icc 0 1) := by
  intro μ hμ
  have hJ := Gaussian.borellJ_continuousAt_Icc μ (1 - μ) r ⟨hμ.1, hμ.2⟩
    ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ ⟨hr0, hr1⟩
  have hγ : ContinuousAt (fun x : ℝ => (x, 1 - x)) μ :=
    continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id)
  have h : ContinuousAt (fun x => x - borellJ x (1 - x) r) μ :=
    continuousAt_id.sub (ContinuousAt.comp (f := fun x : ℝ => (x, 1 - x)) hJ hγ)
  exact h.continuousWithinAt

/-- **`Λ_r` is convex on `[0, 1]`** for `0 ≤ r ≤ 1`. -/
theorem aksLambda_convexOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 1) (aksLambda r) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · -- `Λ_0(μ) = μ²`
    have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x ^ 2) :=
      (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
    refine hc.congr fun μ hμ => ?_
    show μ ^ 2 = Invariance.Mossel.stabThrMin₂ 0 μ μ
    rw [Invariance.Mossel.stabThrMin₂_zero ⟨hμ.1, hμ.2⟩ ⟨hμ.1, hμ.2⟩]; ring
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · -- `Λ_1(μ) = max 0 (2μ - 1)`
    have haff : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => 2 * x - 1) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this; nlinarith
    have hc := (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)).sup haff
    refine hc.congr fun μ hμ => ?_
    show max 0 (2 * μ - 1) = Invariance.Mossel.stabThrMin₂ 1 μ μ
    rw [Invariance.Mossel.stabThrMin₂_one μ μ ⟨hμ.1, hμ.2⟩ ⟨hμ.1, hμ.2⟩]; ring_nf
  · refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (aksLambda_continuousOn hr0' hr1') ?_ ?_
    · rw [interior_Icc]
      intro μ hμ
      exact (aksLambda_hasDerivAt hr0' hr1' hμ.1 hμ.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha b hb hab
      rw [(aksLambda_hasDerivAt hr0' hr1' ha.1 ha.2).deriv,
        (aksLambda_hasDerivAt hr0' hr1' hb.1 hb.2).deriv]
      have hq := stdNormalQuantile_monotone_on a b ha.1 ha.2 hb.1 hb.2 hab
      have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      have hmono : (1 + r) * stdNormalQuantile a / Real.sqrt (1 - r ^ 2)
          ≤ (1 + r) * stdNormalQuantile b / Real.sqrt (1 - r ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by linarith)) hs.le
      have := stdNormalCDF_strictMono.monotone hmono
      linarith

/-! ## Range and monotonicity -/

theorem aksLambda_mem_Icc {r μ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    0 ≤ aksLambda r μ ∧ aksLambda r μ ≤ 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · show 0 ≤ Invariance.Mossel.stabThrMin₂ 0 μ μ ∧ Invariance.Mossel.stabThrMin₂ 0 μ μ ≤ 1
    rw [Invariance.Mossel.stabThrMin₂_zero ⟨hμ0, hμ1⟩ ⟨hμ0, hμ1⟩]
    constructor <;> nlinarith
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · show 0 ≤ Invariance.Mossel.stabThrMin₂ 1 μ μ ∧ Invariance.Mossel.stabThrMin₂ 1 μ μ ≤ 1
    rw [Invariance.Mossel.stabThrMin₂_one μ μ ⟨hμ0, hμ1⟩ ⟨hμ0, hμ1⟩]
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · exact Invariance.Mossel.FiniteProbabilityMass.stabThrMin₂_mem_Icc ⟨hr0', hr1'⟩ ⟨hμ0, hμ1⟩ ⟨hμ0, hμ1⟩

theorem aksLambda_mono {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) : aksLambda r a ≤ aksLambda r b := by
  have ha1 : a ≤ 1 := hab.trans hb1
  have hb0 : 0 ≤ b := ha0.trans hab
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · show Invariance.Mossel.stabThrMin₂ 0 a a ≤ Invariance.Mossel.stabThrMin₂ 0 b b
    rw [Invariance.Mossel.stabThrMin₂_zero ⟨ha0, ha1⟩ ⟨ha0, ha1⟩,
      Invariance.Mossel.stabThrMin₂_zero ⟨hb0, hb1⟩ ⟨hb0, hb1⟩]
    nlinarith
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · show Invariance.Mossel.stabThrMin₂ 1 a a ≤ Invariance.Mossel.stabThrMin₂ 1 b b
    rw [Invariance.Mossel.stabThrMin₂_one a a ⟨ha0, ha1⟩ ⟨ha0, ha1⟩,
      Invariance.Mossel.stabThrMin₂_one b b ⟨hb0, hb1⟩ ⟨hb0, hb1⟩]
    exact max_le_max le_rfl (by linarith)
  · calc aksLambda r a = Invariance.Mossel.stabThrMin₂ r a a := rfl
      _ ≤ Invariance.Mossel.stabThrMin₂ r b a :=
          Invariance.Mossel.FiniteProbabilityMass.stabThrMin₂_monotone_first ⟨hr0', hr1'⟩ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ⟨ha0, ha1⟩ hab
      _ ≤ Invariance.Mossel.stabThrMin₂ r b b := Invariance.Mossel.FiniteProbabilityMass.stabThrMin₂_monotone_second ⟨hr0', hr1'⟩ hab

end Hardness.BhangaleKhot.IndependentSet
