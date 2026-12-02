import Gaussian.Hypercontractivity.OU.DualGeneral
import Gaussian.Hypercontractivity.Contractions

/-!
# Truncation for the dual Gaussian hypercontractive inequality

The **truncation and limiting step** for the dual Gaussian hypercontractive inequality.

`Gaussian.Hypercontractivity.OU.DualGeneral` proves

`𝔼_{s-correlated}[f(X) f(Y)] ≤ (∫ |f|^{1+s})^{2/(1+s)}`   (`gaussian_bonami_beckner_of_bdd`)

for every `s ∈ (0,1)` and every **bounded measurable** `f`. This file removes the boundedness
assumption, replacing it by `MemLp f 2 γⁿ`, which is the hypothesis of
`Gaussian.Hypercontractivity.gaussian_bonami_beckner`.

## The argument

1. **Measurable representative.** `MemLp f 2 γⁿ` only gives `AEStronglyMeasurable f`; passing to
   `hf.1.mk f` changes neither side (the right-hand side by `integral_congr_ae`, the left-hand side
   because `gaussianExpectation` factors through `MemLp.toLp`, see `gexpQuad_eq` below).
2. **Truncation.** `truncAt f k x = max (-(k+1)) (min (k+1) (f x))` is measurable, bounded by
   `k+1`, dominated by `|f|`, and converges pointwise to `f`.
3. **Bounded case.** Apply `gaussian_bonami_beckner_of_bdd` to each `truncAt f k`.
4. **Left-hand limit.** `gaussianExpectation s (u ⊗ u)` equals `gexpQuad s _ (hu.toLp u)`, where
   `gexpQuad` is the composition of two `L²`-isometries with the (continuous) inner product; and
   `(truncAt f k)` converges to `f` in `L²` by dominated convergence.
5. **Right-hand limit.** `∫ |truncAt f k|^{1+s} → ∫ |f|^{1+s}` by dominated convergence (the
   dominating function `|f|^{1+s}` is integrable because `MemLp f 2` and `1 + s ≤ 2` on a
   probability measure), and `x ↦ x^{2/(1+s)}` is continuous on `[0,∞)`.

## Integrability

Every integral appearing is of an integrable function: `MemLp f 2 γⁿ` gives `Integrable f²` and,
via `MemLp.mono_exponent`, `Integrable |f|^{1+s}`. Sanity checks: at `f = 0` both sides are `0`;
at `f = 1` both sides are `1`; at `s = 1` both sides are `∫ f²`.

## Use

`Gaussian.Hypercontractivity.gaussian_bonami_beckner` (in
`Gaussian.Hypercontractivity.BonamiBeckner`) restates `gaussian_bonami_beckner_of_memLp`.
-/

namespace Gaussian
namespace Hypercontractivity

open scoped BigOperators ENNReal InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {n : ℕ}

/-! ## Elementary facts about the clamp `max (-c) (min c ·)` -/

/-- The clamp to `[-c, c]` is bounded by `c`. -/
lemma abs_clamp_le_bound {c a : ℝ} (hc : 0 ≤ c) : |max (-c) (min c a)| ≤ c := by
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clamp to `[-c, c]` never increases the absolute value. -/
lemma abs_clamp_le {c a : ℝ} (hc : 0 ≤ c) : |max (-c) (min c a)| ≤ |a| := by
  rcases le_total c a with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hc,
      abs_of_nonneg (le_trans hc h)]
    exact h
  · rw [min_eq_right h]
    rcases le_total a (-c) with h2 | h2
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hc, abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right h2]

/-- If `|a| ≤ c` the clamp does nothing. -/
lemma clamp_eq_self {c a : ℝ} (h : |a| ≤ c) : max (-c) (min c a) = a := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

/-! ## The truncation sequence -/

/-- `truncAt f k` is `f` clamped to `[-(k+1), k+1]`. -/
def truncAt (f : (Fin n → ℝ) → ℝ) (k : ℕ) : (Fin n → ℝ) → ℝ :=
  fun x => max (-((k : ℝ) + 1)) (min ((k : ℝ) + 1) (f x))

lemma truncAt_bound_pos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity

lemma abs_truncAt_le_bound (f : (Fin n → ℝ) → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    |truncAt f k x| ≤ (k : ℝ) + 1 :=
  abs_clamp_le_bound (truncAt_bound_pos k).le

lemma abs_truncAt_le (f : (Fin n → ℝ) → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    |truncAt f k x| ≤ |f x| :=
  abs_clamp_le (truncAt_bound_pos k).le

lemma measurable_truncAt {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (truncAt f k) :=
  measurable_const.max (measurable_const.min hf)

lemma tendsto_truncAt (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Filter.Tendsto (fun k : ℕ => truncAt f k x) atTop (𝓝 (f x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |f x|
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  refine (clamp_eq_self ?_).symm
  have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

lemma memLp_truncAt {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (truncAt f k) p (_root_.gaussianPi n) :=
  MemLp.of_bound (measurable_truncAt hf k).aestronglyMeasurable ((k : ℝ) + 1)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using abs_truncAt_le_bound f k x)

/-! ## The `L²` quadratic form behind `gaussianExpectation` -/

/-- `gaussianExpectation s (u ⊗ u)` as a quadratic form on `L²(γⁿ)`: the two `L²`-isometries
`compMeasurePreserving X` and `compMeasurePreserving Y` composed with the inner product. -/
def gexpQuad (s : ℝ) (hs : s ^ 2 ≤ 1) (F : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ) : ℝ :=
  ⟪MeasureTheory.Lp.compMeasurePreserving (Gaussian.Hermite.X (n := n))
      (Gaussian.Hermite.measurePreserving_X (n := n) s) F,
    MeasureTheory.Lp.compMeasurePreserving (Gaussian.Hermite.Y (n := n))
      (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) s hs) F⟫_ℝ

/-- `gexpQuad` computes `gaussianExpectation` on `MemLp.toLp`. -/
lemma gexpQuad_eq (s : ℝ) (hs : s ^ 2 ≤ 1) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y) = gexpQuad s hs (hf.toLp f) := by
  simpa [gexpQuad] using
    Gaussian.gaussianExpectation_eq_inner_comp_of_sq_le_one (n := n) s hs f f hf hf

/-- `gexpQuad` is continuous: it is a bounded bilinear form evaluated on the diagonal. -/
lemma continuous_gexpQuad (s : ℝ) (hs : s ^ 2 ≤ 1) :
    Continuous (gexpQuad (n := n) s hs) := by
  have hX : Continuous fun F : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ =>
      MeasureTheory.Lp.compMeasurePreserving (Gaussian.Hermite.X (n := n))
        (Gaussian.Hermite.measurePreserving_X (n := n) s) F :=
    (MeasureTheory.Lp.isometry_compMeasurePreserving
      (Gaussian.Hermite.measurePreserving_X (n := n) s)).continuous
  have hY : Continuous fun F : (Fin n → ℝ) →₂[_root_.gaussianPi n] ℝ =>
      MeasureTheory.Lp.compMeasurePreserving (Gaussian.Hermite.Y (n := n))
        (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) s hs) F :=
    (MeasureTheory.Lp.isometry_compMeasurePreserving
      (Gaussian.measurePreserving_Y_of_sq_le_one (n := n) s hs)).continuous
  exact continuous_inner.comp (hX.prodMk hY)

/-! ## `L²` convergence of the truncations -/

/-- The squared `L²` norm of `MemLp.toLp` as a Bochner integral. -/
lemma norm_toLp_sq (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 (_root_.gaussianPi n)) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂(_root_.gaussianPi n) := by
  have h1 : ‖hg.toLp g‖ ^ 2 = ⟪hg.toLp g, hg.toLp g⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
  rw [h1, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  simp [hx, sq]

/-- `∫ (f_k - f)² → 0` for the truncations, by dominated convergence. -/
lemma tendsto_integral_sub_truncAt_sq {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Filter.Tendsto (fun k : ℕ => ∫ x, (truncAt f k x - f x) ^ 2 ∂(_root_.gaussianPi n)) atTop (𝓝 0) := by
  have hsq : Integrable (fun x => (f x) ^ 2) (_root_.gaussianPi n) := hf.integrable_sq
  have hbound : Integrable (fun x => 4 * (f x) ^ 2) (_root_.gaussianPi n) := hsq.const_mul 4
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => (truncAt f k x - f x) ^ 2) (_root_.gaussianPi n) := by
    intro k
    exact (((measurable_truncAt hf_meas k).sub hf_meas).pow_const 2).aestronglyMeasurable
  have hdom : ∀ k : ℕ, ∀ᵐ x ∂(_root_.gaussianPi n),
      ‖(truncAt f k x - f x) ^ 2‖ ≤ 4 * (f x) ^ 2 := by
    intro k
    refine Filter.Eventually.of_forall fun x => ?_
    have htri : |truncAt f k x - f x| ≤ |truncAt f k x| + |f x| := by
      simpa [sub_eq_add_neg] using abs_add_le (truncAt f k x) (-(f x))
    have h1 : |truncAt f k x - f x| ≤ 2 * |f x| := by
      have := abs_truncAt_le f k x
      linarith
    have h3 : ‖(truncAt f k x - f x) ^ 2‖ = |truncAt f k x - f x| ^ 2 := by
      rw [Real.norm_eq_abs, abs_pow]
    rw [h3]
    have h4 : (0 : ℝ) ≤ |truncAt f k x - f x| := abs_nonneg _
    nlinarith [abs_nonneg (f x), sq_abs (f x), h1, h4]
  have hlim : ∀ᵐ x ∂(_root_.gaussianPi n),
      Filter.Tendsto (fun k : ℕ => (truncAt f k x - f x) ^ 2) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h := ((tendsto_truncAt f x).sub (tendsto_const_nhds (x := f x))).pow 2
    simpa using h
  have := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := _root_.gaussianPi n) (F := fun k : ℕ => fun x => (truncAt f k x - f x) ^ 2)
      (f := fun _ : Fin n → ℝ => (0 : ℝ)) (fun x => 4 * (f x) ^ 2)
      hmeas hbound hdom hlim
  simpa using this

/-- The truncations converge to `f` in `L²(γⁿ)`. -/
lemma tendsto_toLp_truncAt {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Filter.Tendsto (fun k : ℕ => (memLp_truncAt hf_meas k 2).toLp (truncAt f k)) atTop
      (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ k : ℕ,
      ‖(memLp_truncAt hf_meas k 2).toLp (truncAt f k) - hf.toLp f‖
        = Real.sqrt (∫ x, (truncAt f k x - f x) ^ 2 ∂(_root_.gaussianPi n)) := by
    intro k
    have hsub : MemLp (truncAt f k - f) 2 (_root_.gaussianPi n) := (memLp_truncAt hf_meas k 2).sub hf
    have heq : (memLp_truncAt hf_meas k 2).toLp (truncAt f k) - hf.toLp f
        = hsub.toLp (truncAt f k - f) := rfl
    rw [heq]
    have hn := norm_toLp_sq (truncAt f k - f) hsub
    rw [← Real.sqrt_sq (norm_nonneg (hsub.toLp (truncAt f k - f)))]
    rw [hn]
    rfl
  refine Filter.Tendsto.congr (fun k => (key k).symm) ?_
  have hc : Filter.Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0)
  simpa [Function.comp_def] using hc.comp (tendsto_integral_sub_truncAt_sq hf_meas hf)

/-! ## Convergence of the right-hand side -/

/-- On a probability measure, `MemLp f 2` gives `Integrable |f|^{1+s}` for `0 < s ≤ 1`. -/
lemma integrable_abs_rpow_of_memLp {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Integrable (fun x => |f x| ^ (1 + s)) (_root_.gaussianPi n) := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  have hle : ENNReal.ofReal (1 + s) ≤ 2 := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmem : MemLp f (ENNReal.ofReal (1 + s)) (_root_.gaussianPi n) := hf.mono_exponent hle
  have h0 : ENNReal.ofReal (1 + s) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  have htop : ENNReal.ofReal (1 + s) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := hmem.integrable_norm_rpow h0 htop
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hpos.le] using h

/-- `∫ |f_k|^{1+s} → ∫ |f|^{1+s}` by dominated convergence. -/
lemma tendsto_integral_abs_truncAt_rpow {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Filter.Tendsto (fun k : ℕ => ∫ x, |truncAt f k x| ^ (1 + s) ∂(_root_.gaussianPi n)) atTop
      (𝓝 (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n))) := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  have hbound := integrable_abs_rpow_of_memLp hf s hs0 hs1
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => |truncAt f k x| ^ (1 + s)) (_root_.gaussianPi n) := by
    intro k
    have : Measurable (fun x => |truncAt f k x| ^ (1 + s)) :=
      (Real.continuous_rpow_const hpos.le).measurable.comp (measurable_truncAt hf_meas k).abs
    exact this.aestronglyMeasurable
  have hdom : ∀ k : ℕ, ∀ᵐ x ∂(_root_.gaussianPi n),
      ‖|truncAt f k x| ^ (1 + s)‖ ≤ |f x| ^ (1 + s) := by
    intro k
    refine Filter.Eventually.of_forall fun x => ?_
    have hnn : (0 : ℝ) ≤ |truncAt f k x| ^ (1 + s) := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_truncAt_le f k x) hpos.le
  have hlim : ∀ᵐ x ∂(_root_.gaussianPi n),
      Filter.Tendsto (fun k : ℕ => |truncAt f k x| ^ (1 + s)) atTop (𝓝 (|f x| ^ (1 + s))) := by
    refine Filter.Eventually.of_forall fun x => ?_
    exact (Real.continuousAt_rpow_const |f x| (1 + s) (Or.inr hpos.le)).tendsto.comp
      ((tendsto_truncAt f x).abs)
  exact MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := _root_.gaussianPi n) (F := fun k : ℕ => fun x => |truncAt f k x| ^ (1 + s))
    (f := fun x => |f x| ^ (1 + s)) (fun x => |f x| ^ (1 + s)) hmeas hbound hdom hlim

/-! ## The truncation theorem -/

/-- **Gaussian Bonami–Beckner (dual form) for measurable `f ∈ L²`**, every `s ∈ (0,1)`. -/
theorem gaussian_bonami_beckner_of_memLp_of_measurable (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hpos : (0 : ℝ) < 1 + s := by linarith
  -- Left-hand side: continuity of the quadratic form along `L²`-convergence.
  have hLHS : Filter.Tendsto (fun k : ℕ => Gaussian.gaussianExpectation (n := n) s
      (fun x y => truncAt f k x * truncAt f k y)) atTop
      (𝓝 (Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y))) := by
    rw [gexpQuad_eq s hs2 f hf]
    have h1 := ((continuous_gexpQuad (n := n) s hs2).tendsto (hf.toLp f)).comp
      (tendsto_toLp_truncAt hf_meas hf)
    refine h1.congr fun k => ?_
    exact (gexpQuad_eq s hs2 (truncAt f k) (memLp_truncAt hf_meas k 2)).symm
  -- Right-hand side: dominated convergence plus continuity of `x ↦ x^{2/(1+s)}`.
  have hRHS : Filter.Tendsto
      (fun k : ℕ => (∫ x, |truncAt f k x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s))) atTop
      (𝓝 ((∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)))) :=
    (Real.continuousAt_rpow_const _ (2 / (1 + s))
        (Or.inr (by positivity))).tendsto.comp
      (tendsto_integral_abs_truncAt_rpow hf_meas hf s hs0 hs1.le)
  refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => ?_)
  exact gaussian_bonami_beckner_of_bdd (n := n) s hs0 hs1 (truncAt f k)
    (measurable_truncAt hf_meas k) ((k : ℝ) + 1) (truncAt_bound_pos k) (abs_truncAt_le_bound f k)

/-- **Gaussian Bonami–Beckner (dual form), `L²` version.**

This is exactly the statement of `Gaussian.Hypercontractivity.gaussian_bonami_beckner`. -/
theorem gaussian_bonami_beckner_of_memLp (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n)) :
    Gaussian.gaussianExpectation s (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n)) ^ (2 / (1 + s)) := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  set g : (Fin n → ℝ) → ℝ := hf.aestronglyMeasurable.mk f with hg_def
  have hfg : f =ᵐ[_root_.gaussianPi n] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hg : MemLp g 2 (_root_.gaussianPi n) := hf.ae_eq hfg
  have hlhs : Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y)
      = Gaussian.gaussianExpectation (n := n) s (fun x y => g x * g y) := by
    rw [gexpQuad_eq s hs2 f hf, gexpQuad_eq s hs2 g hg, MemLp.toLp_congr hf hg hfg]
  have hrhs : (∫ x, |f x| ^ (1 + s) ∂(_root_.gaussianPi n))
      = ∫ x, |g x| ^ (1 + s) ∂(_root_.gaussianPi n) :=
    integral_congr_ae (hfg.mono fun x hx => by simp only [hx])
  rw [hlhs, hrhs]
  exact gaussian_bonami_beckner_of_memLp_of_measurable s hs0 hs1 g hg_meas hg

end

end Hypercontractivity
end Gaussian
