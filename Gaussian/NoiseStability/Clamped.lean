import Gaussian.Bivariate.MarginalTransfer
import Gaussian.NoiseStability.Clamp
import Gaussian.NoiseStability.Basic
open Finset

/-!
# Clamping and Gaussian noise stability: the `L¹` bound

The clamped square `clumpedSquare` and its Lipschitz bound, and
`gaussian_clamp_preserves_noise_L1`: if `h = f - clamp f` has `E|h| ≤ ε` and `E[h²] ≤ δ` under
the standard Gaussian, then clamping `f` to `[0, 1]` changes its noise stability by at most
`δ + 2ε`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-- The clamped square `Sq(x)`: `0` for `x ≤ 0`, `x²` for `0 ≤ x ≤ 1`, `1` for `x ≥ 1`, as in
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. It is the same function as
`clampedSq`. -/
noncomputable def clumpedSquare (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then x^2 else 1

/-- The clamped square function is 2-Lipschitz. -/
lemma clumpedSquare_lipschitz : LipschitzWith 2 clumpedSquare := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  unfold clumpedSquare
  by_cases hx0 : x ≤ 0
  · -- x ≤ 0, so f(x) = 0
    simp only [hx0, ↓reduceIte]
    by_cases hy0 : y ≤ 0
    · -- y ≤ 0, so f(y) = 0
      simp only [hy0, ↓reduceIte, sub_self, abs_zero]
      apply mul_nonneg; norm_num; exact abs_nonneg _
    · push Not at hy0
      simp only [not_le.mpr hy0, ↓reduceIte, zero_sub]
      by_cases hy1 : y ≤ 1
      · -- 0 < y ≤ 1, so f(y) = y²
        simp only [hy1, ↓reduceIte, abs_neg]
        have h1 : |y ^ 2| = y ^ 2 := abs_of_pos (sq_pos_of_pos hy0)
        rw [h1]
        have h2 : y ≤ |x - y| := by
          rw [abs_sub_comm]
          calc y = y - 0 := by ring
            _ ≤ y - x := by linarith
            _ ≤ |y - x| := le_abs_self _
        calc y ^ 2 = y * y := by ring
          _ ≤ y * 1 := by nlinarith
          _ = y := by ring
          _ ≤ 1 * |x - y| := by linarith
          _ ≤ 2 * |x - y| := by linarith [abs_nonneg (x - y)]
      · -- y > 1, so f(y) = 1
        push Not at hy1
        simp only [not_le.mpr hy1, ↓reduceIte, abs_neg, abs_one]
        have h1 : 1 ≤ |x - y| := by
          rw [abs_sub_comm]
          have : 1 < y - x := by linarith
          calc 1 ≤ y - x := le_of_lt this
            _ ≤ |y - x| := le_abs_self _
        linarith [abs_nonneg (x - y)]
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · -- 0 < x ≤ 1, so f(x) = x²
      simp only [not_le.mpr hx0, ↓reduceIte, hx1]
      by_cases hy0 : y ≤ 0
      · -- y ≤ 0, so f(y) = 0
        simp only [hy0, ↓reduceIte, sub_zero]
        have h1 : |x ^ 2| = x ^ 2 := abs_of_pos (sq_pos_of_pos hx0)
        rw [h1]
        have h2 : x ≤ |x - y| := by
          calc x = x - 0 := by ring
            _ ≤ x - y := by linarith
            _ ≤ |x - y| := le_abs_self _
        calc x ^ 2 = x * x := by ring
          _ ≤ x * 1 := by nlinarith
          _ = x := by ring
          _ ≤ 1 * |x - y| := by linarith
          _ ≤ 2 * |x - y| := by linarith [abs_nonneg (x - y)]
      · push Not at hy0
        simp only [not_le.mpr hy0, ↓reduceIte]
        by_cases hy1 : y ≤ 1
        · -- 0 < y ≤ 1: both in the quadratic region
          simp only [hy1, ↓reduceIte]
          -- |x² - y²| = |x + y| |x - y| ≤ 2|x - y| since |x + y| ≤ 2
          have h_sum_bound : |x + y| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith
          calc |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by
                rw [← abs_mul]; congr 1; ring
            _ ≤ 2 * |x - y| := by nlinarith [abs_nonneg (x - y)]
        · -- y > 1, so f(y) = 1
          push Not at hy1
          simp only [not_le.mpr hy1, ↓reduceIte]
          -- |x² - 1| ≤ 2|x - y| where 0 < x ≤ 1 < y
          have h1 : x ^ 2 ≤ 1 := by nlinarith
          have h2 : |x ^ 2 - 1| = 1 - x ^ 2 := by
            rw [abs_sub_comm, abs_of_nonneg]; linarith
          rw [h2]
          have h3 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
          have h4 : 1 + x ≤ 2 := by linarith
          have h5 : 1 - x ≤ y - x := by linarith
          have hyx_pos : 0 < y - x := by linarith
          have h6 : y - x = |x - y| := by rw [abs_sub_comm]; exact (abs_of_pos hyx_pos).symm
          calc 1 - x ^ 2 = (1 - x) * (1 + x) := h3
            _ ≤ (y - x) * 2 := by nlinarith
            _ = 2 * (y - x) := by ring
            _ = 2 * |x - y| := by rw [← h6]
    · -- x > 1, so f(x) = 1
      push Not at hx1
      simp only [not_le.mpr hx0, ↓reduceIte, not_le.mpr hx1]
      by_cases hy0 : y ≤ 0
      · -- y ≤ 0, so f(y) = 0
        simp only [hy0, ↓reduceIte, sub_zero, abs_one]
        have h1 : 1 ≤ |x - y| := by
          have : 1 < x - y := by linarith
          calc 1 ≤ x - y := le_of_lt this
            _ ≤ |x - y| := le_abs_self _
        linarith [abs_nonneg (x - y)]
      · push Not at hy0
        simp only [not_le.mpr hy0, ↓reduceIte]
        by_cases hy1 : y ≤ 1
        · -- 0 < y ≤ 1: f(y) = y², f(x) = 1
          simp only [hy1, ↓reduceIte]
          have h1 : y ^ 2 ≤ 1 := by nlinarith
          have h2 : |1 - y ^ 2| = 1 - y ^ 2 := abs_of_nonneg (by linarith)
          rw [h2]
          have h3 : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
          have h4 : 1 + y ≤ 2 := by linarith
          have h5 : 1 - y ≤ x - y := by linarith
          have hxy_pos : 0 < x - y := by linarith
          have h6 : x - y = |x - y| := (abs_of_pos hxy_pos).symm
          calc 1 - y ^ 2 = (1 - y) * (1 + y) := h3
            _ ≤ (x - y) * 2 := by nlinarith
            _ = 2 * (x - y) := by ring
            _ = 2 * |x - y| := by rw [← h6]
        · -- y > 1: both f(x) = f(y) = 1
          push Not at hy1
          simp only [not_le.mpr hy1, ↓reduceIte, sub_self, abs_zero]
          apply mul_nonneg; norm_num; exact abs_nonneg _

/-- Clamping changes noise stability by at most `δ + 2ε`, given `L¹` and `L²` bounds on the
clamping error. For `0 < ρ < 1` and measurable `f`, let `h = f - clampFunction f`; if `h` and
`h²` are integrable for the standard Gaussian, `E[|h|] ≤ ε` and `E[h²] ≤ δ`, then
`|Stab_ρ(f) - Stab_ρ(clamp f)| ≤ δ + 2ε`. This is the analytic step of
`gaussian_clamp_preserves_noise`. If `|h| ≤ η` pointwise, then `E[h²] ≤ η E[|h|]`, so one may
take `δ = ηε`.

Proof. With `g = clamp f`, write `f(X)f(Y) - g(X)g(Y) = f(X)(f(Y) - g(Y)) + g(Y)(f(X) - g(X))`.
Since `|g| ≤ 1` and `|f| ≤ |h| + 1`,
`|f(X)f(Y) - g(X)g(Y)| ≤ |h(X)||h(Y)| + |h(Y)| + |h(X)|`.
Both `X` and `Y` are standard Gaussian, so the last two terms integrate to at most `ε` each,
and by Cauchy–Schwarz `E[|h(X)||h(Y)|] ≤ E[h²] ≤ δ`. -/
lemma gaussian_clamp_preserves_noise_L1
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf_meas : Measurable f) (ε : ℝ)
    (hL1 : gaussianMean n (fun x => |f x - clampFunction f x|) ≤ ε)
    (δ : ℝ)
    (hL2 : gaussianMean n (fun x => (f x - clampFunction f x)^2) ≤ δ)
    -- Integrability of the clamping error h = f - clamp(f) w.r.t. n-dim Gaussian
    -- (implied by `L²` membership, since `L² ⊆ L¹` for a probability measure)
    (hh_int : MeasureTheory.Integrable (fun x => f x - clampFunction f x)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    -- `L²` integrability of the clamping error, for Cauchy–Schwarz
    (hh_L2 : MeasureTheory.Integrable (fun x => (f x - clampFunction f x)^2)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |gaussianNoiseStability n ρ f - gaussianNoiseStability n ρ (clampFunction f)| ≤
    δ + 2 * ε := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let g := clampFunction f
  let h := fun x => f x - g x  -- The clamping error

  have hg_meas : Measurable g := by
    unfold g clampFunction clamp01
    exact measurable_const.max (hf_meas.min measurable_const)
  have hh_meas : Measurable h := hf_meas.sub hg_meas

  -- |g| ≤ 1
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x => by
    have ⟨h0, h1⟩ := clampFunction_bounded f x
    rw [abs_le]; constructor <;> linarith

  -- |f| ≤ |h| + 1, since |g| ≤ 1
  have hf_bdd : ∀ x, |f x| ≤ |h x| + 1 := fun x => by
    calc |f x| = |h x + g x| := by simp only [h, sub_add_cancel]
      _ ≤ |h x| + |g x| := abs_add_le _ _
      _ ≤ |h x| + 1 := by linarith [hg_bdd x]

  -- Decomposition: `f(X)f(Y) - g(X)g(Y) = f(X)(f(Y)-g(Y)) + g(Y)(f(X)-g(X))`.
  have h_decomp : ∀ x y, f x * f y - g x * g y =
      f x * (f y - g y) + g y * (f x - g x) := fun x y => by ring

  -- Pointwise bound: |f(X)f(Y) - g(X)g(Y)| ≤ |h(X)||h(Y)| + |h(Y)| + |h(X)|
  have h_pointwise : ∀ x y, |f x * f y - g x * g y| ≤
      |h x| * |h y| + |h y| + |h x| := fun x y => by
    have habs_hy : 0 ≤ |h y| := abs_nonneg _
    have habs_hx : 0 ≤ |h x| := abs_nonneg _
    calc |f x * f y - g x * g y|
        = |f x * (f y - g y) + g y * (f x - g x)| := by rw [h_decomp]
      _ ≤ |f x * (f y - g y)| + |g y * (f x - g x)| := abs_add_le _ _
      _ = |f x| * |f y - g y| + |g y| * |f x - g x| := by simp only [abs_mul]
      _ ≤ |f x| * |h y| + 1 * |h x| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (le_refl _) habs_hy
          · exact mul_le_mul_of_nonneg_right (hg_bdd y) habs_hx
      _ ≤ (|h x| + 1) * |h y| + |h x| := by
          have h1 : |f x| * |h y| ≤ (|h x| + 1) * |h y| :=
            mul_le_mul_of_nonneg_right (hf_bdd x) habs_hy
          linarith
      _ = |h x| * |h y| + |h y| + |h x| := by ring

  unfold gaussianNoiseStability

  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2

  have hX_meas : Measurable X := Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hY_meas : Measurable Y := Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))

  -- g(X)g(Y) is bounded by 1, hence integrable
  have hint_gXgY : MeasureTheory.Integrable (fun xy => g (X xy) * g (Y xy)) μn := by
    apply MeasureTheory.Integrable.of_bound
        (f := fun xy => g (X xy) * g (Y xy)) (C := 1)
    · apply MeasureTheory.AEStronglyMeasurable.mul
      · exact (hg_meas.comp hX_meas).aestronglyMeasurable
      · exact (hg_meas.comp hY_meas).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro xy
      simp only [Real.norm_eq_abs]
      calc |g (X xy) * g (Y xy)| = |g (X xy)| * |g (Y xy)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (hg_bdd _) (hg_bdd _) (abs_nonneg _) (by norm_num)
        _ = 1 := by ring

  have habs_h_int : MeasureTheory.Integrable (fun x => |h x|)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    hh_int.abs

  have hint_hX : MeasureTheory.Integrable (fun xy => |h (X xy)|) μn := by
    have := integrable_comp_X_of_integrable (ρ := ρ) habs_h_int
    simpa [X] using this
  have hint_hY : MeasureTheory.Integrable (fun xy => |h (Y xy)|) μn := by
    have := integrable_comp_Y_of_integrable hρ habs_h_int
    simpa [Y] using this
  have hh_sq_int : MeasureTheory.Integrable (fun x => |h x| ^ 2)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    convert hh_L2 using 2 with x
    exact sq_abs (h x)

  have hint_hXhY : MeasureTheory.Integrable (fun xy => |h (X xy)| * |h (Y xy)|) μn := by
    -- Hölder: |h|∘X and |h|∘Y are in L²(μn), so their product is in L¹(μn)
    have habs_h_meas : Measurable (fun x => |h x|) := hh_meas.abs
    have h_memLp_X : MeasureTheory.MemLp (fun xy => |h (X xy)|) 2 μn := by
      have := memLp_two_comp_X_of_integrable_sq (ρ := ρ) hh_sq_int habs_h_meas
      change MeasureTheory.MemLp ((fun x => |h x|) ∘ X) 2 μn
      exact this
    have h_memLp_Y : MeasureTheory.MemLp (fun xy => |h (Y xy)|) 2 μn := by
      have := memLp_two_comp_Y_of_integrable_sq hρ hh_sq_int habs_h_meas
      change MeasureTheory.MemLp ((fun x => |h x|) ∘ Y) 2 μn
      exact this
    have h_prod_memLp : MeasureTheory.MemLp (fun xy => |h (X xy)| * |h (Y xy)|) 1 μn :=
      MeasureTheory.MemLp.fun_mul h_memLp_X h_memLp_Y
    exact MeasureTheory.memLp_one_iff_integrable.mp h_prod_memLp

  have hint_RHS : MeasureTheory.Integrable
      (fun xy => |h (X xy)| * |h (Y xy)| + |h (Y xy)| + |h (X xy)|) μn :=
    (hint_hXhY.add hint_hY).add hint_hX

  have hint_diff : MeasureTheory.Integrable
      (fun xy => f (X xy) * f (Y xy) - g (X xy) * g (Y xy)) μn := by
    -- domination by |h(X)||h(Y)| + |h(Y)| + |h(X)|
    apply MeasureTheory.Integrable.mono' hint_RHS
    · exact ((hf_meas.comp hX_meas).mul (hf_meas.comp hY_meas)).sub
            ((hg_meas.comp hX_meas).mul (hg_meas.comp hY_meas)) |>.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro xy
      simp only [Real.norm_eq_abs]
      exact h_pointwise (X xy) (Y xy)

  have hint_fXfY : MeasureTheory.Integrable (fun xy => f (X xy) * f (Y xy)) μn := by
    have h := hint_diff.add hint_gXgY
    have hfun : (fun xy => f (X xy) * f (Y xy)) =
        ((fun xy => f (X xy) * f (Y xy) - g (X xy) * g (Y xy)) +
          fun xy => g (X xy) * g (Y xy)) := by
      funext xy
      simp only [Pi.add_apply]
      ring
    rw [hfun]
    exact h

  calc |∫ (xy : Fin n → ℝ × ℝ), f (X xy) * f (Y xy) ∂μn -
        ∫ (xy : Fin n → ℝ × ℝ), g (X xy) * g (Y xy) ∂μn|
      ≤ ∫ (xy : Fin n → ℝ × ℝ), |f (X xy) * f (Y xy) - g (X xy) * g (Y xy)| ∂μn := by
        have h1 : ∫ (xy : Fin n → ℝ × ℝ), f (X xy) * f (Y xy) ∂μn -
                  ∫ (xy : Fin n → ℝ × ℝ), g (X xy) * g (Y xy) ∂μn =
            ∫ (xy : Fin n → ℝ × ℝ), (f (X xy) * f (Y xy) - g (X xy) * g (Y xy)) ∂μn :=
          (MeasureTheory.integral_sub hint_fXfY hint_gXgY).symm
        rw [h1]
        have h2 := MeasureTheory.norm_integral_le_integral_norm
            (f := fun xy => f (X xy) * f (Y xy) - g (X xy) * g (Y xy)) (μ := μn)
        simp only [Real.norm_eq_abs] at h2 ⊢
        exact h2
    _ ≤ ∫ (xy : Fin n → ℝ × ℝ), (|h (X xy)| * |h (Y xy)| + |h (Y xy)| + |h (X xy)|) ∂μn := by
        apply MeasureTheory.integral_mono_of_nonneg
        · apply Filter.Eventually.of_forall; intro xy; exact abs_nonneg _
        · exact hint_RHS
        · exact Filter.Eventually.of_forall (fun xy => h_pointwise (X xy) (Y xy))
    _ = ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| * |h (Y xy)| ∂μn +
        ∫ (xy : Fin n → ℝ × ℝ), |h (Y xy)| ∂μn +
        ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| ∂μn := by
        have eq1 : ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| * |h (Y xy)| + |h (Y xy)| ∂μn =
            ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| * |h (Y xy)| ∂μn +
            ∫ (xy : Fin n → ℝ × ℝ), |h (Y xy)| ∂μn :=
          MeasureTheory.integral_add hint_hXhY hint_hY
        have eq2 : ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| * |h (Y xy)| + |h (Y xy)| + |h (X xy)| ∂μn =
            ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| * |h (Y xy)| + |h (Y xy)| ∂μn +
            ∫ (xy : Fin n → ℝ × ℝ), |h (X xy)| ∂μn :=
          MeasureTheory.integral_add (hint_hXhY.add hint_hY) hint_hX
        linarith [eq1, eq2]
    _ ≤ δ + ε + ε := by
        -- Both marginals of `μn` are the standard Gaussian, so
        -- `∫ |h(X xy)| dμn = ∫ |h| dγn = gaussianMean n |h|`.
        let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        have habs_h_meas : Measurable (fun x => |h x|) := hh_meas.abs

        have int_hX_eq : ∫ xy, |h (X xy)| ∂μn = ∫ x, |h x| ∂γn := by
          have hX_ae : AEMeasurable X μn := hX_meas.aemeasurable
          have hmarg := bivariateGaussian_X_marginal n ρ
          have haesm : AEStronglyMeasurable (fun x => |h x|) (μn.map X) := by
            rw [hmarg]; exact habs_h_meas.aestronglyMeasurable
          rw [← integral_map hX_ae haesm, hmarg]

        have int_hY_eq : ∫ xy, |h (Y xy)| ∂μn = ∫ x, |h x| ∂γn := by
          have hY_ae : AEMeasurable Y μn := hY_meas.aemeasurable
          have hmarg := bivariateGaussian_Y_marginal n ρ hρ
          have haesm : AEStronglyMeasurable (fun x => |h x|) (μn.map Y) := by
            rw [hmarg]; exact habs_h_meas.aestronglyMeasurable
          rw [← integral_map hY_ae haesm, hmarg]

        have int_h_bound : ∫ x, |h x| ∂γn ≤ ε := by
          unfold gaussianMean at hL1
          exact hL1

        -- Bound the product term by Cauchy–Schwarz:
        -- ∫ |h(X)||h(Y)| ≤ √(∫ |h(X)|²) * √(∫ |h(Y)|²)
        have habs_h_sq_meas : Measurable (fun x => |h x| ^ (2 : ℝ)) :=
          habs_h_meas.pow_const _

        have int_hX_sq_eq : ∫ xy, |h (X xy)| ^ (2 : ℝ) ∂μn = ∫ x, |h x| ^ (2 : ℝ) ∂γn := by
          have hX_ae : AEMeasurable X μn := hX_meas.aemeasurable
          have hmarg := bivariateGaussian_X_marginal n ρ
          have haesm : AEStronglyMeasurable (fun x => |h x| ^ (2 : ℝ)) (μn.map X) := by
            rw [hmarg]; exact habs_h_sq_meas.aestronglyMeasurable
          rw [← integral_map hX_ae haesm, hmarg]

        have int_hY_sq_eq : ∫ xy, |h (Y xy)| ^ (2 : ℝ) ∂μn = ∫ x, |h x| ^ (2 : ℝ) ∂γn := by
          have hY_ae : AEMeasurable Y μn := hY_meas.aemeasurable
          have hmarg := bivariateGaussian_Y_marginal n ρ hρ
          have haesm : AEStronglyMeasurable (fun x => |h x| ^ (2 : ℝ)) (μn.map Y) := by
            rw [hmarg]; exact habs_h_sq_meas.aestronglyMeasurable
          rw [← integral_map hY_ae haesm, hmarg]

        -- ∫ |h|² dγn = ∫ h² dγn ≤ δ
        have int_h_sq_bound : ∫ x, |h x| ^ (2 : ℝ) ∂γn ≤ δ := by
          have h_eq : ∀ x, |h x| ^ (2 : ℝ) = (h x) ^ 2 := fun x => by
            have : |h x| ^ (2 : ℝ) = |h x| ^ (2 : ℕ) := by norm_cast
            rw [this, sq_abs]
          simp_rw [h_eq]
          unfold gaussianMean at hL2
          exact hL2

        have h_memLp_X' : MemLp (fun xy => |h (X xy)|) 2 μn := by
          have := memLp_two_comp_X_of_integrable_sq (ρ := ρ) hh_sq_int habs_h_meas
          change MemLp ((fun x => |h x|) ∘ X) 2 μn
          exact this

        have h_memLp_Y' : MemLp (fun xy => |h (Y xy)|) 2 μn := by
          have := memLp_two_comp_Y_of_integrable_sq hρ hh_sq_int habs_h_meas
          change MemLp ((fun x => |h x|) ∘ Y) 2 μn
          exact this

        -- `integral_mul_le_Lp_mul_Lq_of_nonneg` takes `MemLp` with exponent `ENNReal.ofReal p`,
        -- and `2 = ENNReal.ofReal 2`.
        have h_ofReal_2 : (2 : ENNReal) = ENNReal.ofReal 2 := by
          simp only [ENNReal.ofReal_ofNat]

        have h_memLp_X'' : MemLp (fun xy => |h (X xy)|) (ENNReal.ofReal 2) μn := by
          rw [← h_ofReal_2]; exact h_memLp_X'

        have h_memLp_Y'' : MemLp (fun xy => |h (Y xy)|) (ENNReal.ofReal 2) μn := by
          rw [← h_ofReal_2]; exact h_memLp_Y'

        -- Cauchy–Schwarz (Hölder with p = q = 2)
        have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
          Real.HolderConjugate.two_two
          (Filter.Eventually.of_forall (fun xy => abs_nonneg _))
          (Filter.Eventually.of_forall (fun xy => abs_nonneg _))
          h_memLp_X'' h_memLp_Y''

        -- `(∫ |h|²)^(1/2) * (∫ |h|²)^(1/2) = ∫ |h|²`.
        have hproduct_bound : ∫ xy, |h (X xy)| * |h (Y xy)| ∂μn ≤ δ := by
          have h_nonneg : 0 ≤ ∫ x, |h x| ^ (2 : ℝ) ∂γn := by
            apply integral_nonneg
            intro x; positivity
          have hsqrt_sq : (∫ x, |h x| ^ (2 : ℝ) ∂γn) ^ (1 / 2 : ℝ) *
              (∫ x, |h x| ^ (2 : ℝ) ∂γn) ^ (1 / 2 : ℝ) = ∫ x, |h x| ^ (2 : ℝ) ∂γn := by
            rw [← Real.rpow_add_of_nonneg h_nonneg]
            · have hhalf : (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) := by norm_num
              rw [hhalf]
              exact Real.rpow_one (∫ x, |h x| ^ (2 : ℝ) ∂γn)
            · norm_num
            · norm_num
          calc ∫ xy, |h (X xy)| * |h (Y xy)| ∂μn
              ≤ (∫ xy, |h (X xy)| ^ (2 : ℝ) ∂μn) ^ ((1 : ℝ) / 2) *
                (∫ xy, |h (Y xy)| ^ (2 : ℝ) ∂μn) ^ ((1 : ℝ) / 2) := hcs
            _ = (∫ x, |h x| ^ (2 : ℝ) ∂γn) ^ ((1 : ℝ) / 2) *
                (∫ x, |h x| ^ (2 : ℝ) ∂γn) ^ ((1 : ℝ) / 2) := by rw [int_hX_sq_eq, int_hY_sq_eq]
            _ = ∫ x, |h x| ^ (2 : ℝ) ∂γn := hsqrt_sq
            _ ≤ δ := int_h_sq_bound

        have hY_bound : ∫ xy, |h (Y xy)| ∂μn ≤ ε := by
          rw [int_hY_eq]; exact int_h_bound

        have hX_bound : ∫ xy, |h (X xy)| ∂μn ≤ ε := by
          rw [int_hX_eq]; exact int_h_bound

        linarith [hproduct_bound, hY_bound, hX_bound]
    _ = δ + 2 * ε := by ring

end Gaussian
