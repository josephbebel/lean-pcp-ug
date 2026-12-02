import Invariance.FKMW.CubeGaussian.Swap.SmoothProd
import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.IntegrabilityCore
open Finset

/-!
# The product single-swap bound with its hypotheses proved

This file proves `singleSwap_bound_poly_prod_replaceOn_moments`: the single-swap bound of
`CubeGaussian.singleSwap_bound_poly_prod_replaceOn` for product test functions
`ω ↦ ψ(p1.eval ·) * χ(p2.eval ·)`, for `0 < p0 < 1` and `C³` functions `ψ, χ` whose values and
first three derivatives are bounded, with every moment and integrability hypothesis proved. It is
the product analogue of `CubeGaussian.singleSwap_bound_poly_replaceOn_moments`.

The integrability conditions follow from the boundedness of `ψ`, `χ` and their first two
derivatives, the polynomial-growth integrability lemmas of
`Invariance.FKMW.CubeGaussian.IntegrabilityCore`, and, for the mixed terms `|B₁|²|B₂|` and
`|B₁||B₂|²`, the inequality `a²b ≤ (2/3)a³ + (1/3)b³` for `a, b ≥ 0`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-! ### A Young-type inequality for cubic moments -/

/-- For `a, b ≥ 0`, `a² b ≤ (2/3) a³ + (1/3) b³`. -/
lemma sq_mul_le_two_thirds_cube_add_one_third_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (2 : ℕ) * b ≤ (2 / 3 : ℝ) * a ^ (3 : ℕ) + (1 / 3 : ℝ) * b ^ (3 : ℕ) := by
  -- `((2/3) a^3 + (1/3) b^3) - a^2*b = (1/3) * (a-b)^2 * (2a+b) ≥ 0`.
  have hid :
      (2 / 3 : ℝ) * a ^ (3 : ℕ) + (1 / 3 : ℝ) * b ^ (3 : ℕ) - a ^ (2 : ℕ) * b
        = (1 / 3 : ℝ) * ((a - b) ^ (2 : ℕ) * (2 * a + b)) := by
    ring
  have hnonneg : 0 ≤ (1 / 3 : ℝ) * ((a - b) ^ (2 : ℕ) * (2 * a + b)) := by
    have h1 : 0 ≤ (1 / 3 : ℝ) := by positivity
    have h2 : 0 ≤ (a - b) ^ (2 : ℕ) := by
      simpa [pow_two] using sq_nonneg (a - b)
    have h3 : 0 ≤ (2 * a + b) := by nlinarith
    have h23 : 0 ≤ (a - b) ^ (2 : ℕ) * (2 * a + b) := mul_nonneg h2 h3
    exact mul_nonneg h1 h23
  have : a ^ (2 : ℕ) * b ≤ (2 / 3 : ℝ) * a ^ (3 : ℕ) + (1 / 3 : ℝ) * b ^ (3 : ℕ) := by
    linarith [hid, hnonneg]
  exact this

/-! ### Integrability helpers for the mixed quadratic cross term -/

lemma integrable_abs_polySplitB_pow_two_mul_abs_replaceOn_coord_pow_two
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (sB sX : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
        (|Lindeberg.polySplitB poly k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ)) *
          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ)))
      (μΩ (n := n) p0) := by
  have : IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  -- Avoid typeclass-search timeouts: finiteness is immediate from `μΩ univ = 1`.
  have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) p0) :=
    ⟨by simp [measure_univ]⟩
  have hB2_meas :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          |Lindeberg.polySplitB poly k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ))
        (μΩ (n := n) p0) := by
    have hm : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
      measurable_polySplitB_replaceOn (n := n) (poly := poly) (p0 := p0) (k := k) (s := sB)
    exact (hm.abs.pow_const 2).aestronglyMeasurable (μ := μΩ (n := n) p0)
  have hX2_meas :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ))
        (μΩ (n := n) p0) := by
    have hm : Measurable (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
      CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
    exact (hm.abs.pow_const 2).aestronglyMeasurable (μ := μΩ (n := n) p0)
  refine MeasureTheory.integrable_mul_of_integrable_sq (μ := μΩ (n := n) p0)
    (hf_meas := hB2_meas) (hg_meas := hX2_meas) ?_ ?_
  · have hB4 :=
      integrable_abs_polySplitB_pow_four_replaceOn (n := n) (poly := poly) (p0 := p0) hp0 hp1 (k := k) (s := sB)
    refine hB4.congr ?_
    filter_upwards with ω
    simpa using (pow_mul (|Lindeberg.polySplitB poly k (fun i =>
      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)|) 2 2)
  · have hX4 :=
      integrable_abs_pow_replaceOn_coord (n := n) (p0 := p0) hp0 hp1 (s := sX) (k := k) (m := 4)
    refine hX4.congr ?_
    filter_upwards with ω
    simpa using (pow_mul (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|) 2 2)

lemma integrable_polySplitB_mul_polySplitB_mul_replaceOn_sq
    (poly1 poly2 : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (sB sX : Finset (Fin n)) (k : Fin n) :
    Integrable (fun ω : Ω n =>
        (Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
          (Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
          (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ (2 : ℕ))
      (μΩ (n := n) p0) := by
  have : IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) p0) :=
    ⟨by simp [measure_univ]⟩
  -- Dominate by `(|B1|*|X|) * (|B2|*|X|)` and use Cauchy-Schwarz via integrable squares.
  have hsq1 :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ)) *
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ)))
        (μΩ (n := n) p0) :=
    integrable_abs_polySplitB_pow_two_mul_abs_replaceOn_coord_pow_two
      (n := n) (poly := poly1) (p0 := p0) hp0 hp1 (sB := sB) (sX := sX) (k := k)
  have hsq2 :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| ^ (2 : ℕ)) *
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω| ^ (2 : ℕ)))
        (μΩ (n := n) p0) :=
    integrable_abs_polySplitB_pow_two_mul_abs_replaceOn_coord_pow_two
      (n := n) (poly := poly2) (p0 := p0) hp0 hp1 (sB := sB) (sX := sX) (k := k)
  -- Apply `integrable_mul_of_integrable_sq` to `f = |B1|*|X|` and `g = |B2|*|X|`.
  have hf_meas :
      AEStronglyMeasurable (fun ω : Ω n =>
          |Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|)
        (μΩ (n := n) p0) := by
    have hB : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitB poly1 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
      measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := sB)
    have hX : Measurable (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
      CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
    exact (hB.abs.mul hX.abs).aestronglyMeasurable
  have hg_meas :
      AEStronglyMeasurable (fun ω : Ω n =>
          |Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|)
        (μΩ (n := n) p0) := by
    have hB : Measurable (fun ω : Ω n =>
        Lindeberg.polySplitB poly2 k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
      measurable_polySplitB_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := sB)
    have hX : Measurable (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) :=
      CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)
    exact (hB.abs.mul hX.abs).aestronglyMeasurable
  have habs_int :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|) *
            (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
              |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|))
        (μΩ (n := n) p0) := by
    -- `f^2` is `|B|^2 * |X|^2` up to a `simp`.
    refine MeasureTheory.integrable_mul_of_integrable_sq (μ := μΩ (n := n) p0)
      (hf_meas := hf_meas) (hg_meas := hg_meas) ?_ ?_
    · -- `( |B1|*|X| )^2 = |B1|^2 * |X|^2`
      refine hsq1.congr ?_
      filter_upwards with ω
      let a : ℝ :=
        |Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)|
      let b : ℝ :=
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|
      -- `(a*b)^2 = a^2*b^2`
      simpa [a, b, mul_assoc, mul_left_comm, mul_comm] using (mul_pow a b 2).symm
    · refine hsq2.congr ?_
      filter_upwards with ω
      let a : ℝ :=
        |Lindeberg.polySplitB poly2 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)|
      let b : ℝ :=
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|
      simpa [a, b, mul_assoc, mul_left_comm, mul_comm] using (mul_pow a b 2).symm
  -- Remove abs and re-associate back to the stated expression.
  refine Integrable.mono' habs_int ?_ ?_
  · have hmeas :
        Measurable (fun ω : Ω n =>
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ (2 : ℕ)) := by
      have hB1 : Measurable (fun ω : Ω n =>
          Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
        measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := sB)
      have hB2 : Measurable (fun ω : Ω n =>
          Lindeberg.polySplitB poly2 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) :=
        measurable_polySplitB_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := sB)
      have hX : Measurable (fun ω : Ω n =>
          (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ (2 : ℕ)) :=
        (CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := sX) (i := k)).pow_const 2
      simpa [Pi.mul_def, mul_assoc] using (hB1.mul (hB2.mul hX))
    exact hmeas.aestronglyMeasurable
  · filter_upwards with ω
    -- pointwise domination by absolute values
    have : ‖(Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
          (Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)) *
          (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω) ^ (2 : ℕ)‖
        ≤ (|Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|) *
          (|Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sB i ω)| *
            |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) sX k ω|) := by
      -- `‖b1*b2*x^2‖ = |b1|*|b2|*|x|^2 ≤ (|b1|*|x|) * (|b2|*|x|)`.
      simp [Real.norm_eq_abs, pow_two, mul_assoc, mul_left_comm, mul_comm]
    simpa using this

/-! ### The product single-swap bound with moments and integrability proved -/

/-- The product single-swap bound for `0 < p0 < 1`, `k ∉ s` and `C³` functions `ψ, χ` with
`|ψ^{(j)}| ≤ Aψj` (`j ≤ 2`), `|ψ'''| ≤ Mψ` and likewise for `χ`: swapping coordinate `k` of
`Z_s = replaceOn (X n p0) (Y n) s` to Gaussian changes `E[ψ(poly1(Z_s)) χ(poly2(Z_s))]` by at most
`1/6` times the expectation of
`(Mψ Aχ0 |B₁|³ + 3 Aψ2 Aχ1 |B₁|² |B₂| + 3 Aψ1 Aχ2 |B₁| |B₂|² + Aψ0 Mχ |B₂|³) ·
(|Z_s(k)|³ + |Z_{insert k s}(k)|³)`, where `Bᵢ = polySplitB polyᵢ k (Z_s)`. -/
theorem singleSwap_bound_poly_prod_replaceOn_moments
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (poly1 poly2 : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ) :
    |∫ ω,
          (ψ (poly1.eval (fun i =>
                (fun j =>
                    if j = k then
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                    else
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) *
            χ (poly2.eval (fun i =>
                (fun j =>
                    if j = k then
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                    else
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i))) ∂(μΩ (n := n) p0)
        - ∫ ω,
            (ψ (poly1.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              χ (poly2.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) ∂(μΩ (n := n) p0)|
      ≤
        (1 / 6) *
          ∫ ω,
            ((Mψ * Aχ0) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) *
                  (|Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                    |Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
              (3 * Aψ1 * Aχ2) *
                  |Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                    (|Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
            ∂(μΩ (n := n) p0) := by
  classical
  -- Basic measurability facts for the bounded factors.
  have hψ_meas : Measurable ψ := hψ.continuous.measurable
  have hχ_meas : Measurable χ := hχ.continuous.measurable
  have hderivψ_meas : Measurable (deriv ψ) := by
    have hcont : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
    exact hcont.measurable
  have hderivχ_meas : Measurable (deriv χ) := by
    have hcont : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
    exact hcont.measurable
  have hderiv2ψ_meas : Measurable (iteratedDeriv 2 ψ) := by
    have hcont : Continuous (iteratedDeriv 2 ψ) := hψ.continuous_iteratedDeriv 2 (by norm_num)
    exact hcont.measurable
  have hderiv2χ_meas : Measurable (iteratedDeriv 2 χ) := by
    have hcont : Continuous (iteratedDeriv 2 χ) := hχ.continuous_iteratedDeriv 2 (by norm_num)
    exact hcont.measurable
  have hAψ0_nonneg : 0 ≤ Aψ0 := le_trans (by positivity : (0 : ℝ) ≤ |ψ 0|) (hψ0 0)
  have hAψ1_nonneg : 0 ≤ Aψ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv ψ 0|) (hψ1 0)
  have hAψ2_nonneg : 0 ≤ Aψ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 ψ 0|) (hψ2 0)
  have hAχ0_nonneg : 0 ≤ Aχ0 := le_trans (by positivity : (0 : ℝ) ≤ |χ 0|) (hχ0 0)
  have hAχ1_nonneg : 0 ≤ Aχ1 := le_trans (by positivity : (0 : ℝ) ≤ |deriv χ 0|) (hχ1 0)
  have hAχ2_nonneg : 0 ≤ Aχ2 := le_trans (by positivity : (0 : ℝ) ≤ |iteratedDeriv 2 χ 0|) (hχ2 0)

  -- Moment hypotheses for the swapped coordinate.
  have hx1 :=
    integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hy1 := integral_replaceOn_insert_eq_zero (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
  have hx2 :=
    integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hy2 := integral_replaceOn_insert_sq_eq_one (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)

  -- Integrability: linear terms.
  have hlin1X :
      Integrable (fun ω : Ω n =>
          deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv_meas := hderivψ_meas) (A1 := Aψ1) (hderiv_bdd := hψ1)
        (sB := s) (sX := s) (k := k))
  have hlin2X :
      Integrable (fun ω : Ω n =>
          deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (ψ := χ) (hderiv_meas := hderivχ_meas) (A1 := Aχ1) (hderiv_bdd := hχ1)
        (sB := s) (sX := s) (k := k))
  have hlin1Y :
      Integrable (fun ω : Ω n =>
          deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv_meas := hderivψ_meas) (A1 := Aψ1) (hderiv_bdd := hψ1)
        (sB := s) (sX := insert k s) (k := k))
  have hlin2Y :
      Integrable (fun ω : Ω n =>
          deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_linTerm_replaceOn_of_forall_abs_le_deriv (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (ψ := χ) (hderiv_meas := hderivχ_meas) (A1 := Aχ1) (hderiv_bdd := hχ1)
        (sB := s) (sX := insert k s) (k := k))

  have hχA_int :
      Integrable (fun ω : Ω n =>
          χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_psi_polySplitA_replaceOn_of_forall_abs_le (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (ψ := χ) (hψ_meas := hχ_meas) (A0 := Aχ0) (hψ_bdd := hχ0) (s := s) (k := k))
  have hψA_int :
      Integrable (fun ω : Ω n =>
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_psi_polySplitA_replaceOn_of_forall_abs_le (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hψ_meas := hψ_meas) (A0 := Aψ0) (hψ_bdd := hψ0) (s := s) (k := k))

  -- The integrability conditions `h_int_linX`, `h_int_linY` of the single-swap bound.
  have h_int_linX :
      Integrable (fun ω : Ω n =>
          ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
        (μΩ (n := n) p0) := by
    -- term-by-term: use `hlin1X` and multiply by the bounded `χ(A2)`, etc.
    have hterm1 :
        Integrable (fun ω : Ω n =>
            (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
          (μΩ (n := n) p0) := by
      refine hlin1X.mul_bdd (c := Aχ0) ?_ ?_
      · have hA2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        exact (hχ_meas.comp hA2).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun ω => ?_)
        have : ‖χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ0 := by
          simpa [Real.norm_eq_abs] using hχ0 _
        simpa [Real.norm_eq_abs, abs_of_nonneg hAχ0_nonneg] using this
    have hterm2 :
        Integrable (fun ω : Ω n =>
            (ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))))
          (μΩ (n := n) p0) := by
      -- Re-associate to apply `mul_bdd` with bounded `ψ(A1)`.
      have hcore :
          Integrable (fun ω : Ω n =>
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)) *
                ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
            (μΩ (n := n) p0) := by
        refine hlin2X.mul_bdd (c := Aψ0) ?_ ?_
        · have hA1 : Measurable (fun ω : Ω n =>
              Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
            measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
          exact (hψ_meas.comp hA1).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have : ‖ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ0 := by
            simpa [Real.norm_eq_abs] using hψ0 _
          simpa [Real.norm_eq_abs, abs_of_nonneg hAψ0_nonneg] using this
      refine hcore.congr ?_
      filter_upwards with ω
      simp [mul_left_comm, mul_comm]
    -- Sum, then re-associate.
    have hsum : Integrable (fun ω : Ω n =>
        (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)) *
            χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)))
        (μΩ (n := n) p0) := hterm1.add hterm2
    refine hsum.congr ?_
    filter_upwards with ω
    ring

  have h_int_linY :
      Integrable (fun ω : Ω n =>
          ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)
        (μΩ (n := n) p0) := by
    -- Same proof, with `Xk` taken from the hybrid for `insert k s`.
    have hterm1 :
        Integrable (fun ω : Ω n =>
            (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
          (μΩ (n := n) p0) := by
      refine hlin1Y.mul_bdd (c := Aχ0) ?_ ?_
      · have hA2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        exact (hχ_meas.comp hA2).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun ω => ?_)
        have : ‖χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ0 := by
          simpa [Real.norm_eq_abs] using hχ0 _
        simpa [Real.norm_eq_abs, abs_of_nonneg hAχ0_nonneg] using this
    have hterm2 :
        Integrable (fun ω : Ω n =>
            (ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω))))
          (μΩ (n := n) p0) := by
      have hcore :
          Integrable (fun ω : Ω n =>
              (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)) *
                ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
            (μΩ (n := n) p0) := by
        refine hlin2Y.mul_bdd (c := Aψ0) ?_ ?_
        · have hA1 : Measurable (fun ω : Ω n =>
              Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
            measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
          exact (hψ_meas.comp hA1).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have : ‖ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ0 := by
            simpa [Real.norm_eq_abs] using hψ0 _
          simpa [Real.norm_eq_abs, abs_of_nonneg hAψ0_nonneg] using this
      refine hcore.congr ?_
      filter_upwards with ω
      ring
    have hsum : Integrable (fun ω : Ω n =>
        (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)) *
            χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω)))
        (μΩ (n := n) p0) := hterm1.add hterm2
    refine hsum.congr ?_
    filter_upwards with ω
    ring

  -- Integrability: quadratic terms.
  have hquad1X :
      Integrable (fun ω : Ω n =>
          iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv2_meas := hderiv2ψ_meas) (A2 := Aψ2) (hderiv2_bdd := hψ2)
        (sB := s) (sX := s) (k := k))
  have hquad2X :
      Integrable (fun ω : Ω n =>
          iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (ψ := χ) (hderiv2_meas := hderiv2χ_meas) (A2 := Aχ2) (hderiv2_bdd := hχ2)
        (sB := s) (sX := s) (k := k))
  have hquad1Y :
      Integrable (fun ω : Ω n =>
          iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (ψ := ψ) (hderiv2_meas := hderiv2ψ_meas) (A2 := Aψ2) (hderiv2_bdd := hψ2)
        (sB := s) (sX := insert k s) (k := k))
  have hquad2Y :
      Integrable (fun ω : Ω n =>
          iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2)
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_quadTerm_replaceOn_of_forall_abs_le_iteratedDeriv2 (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (ψ := χ) (hderiv2_meas := hderiv2χ_meas) (A2 := Aχ2) (hderiv2_bdd := hχ2)
        (sB := s) (sX := insert k s) (k := k))

  have hcrossX :
      Integrable (fun ω : Ω n =>
          (Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ))
        (μΩ (n := n) p0) :=
    integrable_polySplitB_mul_polySplitB_mul_replaceOn_sq
      (n := n) (poly1 := poly1) (poly2 := poly2) (p0 := p0) hp0 hp1 (sB := s) (sX := s) (k := k)
  have hcrossY :
      Integrable (fun ω : Ω n =>
          (Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ (2 : ℕ))
        (μΩ (n := n) p0) :=
    integrable_polySplitB_mul_polySplitB_mul_replaceOn_sq
      (n := n) (poly1 := poly1) (poly2 := poly2) (p0 := p0) hp0 hp1 (sB := s) (sX := insert k s) (k := k)

  have h_int_quadX :
      Integrable (fun ω : Ω n =>
          ((iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2) *
                χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              (2 : ℝ) *
                  (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                    (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2)) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 / 2)
        (μΩ (n := n) p0) := by
    -- term A: quad1X * bounded χ(A2)
    have htermA :
        Integrable (fun ω : Ω n =>
            (iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                  (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
          (μΩ (n := n) p0) := by
      refine hquad1X.mul_bdd (c := Aχ0) ?_ ?_
      · have hA2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        exact (hχ_meas.comp hA2).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun ω => ?_)
        have : ‖χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ0 := by
          simpa [Real.norm_eq_abs] using hχ0 _
        simpa [Real.norm_eq_abs, abs_of_nonneg hAχ0_nonneg] using this
    -- term C: quad2X * bounded ψ(A1)
    have htermC :
        Integrable (fun ω : Ω n =>
            ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                  (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2))
          (μΩ (n := n) p0) := by
      have hcore :
          Integrable (fun ω : Ω n =>
              (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                    (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2) *
                ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
            (μΩ (n := n) p0) := by
        refine hquad2X.mul_bdd (c := Aψ0) ?_ ?_
        · have hA1 : Measurable (fun ω : Ω n =>
              Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
            measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
          exact (hψ_meas.comp hA1).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have : ‖ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ0 := by
            simpa [Real.norm_eq_abs] using hψ0 _
          simpa [Real.norm_eq_abs, abs_of_nonneg hAψ0_nonneg] using this
      refine hcore.congr ?_
      filter_upwards with ω
      ring
    -- term B: bounded derivative product times `B1*B2*X^2`
    have htermB :
        Integrable (fun ω : Ω n =>
            ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                    deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
                ((Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ))))
          (μΩ (n := n) p0) := by
      -- First show integrability of `base * derivProd` using `mul_bdd`.
      have hbase :
          Integrable (fun ω : Ω n =>
              ((Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ)) *
              (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))))
            (μΩ (n := n) p0) := by
        refine hcrossX.mul_bdd (c := Aψ1 * Aχ1) ?_ ?_
        · have hA12 : Measurable (fun ω : Ω n =>
              deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) := by
            have hA1 : Measurable (fun ω : Ω n =>
                Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
              measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
            have hA2 : Measurable (fun ω : Ω n =>
                Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
              measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
            exact (hderivψ_meas.comp hA1).mul (hderivχ_meas.comp hA2)
          exact hA12.aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have h1 : ‖deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ1 := by
            simpa [Real.norm_eq_abs] using hψ1 _
          have h2 : ‖deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ1 := by
            simpa [Real.norm_eq_abs] using hχ1 _
          simpa [norm_mul] using mul_le_mul h1 h2 (by positivity) (by positivity)
      refine hbase.congr ?_
      filter_upwards with ω
      simp [mul_assoc, mul_left_comm, mul_comm]
    have hsum : Integrable (fun ω : Ω n =>
        ((iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
          (2 : ℝ) *
              (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2)) *
        (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2 / 2)
        (μΩ (n := n) p0) := by
      -- Re-express everything in terms of `htermA`, `htermB`, `htermC`.
      have hA' : Integrable (fun ω : Ω n =>
          (iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2) *
            χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
          (μΩ (n := n) p0) := htermA
      have hC' : Integrable (fun ω : Ω n =>
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2))
          (μΩ (n := n) p0) := htermC
      have hB' : Integrable (fun ω : Ω n =>
          (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
            ((Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ)))
          (μΩ (n := n) p0) := htermB
      have hsum0 : Integrable (fun ω : Ω n =>
          (iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
              +
              (((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
                    ((Lindeberg.polySplitB poly1 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      (Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ)))
                +
                ψ (Lindeberg.polySplitA poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                    (Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                      (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ 2) / 2)))
          (μΩ (n := n) p0) := (hA'.add (hB'.add hC'))
      refine hsum0.congr ?_
      filter_upwards with ω
      simp [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm]
      ring_nf
    exact hsum

  -- `h_int_quadY` is the same with coordinate `k` taken from the hybrid for `insert k s`.
  have h_int_quadY :
      Integrable (fun ω : Ω n =>
          ((iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2) *
                χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              (2 : ℝ) *
                  (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                    (deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                      Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) +
              ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) ^ 2)) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2 / 2)
        (μΩ (n := n) p0) := by
    -- Same as `h_int_quadX`, using the integrability of `hquad1Y`, `hquad2Y` and `hcrossY`.
    have htermA :
        Integrable (fun ω : Ω n =>
            (iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                  (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2) *
              χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
          (μΩ (n := n) p0) := by
      refine hquad1Y.mul_bdd (c := Aχ0) ?_ ?_
      · have hA2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        exact (hχ_meas.comp hA2).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun ω => ?_)
        have : ‖χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ0 := by
          simpa [Real.norm_eq_abs] using hχ0 _
        simpa [Real.norm_eq_abs, abs_of_nonneg hAχ0_nonneg] using this
    have htermC :
        Integrable (fun ω : Ω n =>
            ψ (Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                  (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2))
          (μΩ (n := n) p0) := by
      have hcore :
          Integrable (fun ω : Ω n =>
              (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  (Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                    (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2) *
                ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
            (μΩ (n := n) p0) := by
        refine hquad2Y.mul_bdd (c := Aψ0) ?_ ?_
        · have hA1 : Measurable (fun ω : Ω n =>
              Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
            measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
          exact (hψ_meas.comp hA1).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have : ‖ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ0 := by
            simpa [Real.norm_eq_abs] using hψ0 _
          simpa [Real.norm_eq_abs, abs_of_nonneg hAψ0_nonneg] using this
      refine hcore.congr ?_
      filter_upwards with ω
      ring
    have htermB :
        Integrable (fun ω : Ω n =>
            (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
              ((Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ (2 : ℕ)))
          (μΩ (n := n) p0) := by
      have hbase :
          Integrable (fun ω : Ω n =>
              ((Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ (2 : ℕ)) *
              (deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))))
            (μΩ (n := n) p0) := by
        refine hcrossY.mul_bdd (c := Aψ1 * Aχ1) ?_ ?_
        · have hA12 : Measurable (fun ω : Ω n =>
              deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) := by
            have hA1 : Measurable (fun ω : Ω n =>
                Lindeberg.polySplitA poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
              measurable_polySplitA_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
            have hA2 : Measurable (fun ω : Ω n =>
                Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
              measurable_polySplitA_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
            exact (hderivψ_meas.comp hA1).mul (hderivχ_meas.comp hA2)
          exact hA12.aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun ω => ?_)
          have h1 : ‖deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aψ1 := by
            simpa [Real.norm_eq_abs] using hψ1 _
          have h2 : ‖deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))‖ ≤ Aχ1 := by
            simpa [Real.norm_eq_abs] using hχ1 _
          simpa [norm_mul] using mul_le_mul h1 h2 (by positivity) (by positivity)
      refine hbase.congr ?_
      filter_upwards with ω
      simp [mul_assoc, mul_left_comm, mul_comm]
    have hsum0 : Integrable (fun ω : Ω n =>
        (iteratedDeriv 2 ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
              (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2) *
          χ (Lindeberg.polySplitA poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
          +
            ((deriv ψ (Lindeberg.polySplitA poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                deriv χ (Lindeberg.polySplitA poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) *
              ((Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ (2 : ℕ)))
          +
          ψ (Lindeberg.polySplitA poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
            (iteratedDeriv 2 χ (Lindeberg.polySplitA poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
              (Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ^ 2 *
                (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) ^ 2) / 2))
      (μΩ (n := n) p0) := ((htermA.add htermB).add htermC)
    refine hsum0.congr ?_
    filter_upwards with ω
    simp [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm]

  -- Integrability of the right-hand side: `|B|³ · (|x|³ + |y|³)` and algebraic domination.
  have h_int_B1 :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn (n := n) (poly := poly1)
        (p0 := p0) hp0 hp1 (k := k) (s := s))
  have h_int_B2 :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := by
    simpa [μΩ] using
      (integrable_polySplitB_pow_three_mul_abs_coord_add_replaceOn (n := n) (poly := poly2)
        (p0 := p0) hp0 hp1 (k := k) (s := s))

  -- The mixed terms are dominated by the cubic terms via
  -- `sq_mul_le_two_thirds_cube_add_one_third_cube`.
  have h_int_mix12 :
      Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
            |Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := by
    -- Dominate by `(2/3)*|B1|^3*Z + (1/3)*|B2|^3*Z`.
    have hmajor :
        Integrable (fun ω : Ω n =>
            ((2 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (1 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
          (μΩ (n := n) p0) := by
      -- Expand and use `h_int_B1/h_int_B2`.
      have h1 : Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := h_int_B1
      have h2 : Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := h_int_B2
      -- linear combination
      have : Integrable (fun ω : Ω n =>
          (2 / 3 : ℝ) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
            +
            (1 / 3 : ℝ) *
              ((|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))))
        (μΩ (n := n) p0) := (h1.const_mul (2 / 3)).add (h2.const_mul (1 / 3))
      refine this.congr ?_
      filter_upwards with ω
      ring
    refine Integrable.mono' hmajor ?_ ?_
    · -- measurability of the mixed term
      have hmeas :
          Measurable (fun ω : Ω n =>
              (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                |Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))) := by
        have hB1 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
        have hB2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        have hx : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k)
        have hy : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k)
        have hZ : Measurable (fun ω : Ω n =>
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) :=
          (hx.abs.pow_const 3).add (hy.abs.pow_const 3)
        simpa [Pi.mul_def, mul_assoc] using ((hB1.pow_const 2).mul ((hB2.abs).mul hZ))
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      have ha : 0 ≤ |Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| := by positivity
      have hb : 0 ≤ |Lindeberg.polySplitB poly2 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| := by positivity
      have hsq :
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (2 : ℕ) *
              |Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|
            ≤ (2 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (3 : ℕ)
              + (1 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (3 : ℕ) := by
        simpa using
          (sq_mul_le_two_thirds_cube_add_one_third_cube (a := |Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|)
            (b := |Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ha hb)
      have hZ_nonneg :
          0 ≤ ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        positivity
      have := mul_le_mul_of_nonneg_right hsq hZ_nonneg
      -- clean up norms: everything is nonnegative.
      have hL_nonneg :
          0 ≤
              (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                  |Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        positivity
      have hnorm :
          ‖(|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                |Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))‖ =
            (|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                |Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        exact Real.norm_of_nonneg hL_nonneg
      have hZ_nonneg' :
          0 ≤ (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) + |Y n k ω| ^ (3 : ℕ) := by
        positivity
      simpa [hnorm, abs_of_nonneg hZ_nonneg', mul_assoc, mul_left_comm, mul_comm] using this

  -- Symmetric mixed term `|B1|*|B2|^2`.
  have h_int_mix21 :
      Integrable (fun ω : Ω n =>
          |Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
            (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := by
    -- Same argument as `h_int_mix12`, but with the roles of `poly1` and `poly2` swapped.
    have hmajor :
        Integrable (fun ω : Ω n =>
            ((2 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (1 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
          (μΩ (n := n) p0) := by
      have h1 : Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := h_int_B2
      have h2 : Integrable (fun ω : Ω n =>
          (|Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
        (μΩ (n := n) p0) := h_int_B1
      have : Integrable (fun ω : Ω n =>
          (2 / 3 : ℝ) *
              ((|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
            +
            (1 / 3 : ℝ) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))))
        (μΩ (n := n) p0) := (h1.const_mul (2 / 3)).add (h2.const_mul (1 / 3))
      refine this.congr ?_
      filter_upwards with ω
      ring
    refine Integrable.mono' hmajor ?_ ?_
    · have hmeas :
          Measurable (fun ω : Ω n =>
              |Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))) := by
        have hB1 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly1 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly1) (p0 := p0) (k := k) (s := s)
        have hB2 : Measurable (fun ω : Ω n =>
            Lindeberg.polySplitB poly2 k (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) :=
          measurable_polySplitB_replaceOn (n := n) (poly := poly2) (p0 := p0) (k := k) (s := s)
        have hx : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k)
        have hy : Measurable (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω) :=
          CubeGaussian.measurable_replaceOn (n := n) (p0 := p0) (s := insert k s) (i := k)
        have hZ : Measurable (fun ω : Ω n =>
            (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) :=
          (hx.abs.pow_const 3).add (hy.abs.pow_const 3)
        simpa [Pi.mul_def, mul_assoc, mul_left_comm, mul_comm] using (hB1.abs.mul ((hB2.pow_const 2).mul hZ))
      exact hmeas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      have ha : 0 ≤ |Lindeberg.polySplitB poly2 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| := by positivity
      have hb : 0 ≤ |Lindeberg.polySplitB poly1 k (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| := by positivity
      have hsq :
          (|Lindeberg.polySplitB poly2 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (2 : ℕ) *
              |Lindeberg.polySplitB poly1 k (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|
            ≤ (2 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (3 : ℕ)
              + (1 / 3 : ℝ) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ^ (3 : ℕ) := by
        simpa using
          (sq_mul_le_two_thirds_cube_add_one_third_cube
            (a := |Lindeberg.polySplitB poly2 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|)
            (b := |Lindeberg.polySplitB poly1 k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)|) ha hb)
      have hZ_nonneg :
          0 ≤ ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        positivity
      have := mul_le_mul_of_nonneg_right hsq hZ_nonneg
      have hL_nonneg :
          0 ≤
              (|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                  |Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        positivity
      have hnorm :
          ‖(|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                |Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))‖ =
            (|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                |Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))) := by
        exact Real.norm_of_nonneg hL_nonneg
      have hZ_nonneg' :
          0 ≤ (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) + |Y n k ω| ^ (3 : ℕ) := by
        positivity
      simpa [hnorm, abs_of_nonneg hZ_nonneg', mul_assoc, mul_left_comm, mul_comm] using this

  have h_int_rhs :
      Integrable (fun ω : Ω n =>
        (((Mψ * Aχ0) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) *
                  (|Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                    |Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
              (3 * Aψ1 * Aχ2) *
                  |Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                    (|Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
            ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
              (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))))
        (μΩ (n := n) p0) := by
    -- Each summand is a scalar multiple of an integrable term.
    have h1 : Integrable (fun ω : Ω n =>
        ((Mψ * Aχ0) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))))
        (μΩ (n := n) p0) := (h_int_B1.const_mul (Mψ * Aχ0)).congr (by
          filter_upwards with ω; ring)
    have h4 : Integrable (fun ω : Ω n =>
        ((Aψ0 * Mχ) *
              ((|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))))
        (μΩ (n := n) p0) := (h_int_B2.const_mul (Aψ0 * Mχ)).congr (by
          filter_upwards with ω; ring)
    have h2 : Integrable (fun ω : Ω n =>
        ((3 * Aψ2 * Aχ1) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                  |Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))))
        (μΩ (n := n) p0) := (h_int_mix12.const_mul (3 * Aψ2 * Aχ1)).congr (by
          filter_upwards with ω; ring)
    have h3 : Integrable (fun ω : Ω n =>
        ((3 * Aψ1 * Aχ2) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))))
        (μΩ (n := n) p0) := (h_int_mix21.const_mul (3 * Aψ1 * Aχ2)).congr (by
          filter_upwards with ω; ring)
    -- Add them and re-associate to match.
    have hsum : Integrable (fun ω : Ω n =>
        (Mψ * Aχ0) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
          +
          (3 * Aψ2 * Aχ1) *
              ((|Lindeberg.polySplitB poly1 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                  |Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
          +
          (3 * Aψ1 * Aχ2) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ))))
          +
          (Aψ0 * Mχ) *
              ((|Lindeberg.polySplitB poly2 k (fun i =>
                    LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))))
        (μΩ (n := n) p0) := ((h1.add h2).add h3).add h4
    refine hsum.congr ?_
    filter_upwards with ω
    ring

  -- Apply `singleSwap_bound_poly_prod_replaceOn` with the hypotheses proved above.
  exact
    (singleSwap_bound_poly_prod_replaceOn (n := n) (p0 := p0) (hp0 := hp0.le) (hp1 := hp1.le)
      (poly1 := poly1) (poly2 := poly2) (k := k) (s := s) (hk := hk)
      (hψ := hψ) (hχ := hχ)
      (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
      (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
      (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
      (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3)
      (hx1 := hx1) (hy1 := hy1) (hx2 := hx2) (hy2 := hy2)
      (h_int_rhs := h_int_rhs) (h_int_linX := h_int_linX) (h_int_linY := h_int_linY)
      (h_int_quadX := h_int_quadX) (h_int_quadY := h_int_quadY))

end CubeGaussian

end
