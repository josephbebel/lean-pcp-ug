import Invariance.FKMW.PolySplit.Fourth.OneStepCore
import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.Moments.Higher
import Invariance.FKMW.CubeGaussian.Moments.Integrable
open Finset

/-!
# One-coordinate fourth-moment inequality for `replaceOn` at general `p`

This file specializes `CubeGaussian.integral_abs_add_mul_pow_four_le_integral_sq_add_K_mul_sq_core`
to the case where `X` is one coordinate of `LindebergTelescope.replaceOn`, which is a standard
Gaussian if the coordinate has been replaced and a standardized `p`-biased bit otherwise.

For `p ≠ 1/2` the standardized Bernoulli coordinate has nonzero third moment, so we bound `|E X³|`
and `E X⁴` by quantities `replaceOnThirdMomentBound p` and `replaceOnFourthMomentBound p` that
hold for both kinds of coordinate, and choose the constant `K = replaceOnK p` accordingly.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-- A bound on `|E X³|` for one `replaceOn` coordinate: `|E X³|` of the standardized `p`-biased
bit (the Gaussian third moment is `0`). -/
noncomputable def replaceOnThirdMomentBound (p : ℝ) : ℝ :=
  |stdBoolThirdMoment p|

/-- A bound on `E X⁴` for one `replaceOn` coordinate: the maximum of the Gaussian fourth moment `3`
and the fourth moment of the standardized `p`-biased bit. -/
noncomputable def replaceOnFourthMomentBound (p : ℝ) : ℝ :=
  max (3 : ℝ) (stdBoolFourthMoment p)

/-- The constant `K(p) = max ((6 + 4 m3²)/2) √(m4 + 1)`, with `m3`, `m4` the third and fourth
moment bounds; it satisfies the conditions `6 + 4 m3² ≤ 2K` and `m4 + 1 ≤ K²` of the one-step
inequality. -/
noncomputable def replaceOnK (p : ℝ) : ℝ :=
  max (((6 : ℝ) + 4 * (replaceOnThirdMomentBound p) ^ (2 : ℕ)) / 2)
      (Real.sqrt (replaceOnFourthMomentBound p + 1))

lemma replaceOnThirdMomentBound_nonneg (p : ℝ) : 0 ≤ replaceOnThirdMomentBound p := by
  dsimp [replaceOnThirdMomentBound]
  exact abs_nonneg (stdBoolThirdMoment p)

lemma replaceOnFourthMomentBound_ge_three (p : ℝ) : (3 : ℝ) ≤ replaceOnFourthMomentBound p := by
  simp [replaceOnFourthMomentBound]

lemma replaceOnK_satisfies_hK3 (p : ℝ) :
    (6 : ℝ) + 4 * (replaceOnThirdMomentBound p) ^ (2 : ℕ) ≤ 2 * replaceOnK p := by
  have hmax :
      (((6 : ℝ) + 4 * (replaceOnThirdMomentBound p) ^ (2 : ℕ)) / 2) ≤ replaceOnK p := by
    simp [replaceOnK]
  nlinarith [hmax]

lemma replaceOnK_satisfies_hK4 (p : ℝ) :
    replaceOnFourthMomentBound p + 1 ≤ (replaceOnK p) ^ (2 : ℕ) := by
  have hmax : Real.sqrt (replaceOnFourthMomentBound p + 1) ≤ replaceOnK p := by
    simp [replaceOnK]
  have hK_nonneg : 0 ≤ replaceOnK p := le_trans (Real.sqrt_nonneg _) hmax
  have hsq :
      (Real.sqrt (replaceOnFourthMomentBound p + 1)) ^ (2 : ℕ) ≤ (replaceOnK p) ^ (2 : ℕ) := by
    -- Square the inequality `sqrt(a) ≤ K` using monotonicity of multiplication by nonneg reals.
    have := mul_le_mul hmax hmax (Real.sqrt_nonneg _) hK_nonneg
    simpa [pow_two, mul_assoc] using this
  -- Rewrite `sqrt(a)^2 = a`.
  have hnonneg : 0 ≤ replaceOnFourthMomentBound p + 1 := by
    have : (0 : ℝ) ≤ replaceOnFourthMomentBound p := by
      have : (0 : ℝ) ≤ (3 : ℝ) := by norm_num
      exact le_trans this (replaceOnFourthMomentBound_ge_three (p := p))
    linarith
  simpa [Real.sq_sqrt hnonneg] using hsq

/-- One-coordinate `2 → 4` inequality for `replaceOn` at `0 < p0 < 1`: if the `k`-th coordinate
`X` of `replaceOn` is independent of `(A, B)`, then
`E |A + X B|⁴ ≤ E (A² + K(p0) B²)²` with `K = replaceOnK p0`. -/

lemma integral_abs_add_mul_pow_four_le_integral_sq_add_replaceOnK_mul_sq
    (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (s : Finset (Fin n)) (k : Fin n)
    {A B : Ω n → ℝ}
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (μΩ (n := n) p0))
    (hB_meas : MeasureTheory.AEStronglyMeasurable B (μΩ (n := n) p0))
    (hAX_int :
      MeasureTheory.Integrable
        (fun ω : Ω n =>
          (A ω) ^ (3 : ℕ) * (B ω) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω))
        (μΩ (n := n) p0))
    (hA2B2_int :
      MeasureTheory.Integrable (fun ω : Ω n => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) (μΩ (n := n) p0))
    (hA2B2X2_int :
      MeasureTheory.Integrable
        (fun ω : Ω n =>
          (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (2 : ℕ))
        (μΩ (n := n) p0))
    (hAB3X3_int :
      MeasureTheory.Integrable
        (fun ω : Ω n =>
          (A ω) * (B ω) ^ (3 : ℕ) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (3 : ℕ))
        (μΩ (n := n) p0))
    (hB4X4_int :
      MeasureTheory.Integrable
        (fun ω : Ω n =>
          (B ω) ^ (4 : ℕ) *
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) ^ (4 : ℕ))
        (μΩ (n := n) p0))
    (hA4 : MeasureTheory.Integrable (fun ω : Ω n => (A ω) ^ (4 : ℕ)) (μΩ (n := n) p0))
    (hB4 : MeasureTheory.Integrable (fun ω : Ω n => (B ω) ^ (4 : ℕ)) (μΩ (n := n) p0))
    (hInd :
      ProbabilityTheory.IndepFun
        (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
        (fun ω : Ω n => (A ω, B ω))
        (μΩ (n := n) p0)) :
    (∫ ω : Ω n,
        |A ω +
            (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω) * B ω| ^ (4 : ℕ)
        ∂(μΩ (n := n) p0))
      ≤
    (∫ ω : Ω n,
        ((A ω) ^ (2 : ℕ) + (replaceOnK p0) * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ)
        ∂(μΩ (n := n) p0)) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) p0) :=
    μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le

  let x : Ω n → ℝ := fun ω => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω
  have hx_meas : MeasureTheory.AEStronglyMeasurable x (μΩ (n := n) p0) := by
    have hx : Measurable x := by
      simpa [x, μΩ] using (measurable_replaceOn (n := n) (p0 := p0) (s := s) (i := k))
    exact hx.aestronglyMeasurable

  -- Moment hypotheses for `x`.
  have hX0 : (∫ ω : Ω n, x ω ∂(μΩ (n := n) p0)) = 0 := by
    by_cases hk : k ∈ s
    ·
      have : x = fun ω : Ω n => (ω k).2 := by
        funext ω
        simp [x, LindebergTelescope.replaceOn, hk, Y]
      -- Gaussian moment.
      simpa [this, μΩ] using
        (integral_gaussCoord_eq_zero (n := n) (p0 := p0) hp0.le hp1.le k)
    ·
      simpa [x, μΩ] using
        integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hX2 : (∫ ω : Ω n, (x ω) ^ (2 : ℕ) ∂(μΩ (n := n) p0)) = 1 := by
    by_cases hk : k ∈ s
    ·
      have : x = fun ω : Ω n => (ω k).2 := by
        funext ω
        simp [x, LindebergTelescope.replaceOn, hk, Y]
      -- Gaussian moment.
      simpa [this, μΩ] using
        (integral_gaussCoord_sq_eq_one (n := n) (p0 := p0) hp0.le hp1.le k)
    ·
      simpa [x, μΩ] using
        integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k) hk
  have hX3_abs :
      |(∫ ω : Ω n, (x ω) ^ (3 : ℕ) ∂(μΩ (n := n) p0))| ≤ replaceOnThirdMomentBound p0 := by
    by_cases hk : k ∈ s
    ·
      -- Gaussian third moment is `0`.
      have hx3 : (∫ ω : Ω n, (x ω) ^ (3 : ℕ) ∂(μΩ (n := n) p0)) = 0 := by
        have : x = fun ω : Ω n => (ω k).2 := by
          funext ω
          simp [x, LindebergTelescope.replaceOn, hk, Y]
        simpa [this, μΩ] using
          (integral_gaussCoord_pow_three_eq_zero (n := n) (p0 := p0) hp0.le hp1.le k)
      simp [hx3, replaceOnThirdMomentBound_nonneg (p := p0)]
    ·
      -- Standardized Bernoulli: use the explicit third moment bound.
      simpa [x, replaceOnThirdMomentBound, μΩ] using
        abs_integral_replaceOn_pow_three_le (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
  have hX4 :
      (∫ ω : Ω n, (x ω) ^ (4 : ℕ) ∂(μΩ (n := n) p0)) ≤ replaceOnFourthMomentBound p0 := by
    simpa [x, replaceOnFourthMomentBound, μΩ] using
      integral_replaceOn_pow_four_le_max (n := n) (p0 := p0) hp0 hp1 (s := s) k

  simpa [x] using
    integral_abs_add_mul_pow_four_le_integral_sq_add_K_mul_sq_core
      (n := n) (μ := (μΩ (n := n) p0))
      (A := A) (B := B) (X := x)
      (m3 := replaceOnThirdMomentBound p0)
      (m4 := replaceOnFourthMomentBound p0)
      (K := replaceOnK p0)
      (hInd := hInd)
      (hA_meas := hA_meas) (hB_meas := hB_meas) (hX_meas := hx_meas)
      (hAX_int := by simpa [x] using hAX_int)
      (hA2B2_int := hA2B2_int)
      (hA2B2X2_int := by simpa [x] using hA2B2X2_int)
      (hAB3X3_int := by simpa [x] using hAB3X3_int)
      (hB4X4_int := by simpa [x] using hB4X4_int)
      (hX0 := hX0) (hX2 := hX2) (hX3_abs := hX3_abs)
      (hX4 := hX4)
      (hK3 := replaceOnK_satisfies_hK3 (p := p0))
      (hK4 := replaceOnK_satisfies_hK4 (p := p0))
      (hA4 := hA4) (hB4 := hB4)

end CubeGaussian

end
