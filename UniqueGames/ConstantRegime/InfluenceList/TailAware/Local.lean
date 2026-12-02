import UniqueGames.ConstantRegime.InfluenceList.Doob.LastCoordIncrement
import UniqueGames.InfluenceList.QaryHypercontractive24
import UniqueGames.ConstantRegime.InfluenceList.TailAware.IncrementBounds
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# Local tail-aware Doob mixed-third instantiation

This file packages the local tail-aware Doob content for the q-ary long-code route.

The false scalar variance-profile theorem is replaced by:

* q-ary `2 → 4` hypercontractive control of the low-degree last-support block;
* exact product-space low/high decomposition of the Doob increment;
* finite tail-aware mixed-third summation for one coordinate.

The Bonami-Gross tensorization theorem itself is recorded in the paper-facing
long-code form below, and the surrounding product-space and tail-aware plumbing
is fully explicit.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

/-- Degree-`d` `L² → L⁴` constant from q-ary hypercontractivity. -/
def qaryHypercontractive24K (θ : ℝ) (d : ℕ) : ℝ :=
  θ⁻¹ ^ (2 * d)

lemma qaryHypercontractive24K_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (d : ℕ) :
    0 ≤ qaryHypercontractive24K θ d := by
  unfold qaryHypercontractive24K
  exact pow_nonneg (inv_nonneg.mpr hθ0) _

/-- The inverse smoothing parameter used on degree-`≤ d` blocks before applying `T_θ`. -/
def longCodeInverseLowBlockGamma (θ γ : ℝ) : ℝ :=
  1 - θ⁻¹ * (1 - γ)

/-- Complex inverse-smoothed low-degree last-support block. -/
def longCodeInverseSmoothedLowDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (θ γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeSmoothedLowDegreeLastCoordBlockC
    (q := q) (R := R) (longCodeInverseLowBlockGamma θ γ) d i h

/-- Real inverse-smoothed low-degree last-support block. -/
def longCodeInverseSmoothedLowDegreeLastCoordBlock
    {q R : ℕ} [NeZero q] (θ γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x =>
    (longCodeInverseSmoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) θ γ d i h x).re

lemma longCodeNoise_re_eq_re_longCodeNoiseC
    {q R : ℕ} [NeZero q] (θ : ℝ) (H : LongCodeComplexFunc q R)
    (x : LongCodePoint q R) :
    longCodeNoise (q := q) (R := R) θ (fun y => (H y).re) x =
      (longCodeNoiseC (q := q) (R := R) θ H x).re := by
  unfold longCodeNoise longCodeNoiseC
  simp [Complex.mul_re]

lemma longCodeNoiseC_inverseSmoothedLowDegreeLastCoordBlockC_eq
    {q R : ℕ} [NeZero q] {θ : ℝ} (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeNoiseC (q := q) (R := R) θ
        (longCodeInverseSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) θ γ d i h)
      =
    longCodeSmoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d i h := by
  classical
  ext x
  let B : LongCodeComplexFunc q R :=
    longCodeLowDegreeLastCoordBlockC
      (q := q) (R := R) d i (longCodeComplexify h)
  have htheta :
      (((θ⁻¹ * (1 - γ) : ℝ) : ℂ) * (θ : ℂ)) = (1 - γ : ℂ) := by
    have hthetaR : (θ⁻¹ * (1 - γ)) * θ = 1 - γ := by
      field_simp [ne_of_gt hθpos]
    exact_mod_cast hthetaR
  unfold longCodeInverseSmoothedLowDegreeLastCoordBlockC
    longCodeSmoothedLowDegreeLastCoordBlockC longCodeInverseLowBlockGamma
  rw [show 1 - (1 - θ⁻¹ * (1 - γ)) = θ⁻¹ * (1 - γ) by ring]
  rw [longCodeNoiseC_fourierExpansion (q := q) (R := R) θ
    (longCodeNoiseC (q := q) (R := R) (θ⁻¹ * (1 - γ)) B) x]
  rw [longCodeNoiseC_fourierExpansion (q := q) (R := R) (1 - γ) B x]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  rw [longCodeNoiseC_fourierCoeff_eq]
  let n : ℕ := longCodeDegree (q := q) α
  have hpow :
      ((θ⁻¹ * (1 - γ) : ℝ) : ℂ) ^ n * (θ : ℂ) ^ n =
        (1 - γ : ℂ) ^ n := by
    rw [← mul_pow, htheta]
  calc
    (((θ⁻¹ * (1 - γ) : ℝ) : ℂ) ^ n *
        longCodeFourierCoeff (q := q) (R := R) B α) *
        ((θ : ℂ) ^ n * longCodeChar (q := q) α x)
      =
    longCodeFourierCoeff (q := q) (R := R) B α *
        ((((θ⁻¹ * (1 - γ) : ℝ) : ℂ) ^ n * (θ : ℂ) ^ n) *
          longCodeChar (q := q) α x) := by
        ring
    _ =
    longCodeFourierCoeff (q := q) (R := R) B α *
        ((1 - γ : ℂ) ^ n * longCodeChar (q := q) α x) := by
        rw [hpow]
    _ =
    longCodeFourierCoeff (q := q) (R := R) B α *
        (((1 - γ : ℝ) : ℂ) ^ longCodeDegree (q := q) α *
          longCodeChar (q := q) α x) := by
        rw [show ((1 - γ : ℝ) : ℂ) = (1 - γ : ℂ) by norm_num]

lemma longCodeNoise_inverseSmoothedLowDegreeLastCoordBlock_eq
    {q R : ℕ} [NeZero q] {θ : ℝ} (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeNoise (q := q) (R := R) θ
        (longCodeInverseSmoothedLowDegreeLastCoordBlock
          (q := q) (R := R) θ γ d i h)
      =
    longCodeSmoothedLowDegreeLastCoordBlock
      (q := q) (R := R) γ d i h := by
  ext x
  calc
    longCodeNoise (q := q) (R := R) θ
        (longCodeInverseSmoothedLowDegreeLastCoordBlock
          (q := q) (R := R) θ γ d i h) x
      =
    (longCodeNoiseC (q := q) (R := R) θ
        (longCodeInverseSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) θ γ d i h) x).re := by
        exact longCodeNoise_re_eq_re_longCodeNoiseC
          (q := q) (R := R) θ
          (longCodeInverseSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) θ γ d i h) x
    _ =
    (longCodeSmoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d i h x).re := by
        rw [longCodeNoiseC_inverseSmoothedLowDegreeLastCoordBlockC_eq
          (q := q) (R := R) hθpos γ d i h]
    _ =
    longCodeSmoothedLowDegreeLastCoordBlock
      (q := q) (R := R) γ d i h x := rfl

lemma theta_inv_pow_two_mul_le_qaryHypercontractive24K
    {θ : ℝ} (hθ : UniformQaryTheta24Bound (1 : ℝ) θ) (hθpos : 0 < θ)
    {n d : ℕ} (hnd : n ≤ d) :
    θ⁻¹ ^ (2 * n) ≤ qaryHypercontractive24K θ d := by
  rcases hθ with ⟨hθ0, hθ2, _hθ3, _hθ4⟩
  have hθsq_le_one : θ ^ (2 : ℕ) ≤ 1 := by
    nlinarith
  have hθle1 : θ ≤ 1 := by
    nlinarith [sq_nonneg (θ - 1)]
  have hinv_ge_one : 1 ≤ θ⁻¹ := (one_le_inv₀ hθpos).2 hθle1
  unfold qaryHypercontractive24K
  exact pow_le_pow_right₀ hinv_ge_one (Nat.mul_le_mul_left 2 hnd)

lemma theta_inv_pow_two_mul_le_qaryHypercontractive24K_of_qary
    {q : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ) (hθpos : 0 < θ)
    {n d : ℕ} (hnd : n ≤ d) :
    θ⁻¹ ^ (2 * n) ≤ qaryHypercontractive24K θ d := by
  rcases hθ with ⟨hθ0, hθ2, hθ3, hθ4⟩
  exact theta_inv_pow_two_mul_le_qaryHypercontractive24K
    (θ := θ) ⟨hθ0, hθ2, by nlinarith, by nlinarith⟩ hθpos hnd

lemma inverse_lowBlock_profile_le_qaryHypercontractive24K_mul_profile
    {q R : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ) (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) d h i
      ≤
    qaryHypercontractive24K θ d *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d h i := by
  classical
  unfold longCodeLowDegreeLastCoordProfile
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro α hα
  let n : ℕ := longCodeDegree (q := q) α
  have hpred : longCodeLastCoordBlockPred (q := q) d i α := (Finset.mem_filter.mp hα).2
  have hnd : n ≤ d := by
    exact hpred.2.1
  have hpow_le :
      θ⁻¹ ^ (2 * n) ≤ qaryHypercontractive24K θ d :=
    theta_inv_pow_two_mul_le_qaryHypercontractive24K_of_qary
      (q := q) hθ hθpos hnd
  have hsplit :
      ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) ^ n =
        θ⁻¹ ^ (2 * n) * ((1 - γ) ^ (2 : ℕ)) ^ n := by
    calc
      ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) ^ n
          = (θ⁻¹ * (1 - γ)) ^ (2 * n) := by
            rw [pow_mul]
      _ = θ⁻¹ ^ (2 * n) * (1 - γ) ^ (2 * n) := by
            rw [mul_pow]
      _ = θ⁻¹ ^ (2 * n) * ((1 - γ) ^ (2 : ℕ)) ^ n := by
            congr 1
            rw [pow_mul]
  have hweight_nonneg : 0 ≤ ((1 - γ) ^ (2 : ℕ)) ^ n := by
    exact pow_nonneg (sq_nonneg (1 - γ)) _
  have hnorm_nonneg :
      0 ≤ Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) :=
    Complex.normSq_nonneg _
  calc
    ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
      =
    θ⁻¹ ^ (2 * n) *
        (((1 - γ) ^ (2 : ℕ)) ^ n *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        rw [hsplit]
        ring
    _ ≤
    qaryHypercontractive24K θ d *
        (((1 - γ) ^ (2 : ℕ)) ^ n *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        exact mul_le_mul_of_nonneg_right hpow_le
          (mul_nonneg hweight_nonneg hnorm_nonneg)
    _ =
    qaryHypercontractive24K θ d *
      (((1 - γ) ^ (2 : ℕ)) ^ longCodeDegree (q := q) α *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        rfl

/--
Tensorized q-ary Bonami-Gross theorem in the exact form needed by the
long-code route.

The product noise operator at a one-coordinate `2 → 4` contraction parameter is
itself an `L² → L⁴` contraction on every finite q-ary cube.
-/
theorem longCodeNoise_qaryHypercontractive24
    {q R : ℕ} [NeZero q] [NeZero R] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (F : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodeNoise (q := q) (R := R) θ F x| ^ (4 : ℕ))
      ≤
    (Probability.avg (fun x : LongCodePoint q R => F x ^ (2 : ℕ))) ^ (2 : ℕ) := by
  exact UniqueGames.longCodeNoise_qaryHypercontractive24_anyLength
    (q := q) (R := R) hθ F

/--
Degree-`d` q-ary `L² → L⁴` theorem for the real low-degree last-support block.

This is the direct endpoint used by the Doob route: the real smoothed
low-degree block has fourth moment controlled by its exact smoothed
last-coordinate Fourier profile, with no ambient-dimension factor.
-/
theorem longCodeSmoothedLowDegreeLastCoordBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
    {q R : ℕ} [NeZero q] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (i : Fin R) (f : LongCodeRealFunc q R) :
    Real.sqrt
        (Probability.avg (fun x : LongCodePoint q R =>
          |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i f x| ^
            (4 : ℕ)))
      ≤
    qaryHypercontractive24K θ d *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f i := by
  classical
  let G : LongCodeRealFunc q R :=
    longCodeInverseSmoothedLowDegreeLastCoordBlock
      (q := q) (R := R) θ γ d i f
  have : Nonempty (LongCodePoint q R) := ⟨fun _ => 0⟩
  have hnoise :
      longCodeNoise (q := q) (R := R) θ G =
        longCodeSmoothedLowDegreeLastCoordBlock
          (q := q) (R := R) γ d i f := by
    simpa [G] using
      longCodeNoise_inverseSmoothedLowDegreeLastCoordBlock_eq
        (q := q) (R := R) hθpos γ d i f
  have hfourth_le :
      Probability.avg (fun x : LongCodePoint q R =>
          |longCodeSmoothedLowDegreeLastCoordBlock
            (q := q) (R := R) γ d i f x| ^ (4 : ℕ))
        ≤
      (Probability.avg (fun x : LongCodePoint q R => G x ^ (2 : ℕ))) ^ (2 : ℕ) := by
    rw [← hnoise]
    exact longCodeNoise_qaryHypercontractive24_anyLength
      (q := q) (R := R) hθ G
  have hG_sq_profile :
      Probability.avg (fun x : LongCodePoint q R => G x ^ (2 : ℕ))
        ≤
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) d f i := by
    have hG_fun :
        (fun x : LongCodePoint q R => G x ^ (2 : ℕ)) =
          fun x : LongCodePoint q R =>
            (longCodeSmoothedLowDegreeLastCoordBlock
              (q := q) (R := R) (longCodeInverseLowBlockGamma θ γ) d i f x) ^ (2 : ℕ) := by
      funext x
      simp [G, longCodeInverseSmoothedLowDegreeLastCoordBlock,
        longCodeInverseSmoothedLowDegreeLastCoordBlockC, longCodeSmoothedLowDegreeLastCoordBlock]
    rw [hG_fun]
    simpa [longCodeInverseLowBlockGamma] using
      avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
        (q := q) (R := R)
        (γ := longCodeInverseLowBlockGamma θ γ) d i f
  have hprofile_le :
      longCodeLowDegreeLastCoordProfile
          (q := q) (R := R) ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) d f i
        ≤
      qaryHypercontractive24K θ d *
        longCodeLowDegreeLastCoordProfile
          (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f i :=
    inverse_lowBlock_profile_le_qaryHypercontractive24K_mul_profile
      (q := q) (R := R) hθ hθpos γ d i f
  have hG_sq_nonneg :
      0 ≤ Probability.avg (fun x : LongCodePoint q R => G x ^ (2 : ℕ)) := by
    exact Probability.avg_nonneg fun x => sq_nonneg (G x)
  calc
    Real.sqrt
        (Probability.avg (fun x : LongCodePoint q R =>
          |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i f x| ^
            (4 : ℕ)))
      ≤
    Real.sqrt ((Probability.avg (fun x : LongCodePoint q R => G x ^ (2 : ℕ))) ^ (2 : ℕ)) := by
        exact Real.sqrt_le_sqrt hfourth_le
    _ =
    Probability.avg (fun x : LongCodePoint q R => G x ^ (2 : ℕ)) := by
        rw [Real.sqrt_sq hG_sq_nonneg]
    _ ≤
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((θ⁻¹ * (1 - γ)) ^ (2 : ℕ)) d f i := hG_sq_profile
    _ ≤
    qaryHypercontractive24K θ d *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f i := hprofile_le

/-- Product-space second moment of a left-resampled function is its uniform cube `L²` mass. -/
theorem longCodeDoobFiberProduct_leftResample_secondMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (A : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          A (Function.update p.1.1 ⟨k, hk⟩ p.2.1))
      =
    Probability.avg (fun x : LongCodePoint q R => A x ^ (2 : ℕ)) := by
  classical
  let outer := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord := longCodeCoordPairMass (q := q) ρ hρ
  change (outer.prod coord).avg
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        (A (Function.update p.1.1 ⟨k, hk⟩ p.2.1)) ^ (2 : ℕ))
      =
    Probability.avg (fun x : LongCodePoint q R => A x ^ (2 : ℕ))
  calc
    (outer.prod coord).avg
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          (A (Function.update p.1.1 ⟨k, hk⟩ p.2.1)) ^ (2 : ℕ))
      =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          coord.avg (fun ab : LongCodeValue q × LongCodeValue q =>
            (A (Function.update xy.1 ⟨k, hk⟩ ab.1)) ^ (2 : ℕ))) := by
        exact FiniteProbabilityMass.prod_avg outer coord
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            fun ab : LongCodeValue q × LongCodeValue q =>
              (A (Function.update xy.1 ⟨k, hk⟩ ab.1)) ^ (2 : ℕ))
    _ =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            (A (Function.update xy.1 ⟨k, hk⟩ a)) ^ (2 : ℕ))) := by
        apply outer.avg_congr'
        intro xy
        change coord.leftAvg
            (fun a : LongCodeValue q =>
              (A (Function.update xy.1 ⟨k, hk⟩ a)) ^ (2 : ℕ))
            =
          Probability.avg (fun a : LongCodeValue q =>
            (A (Function.update xy.1 ⟨k, hk⟩ a)) ^ (2 : ℕ))
        exact longCodeCoordPairMass_leftAvg_eq_uniform
          (q := q) (ρ := ρ) hρ
          (fun a : LongCodeValue q =>
            (A (Function.update xy.1 ⟨k, hk⟩ a)) ^ (2 : ℕ))
    _ =
    outer.leftAvg
        (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            (A (Function.update x ⟨k, hk⟩ a)) ^ (2 : ℕ))) := by
        rfl
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        (A (Function.update x ⟨k, hk⟩ a)) ^ (2 : ℕ))) := by
        exact longCodeNoisePairMass_leftAvg_eq_mean
          (q := q) (R := R) (ρ := ρ) hρ
          (fun x : LongCodePoint q R =>
            Probability.avg (fun a : LongCodeValue q =>
              (A (Function.update x ⟨k, hk⟩ a)) ^ (2 : ℕ)))
    _ =
    Probability.avg (fun x : LongCodePoint q R => A x ^ (2 : ℕ)) := by
        exact avg_avg_update_eq_avg (q := q) (R := R) ⟨k, hk⟩
          (fun x : LongCodePoint q R => A x ^ (2 : ℕ))

/-- Product-space second moment of a right-resampled function is its uniform cube `L²` mass. -/
theorem longCodeDoobFiberProduct_rightResample_secondMoment_eq_uniform
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (B : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          B (Function.update p.1.2 ⟨k, hk⟩ p.2.2))
      =
    Probability.avg (fun y : LongCodePoint q R => B y ^ (2 : ℕ)) := by
  classical
  let outer := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord := longCodeCoordPairMass (q := q) ρ hρ
  change (outer.prod coord).avg
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        (B (Function.update p.1.2 ⟨k, hk⟩ p.2.2)) ^ (2 : ℕ))
      =
    Probability.avg (fun y : LongCodePoint q R => B y ^ (2 : ℕ))
  calc
    (outer.prod coord).avg
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          (B (Function.update p.1.2 ⟨k, hk⟩ p.2.2)) ^ (2 : ℕ))
      =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          coord.avg (fun ab : LongCodeValue q × LongCodeValue q =>
            (B (Function.update xy.2 ⟨k, hk⟩ ab.2)) ^ (2 : ℕ))) := by
        exact FiniteProbabilityMass.prod_avg outer coord
          (fun xy : LongCodePoint q R × LongCodePoint q R =>
            fun ab : LongCodeValue q × LongCodeValue q =>
              (B (Function.update xy.2 ⟨k, hk⟩ ab.2)) ^ (2 : ℕ))
    _ =
    outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          Probability.avg (fun b : LongCodeValue q =>
            (B (Function.update xy.2 ⟨k, hk⟩ b)) ^ (2 : ℕ))) := by
        apply outer.avg_congr'
        intro xy
        change coord.rightAvg
            (fun b : LongCodeValue q =>
              (B (Function.update xy.2 ⟨k, hk⟩ b)) ^ (2 : ℕ))
            =
          Probability.avg (fun b : LongCodeValue q =>
            (B (Function.update xy.2 ⟨k, hk⟩ b)) ^ (2 : ℕ))
        exact longCodeCoordPairMass_rightAvg_eq_uniform
          (q := q) (ρ := ρ) hρ
          (fun b : LongCodeValue q =>
            (B (Function.update xy.2 ⟨k, hk⟩ b)) ^ (2 : ℕ))
    _ =
    outer.rightAvg
        (fun y : LongCodePoint q R =>
          Probability.avg (fun b : LongCodeValue q =>
            (B (Function.update y ⟨k, hk⟩ b)) ^ (2 : ℕ))) := by
        rfl
    _ =
    Probability.avg (fun y : LongCodePoint q R =>
      Probability.avg (fun b : LongCodeValue q =>
        (B (Function.update y ⟨k, hk⟩ b)) ^ (2 : ℕ))) := by
        exact longCodeNoisePairMass_rightAvg_eq_mean
          (q := q) (R := R) (ρ := ρ) hρ
          (fun y : LongCodePoint q R =>
            Probability.avg (fun b : LongCodeValue q =>
              (B (Function.update y ⟨k, hk⟩ b)) ^ (2 : ℕ)))
    _ =
    Probability.avg (fun y : LongCodePoint q R => B y ^ (2 : ℕ)) := by
        exact avg_avg_update_eq_avg (q := q) (R := R) ⟨k, hk⟩
          (fun y : LongCodePoint q R => B y ^ (2 : ℕ))

theorem longCodeDoobFiberIncrement_abs_le_one
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R)
    (hF : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1)
    (x : LongCodePoint q R) (a : LongCodeValue q) :
    |longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a| ≤ 1 := by
  unfold longCodeDoobFiberIncrement
  have hend :
      longCodeDoobReveal (q := q) (R := R) (k + 1) F
          (Function.update x ⟨k, hk⟩ a) ∈ Set.Icc (0 : ℝ) 1 :=
    longCodeDoobReveal_mem_Icc (q := q) (R := R) (k + 1) F hF
      (Function.update x ⟨k, hk⟩ a)
  have hbase :
      longCodeDoobReveal (q := q) (R := R) k F x ∈ Set.Icc (0 : ℝ) 1 :=
    longCodeDoobReveal_mem_Icc (q := q) (R := R) k F hF x
  rw [abs_le]
  constructor <;> nlinarith [hend.1, hend.2, hbase.1, hbase.2]

theorem longCodeDoobFiberProductLeftLowBlock_secondMoment_le_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (f : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (longCodeDoobFiberProductLeftLowBlock
          (q := q) (R := R) γ d k hk f)
      ≤
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f ⟨k, hk⟩ := by
  let L : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ f
  rw [show
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
          (longCodeDoobFiberProductLeftLowBlock
            (q := q) (R := R) γ d k hk f)
        =
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          L (Function.update p.1.1 ⟨k, hk⟩ p.2.1)) by rfl]
  rw [longCodeDoobFiberProduct_leftResample_secondMoment_eq_uniform
    (q := q) (R := R) hρ k hk L]
  simpa [L] using
    avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
      (q := q) (R := R) γ d ⟨k, hk⟩ f

theorem longCodeDoobFiberProductRightLowBlock_secondMoment_le_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (g : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (longCodeDoobFiberProductRightLowBlock
          (q := q) (R := R) γ d k hk g)
      ≤
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d g ⟨k, hk⟩ := by
  let M : LongCodeRealFunc q R :=
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ g
  rw [show
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
          (longCodeDoobFiberProductRightLowBlock
            (q := q) (R := R) γ d k hk g)
        =
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          M (Function.update p.1.2 ⟨k, hk⟩ p.2.2)) by rfl]
  rw [longCodeDoobFiberProduct_rightResample_secondMoment_eq_uniform
    (q := q) (R := R) hρ k hk M]
  simpa [M] using
    avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
      (q := q) (R := R) γ d ⟨k, hk⟩ g

theorem longCodeDoobFiberProductLeftHighBlock_secondMoment_le_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (f : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (longCodeDoobFiberProductLeftHighBlock
          (q := q) (R := R) γ d k hk f)
      ≤
    longCodeHighDegreeLastCoordTailProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f ⟨k, hk⟩ := by
  let H : LongCodeRealFunc q R :=
    longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ f
  rw [show
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
          (longCodeDoobFiberProductLeftHighBlock
            (q := q) (R := R) γ d k hk f)
        =
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          H (Function.update p.1.1 ⟨k, hk⟩ p.2.1)) by rfl]
  rw [longCodeDoobFiberProduct_leftResample_secondMoment_eq_uniform
    (q := q) (R := R) hρ k hk H]
  simpa [H] using
    avg_sq_longCodeSmoothedHighDegreeLastCoordBlock_le_tailProfile
      (q := q) (R := R) γ d ⟨k, hk⟩ f

theorem longCodeDoobFiberProductRightHighBlock_secondMoment_le_profile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (g : LongCodeRealFunc q R) :
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (longCodeDoobFiberProductRightHighBlock
          (q := q) (R := R) γ d k hk g)
      ≤
    longCodeHighDegreeLastCoordTailProfile
      (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d g ⟨k, hk⟩ := by
  let N : LongCodeRealFunc q R :=
    longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d ⟨k, hk⟩ g
  rw [show
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
          (longCodeDoobFiberProductRightHighBlock
            (q := q) (R := R) γ d k hk g)
        =
      (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).secondMoment
        (fun p : (LongCodePoint q R × LongCodePoint q R) ×
            (LongCodeValue q × LongCodeValue q) =>
          N (Function.update p.1.2 ⟨k, hk⟩ p.2.2)) by rfl]
  rw [longCodeDoobFiberProduct_rightResample_secondMoment_eq_uniform
    (q := q) (R := R) hρ k hk N]
  simpa [N] using
    avg_sq_longCodeSmoothedHighDegreeLastCoordBlock_le_tailProfile
      (q := q) (R := R) γ d ⟨k, hk⟩ g

theorem longCodeDoobFiberProductLeftLowBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
    {q R : ℕ} [NeZero q] {ρ θ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (f : LongCodeRealFunc q R) :
    Real.sqrt
        ((longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductLeftLowBlock
            (q := q) (R := R) γ d k hk f))
      ≤
    qaryHypercontractive24K θ d *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d f ⟨k, hk⟩ := by
  rw [longCodeDoobFiberProductLeftLowBlock_fourthAbsMoment_eq_uniform
    (q := q) (R := R) hρ γ d k hk f]
  exact
    longCodeSmoothedLowDegreeLastCoordBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
      (q := q) (R := R) hθ hθpos γ d ⟨k, hk⟩ f

theorem longCodeDoobFiberProductRightLowBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
    {q R : ℕ} [NeZero q] {ρ θ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (γ : ℝ) (d : ℕ) (k : ℕ) (hk : k < R)
    (g : LongCodeRealFunc q R) :
    Real.sqrt
        ((longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).fourthAbsMoment
          (longCodeDoobFiberProductRightLowBlock
            (q := q) (R := R) γ d k hk g))
      ≤
    qaryHypercontractive24K θ d *
      longCodeLowDegreeLastCoordProfile
        (q := q) (R := R) ((1 - γ) ^ (2 : ℕ)) d g ⟨k, hk⟩ := by
  rw [longCodeDoobFiberProductRightLowBlock_fourthAbsMoment_eq_uniform
    (q := q) (R := R) hρ γ d k hk g]
  exact
    longCodeSmoothedLowDegreeLastCoordBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
      (q := q) (R := R) hθ hθpos γ d ⟨k, hk⟩ g

/--
Local fixed-coordinate tail-aware mixed-third bound for the actual smoothed
long-code Doob fiber.  This is the field needed by
`TailAwareDoobNoCommonAvailability.mixedThird`.
-/
theorem longCodeDoobFiberMixedThird_avg_le_tailAwareScale_qaryHypercontractive
    {q R : ℕ} [NeZero q] {kernelRho lam θ : ℝ}
    (hkernel : 0 ≤ kernelRho ∧ kernelRho ≤ 1)
    (hlam : 0 ≤ lam ∧ lam ≤ 1)
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (d : ℕ)
    (f g : LongCodeRealFunc q R)
    (hf0 : ∀ x : LongCodePoint q R, 0 ≤ f x)
    (hf1 : ∀ x : LongCodePoint q R, f x ≤ 1)
    (hg0 : ∀ x : LongCodePoint q R, 0 ≤ g x)
    (hg1 : ∀ x : LongCodePoint q R, g x ≤ 1)
    (k : ℕ) (hk : k < R) :
    (longCodeNoisePairMass
        (q := q) (R := R) kernelRho hkernel).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeDoobFiberMixedThirdMoment
            (q := q) (R := R) kernelRho hkernel k hk
            (longCodeNoise (q := q) (R := R) lam f)
            (longCodeNoise (q := q) (R := R) lam g) xy)
      ≤
    tailAwareDoobMixedScale (qaryHypercontractive24K θ d)
      (longCodeLowDegreeLastCoordProfileNat
        (q := q) (R := R) (lam ^ (2 : ℕ)) d f k)
      (longCodeLowDegreeLastCoordProfileNat
        (q := q) (R := R) (lam ^ (2 : ℕ)) d g k)
      (longCodeHighDegreeLastCoordTailProfileNat
        (q := q) (R := R) (lam ^ (2 : ℕ)) d f k)
      (longCodeHighDegreeLastCoordTailProfileNat
        (q := q) (R := R) (lam ^ (2 : ℕ)) d g k) := by
  let mass := longCodeDoobFiberProductMass (q := q) (R := R) kernelRho hkernel
  let F : LongCodeRealFunc q R := longCodeNoise (q := q) (R := R) lam f
  let G : LongCodeRealFunc q R := longCodeNoise (q := q) (R := R) lam g
  let L := longCodeDoobFiberProductLeftLowBlock
    (q := q) (R := R) (1 - lam) d k hk f
  let M := longCodeDoobFiberProductRightLowBlock
    (q := q) (R := R) (1 - lam) d k hk g
  let H := longCodeDoobFiberProductLeftHighBlock
    (q := q) (R := R) (1 - lam) d k hk f
  let N := longCodeDoobFiberProductRightHighBlock
    (q := q) (R := R) (1 - lam) d k hk g
  let a := longCodeLowDegreeLastCoordProfile
    (q := q) (R := R) (lam ^ (2 : ℕ)) d f ⟨k, hk⟩
  let b := longCodeLowDegreeLastCoordProfile
    (q := q) (R := R) (lam ^ (2 : ℕ)) d g ⟨k, hk⟩
  let htail := longCodeHighDegreeLastCoordTailProfile
    (q := q) (R := R) (lam ^ (2 : ℕ)) d f ⟨k, hk⟩
  let ntail := longCodeHighDegreeLastCoordTailProfile
    (q := q) (R := R) (lam ^ (2 : ℕ)) d g ⟨k, hk⟩
  have hF01 : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    exact longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hf0 hf1 x
  have hG01 : ∀ x : LongCodePoint q R, G x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    exact longCodeNoise_mem_unitInterval_of_unitInterval
      (q := q) (R := R) hlam.1 hlam.2 hg0 hg1 x
  have hAabs :
      ∀ p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q),
        |longCodeDoobFiberProductLeftIncrement (q := q) (R := R) k hk F p| ≤ 1 := by
    intro p
    exact longCodeDoobFiberIncrement_abs_le_one
      (q := q) (R := R) k hk F hF01 p.1.1 p.2.1
  have hBabs :
      ∀ p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q),
        |longCodeDoobFiberProductRightIncrement (q := q) (R := R) k hk G p| ≤ 1 := by
    intro p
    exact longCodeDoobFiberIncrement_abs_le_one
      (q := q) (R := R) k hk G hG01 p.1.2 p.2.2
  have hscale_sq : ((1 - (1 - lam)) ^ (2 : ℕ)) = lam ^ (2 : ℕ) := by ring
  have hL2 : mass.secondMoment L ≤ a := by
    simpa [mass, L, a, hscale_sq] using
      longCodeDoobFiberProductLeftLowBlock_secondMoment_le_profile
        (q := q) (R := R) hkernel (1 - lam) d k hk f
  have hM2 : mass.secondMoment M ≤ b := by
    simpa [mass, M, b, hscale_sq] using
      longCodeDoobFiberProductRightLowBlock_secondMoment_le_profile
        (q := q) (R := R) hkernel (1 - lam) d k hk g
  have hH2 : mass.secondMoment H ≤ htail := by
    simpa [mass, H, htail, hscale_sq] using
      longCodeDoobFiberProductLeftHighBlock_secondMoment_le_profile
        (q := q) (R := R) hkernel (1 - lam) d k hk f
  have hN2 : mass.secondMoment N ≤ ntail := by
    simpa [mass, N, ntail, hscale_sq] using
      longCodeDoobFiberProductRightHighBlock_secondMoment_le_profile
        (q := q) (R := R) hkernel (1 - lam) d k hk g
  have hL4 :
      Real.sqrt (mass.fourthAbsMoment L) ≤ qaryHypercontractive24K θ d * a := by
    simpa [mass, L, a, hscale_sq] using
      longCodeDoobFiberProductLeftLowBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
        (q := q) (R := R) hkernel hθ hθpos (1 - lam) d k hk f
  have hM4 :
      Real.sqrt (mass.fourthAbsMoment M) ≤ qaryHypercontractive24K θ d * b := by
    simpa [mass, M, b, hscale_sq] using
      longCodeDoobFiberProductRightLowBlock_sqrtFourth_le_qaryHypercontractive24K_mul_profile
        (q := q) (R := R) hkernel hθ hθpos (1 - lam) d k hk g
  have hfinite :
      mass.mixedThirdMoment
          (longCodeDoobFiberProductLeftIncrement (q := q) (R := R) k hk F)
          (longCodeDoobFiberProductRightIncrement (q := q) (R := R) k hk G)
        ≤
      tailAwareDoobMixedScale (qaryHypercontractive24K θ d) a b htail ntail := by
    let S : TailAwareFiniteIncrementBounds
        ((LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q))
        mass (qaryHypercontractive24K θ d) :=
      { A := longCodeDoobFiberProductLeftIncrement (q := q) (R := R) k hk F
        B := longCodeDoobFiberProductRightIncrement (q := q) (R := R) k hk G
        L := L
        M := M
        H := H
        N := N
        a := a
        b := b
        h := htail
        n := ntail
        K_nonneg := qaryHypercontractive24K_nonneg hθpos.le d
        a_nonneg := by
          exact longCodeLowDegreeLastCoordProfile_nonneg
            (q := q) (R := R) (by positivity) d f ⟨k, hk⟩
        b_nonneg := by
          exact longCodeLowDegreeLastCoordProfile_nonneg
            (q := q) (R := R) (by positivity) d g ⟨k, hk⟩
        h_nonneg := by
          exact longCodeHighDegreeLastCoordTailProfile_nonneg
            (q := q) (R := R) (by positivity) d f ⟨k, hk⟩
        n_nonneg := by
          exact longCodeHighDegreeLastCoordTailProfile_nonneg
            (q := q) (R := R) (by positivity) d g ⟨k, hk⟩
        A_eq := by
          intro p
          simpa [F, L, H] using
            longCodeDoobFiberProductLeftIncrement_noise_eq_low_add_high
              (q := q) (R := R) lam d k hk f p
        B_eq := by
          intro p
          simpa [G, M, N] using
            longCodeDoobFiberProductRightIncrement_noise_eq_low_add_high
              (q := q) (R := R) lam d k hk g p
        A_abs_le_one := hAabs
        B_abs_le_one := hBabs
        L_second_le := hL2
        M_second_le := hM2
        H_second_le := hH2
        N_second_le := hN2
        L_fourth := hL4
        M_fourth := hM4 }
    exact S.mixedThirdMoment_le
  rw [longCodeDoobFiberMixedThird_avg_eq_productMixedThird
    (q := q) (R := R) hkernel k hk F G]
  simpa [F, G, mass, a, b, htail, ntail,
    longCodeLowDegreeLastCoordProfileNat,
    longCodeHighDegreeLastCoordTailProfileNat, hk] using hfinite

end

end UniqueGames.ConstantRegime
