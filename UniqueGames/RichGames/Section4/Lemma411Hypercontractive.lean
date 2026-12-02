import UniqueGames.RichGames.Section4.LowDegreeReal
import UniqueGames.InfluenceList.QaryHypercontractive24

/-!
# The `m`-ary `L² → L⁴` bound for low-degree functions (Lemma 4.11)

This file derives, for use in Lemma 4.11 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games*
(ECCC TR19-141), the degree-`d` consequence of the `q`-ary `2 → 4` noise hypercontractivity
theorem `longCodeNoise_qaryHypercontractive24_anyLength`: `E[(f^{≤d})⁴] ≤ θ^{-4d} E[(f^{≤d})²]²`
(`lowDegreePartReal_fourth_moment_le`). The inverse noise operator `T_{θ⁻¹}` is applied only to
`f^{≤d}`, where it multiplies each Fourier coefficient by at most `θ^{-d}`.
-/

namespace UniqueGames.RichGames

open Finset Real
open scoped BigOperators ComplexConjugate

noncomputable section

/-- **Hypercontractivity for low-degree functions.**  If `θ > 0` satisfies
`UniformQaryTheta24Bound m θ`, then `E[(f^{≤d})⁴] ≤ (θ^{-2d})² · E[(f^{≤d})²]²`.

The proof writes `f^{≤d} = T_θ F` with `F = T_{θ⁻¹} f^{≤d}`, applies the `2 → 4` bound to `F`, and
uses `‖F‖₂² ≤ θ^{-2d} ‖f^{≤d}‖₂²`. -/
theorem lowDegreePartReal_fourth_moment_le
    {m R d : ℕ} [NeZero m] {θ : ℝ}
    (hθ : UniformQaryTheta24Bound (m : ℝ) θ) (hθpos : 0 < θ)
    (f : LongCodeRealFunc m R) :
    Probability.avg (fun x : LongCodePoint m R =>
        (lowDegreePartReal d f x) ^ 4) ≤
      (θ⁻¹ ^ (2 * d)) ^ 2 *
        (Probability.avg (fun x : LongCodePoint m R =>
          (lowDegreePartReal d f x) ^ 2)) ^ 2 := by
  let H : LongCodeRealFunc m R := lowDegreePartReal d f
  let HC : LongCodeComplexFunc m R := longCodeLowDegreePartC d (longCodeComplexify f)
  have hHC : HC = longCodeComplexify H := by
    funext x
    exact (lowDegreePartReal_coe d f x).symm
  have hcomp : longCodeNoiseC (q := m) (R := R) θ
      (longCodeNoiseC (q := m) (R := R) θ⁻¹ HC) = HC := by
    funext x
    rw [longCodeNoiseC_fourierExpansion (q := m) (R := R) θ
      (longCodeNoiseC (q := m) (R := R) θ⁻¹ HC) x]
    have hterm : ∀ α : LongCodePoint m R,
        longCodeFourierCoeff (q := m) (R := R)
            (longCodeNoiseC (q := m) (R := R) θ⁻¹ HC) α =
          (((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) *
            longCodeFourierCoeff (q := m) (R := R) HC α := by
      intro α
      simpa using (longCodeNoiseC_fourierCoeff_eq (q := m) (R := R) θ⁻¹ HC α)
    simp_rw [hterm]
    rw [← longCodeFourier_inversion (q := m) (R := R) HC x]
    refine Finset.sum_congr rfl ?_
    intro α hα
    by_cases hdeg : longCodeDegree (q := m) α ≤ d
    · have hcoeffHC := longCodeFourierCoeff_lowDegreePartC (q := m) (R := R) d
        (longCodeComplexify f) α
      rw [show HC = longCodeLowDegreePartC d (longCodeComplexify f) by rfl,
        hcoeffHC]
      simp only [ite_eq_left hdeg]
      have hpow : (((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) *
          ((θ : ℂ) ^ longCodeDegree (q := m) α) = 1 := by
        rw [← mul_pow]
        norm_num [ne_of_gt hθpos]
      calc
        ((((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) *
              longCodeFourierCoeff (q := m) (R := R)
                (longCodeComplexify f) α) *
            (((θ : ℂ) ^ longCodeDegree (q := m) α) *
              longCodeChar (q := m) (R := R) α x) =
          ((((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) *
              ((θ : ℂ) ^ longCodeDegree (q := m) α)) *
            (longCodeFourierCoeff (q := m) (R := R)
              (longCodeComplexify f) α * longCodeChar (q := m) (R := R) α x) := by ring
        _ = longCodeFourierCoeff (q := m) (R := R)
              (longCodeComplexify f) α * longCodeChar (q := m) (R := R) α x := by
          rw [hpow, one_mul]
    · rw [longCodeFourierCoeff_lowDegreePartC (q := m) (R := R) d
        (longCodeComplexify f) α, ite_eq_right hdeg]
      simp
  have hF_C : longCodeComplexify
      (longCodeNoise (q := m) (R := R) θ⁻¹ H) =
      longCodeNoiseC (q := m) (R := R) θ⁻¹ HC := by
    calc
      longCodeComplexify (longCodeNoise (q := m) (R := R) θ⁻¹ H) =
          longCodeNoiseC (q := m) (R := R) θ⁻¹ (longCodeComplexify H) :=
        (longCodeNoiseC_complexify_eq (q := m) (R := R) θ⁻¹ H).symm
      _ = longCodeNoiseC (q := m) (R := R) θ⁻¹ HC := by rw [hHC]
  let F : LongCodeRealFunc m R := longCodeNoise (q := m) (R := R) θ⁻¹ H
  have hnoise : longCodeNoise (q := m) (R := R) θ F = H := by
    have hnoiseC : longCodeNoiseC (q := m) (R := R) θ
        (longCodeComplexify F) = HC := by
      rw [show longCodeComplexify F = longCodeNoiseC (q := m) (R := R) θ⁻¹ HC by
        exact hF_C]
      exact hcomp
    have hnoiseC' : longCodeComplexify (longCodeNoise (q := m) (R := R) θ F) =
        longCodeComplexify H := by
      calc
        longCodeComplexify (longCodeNoise (q := m) (R := R) θ F) =
            longCodeNoiseC (q := m) (R := R) θ (longCodeComplexify F) :=
          (longCodeNoiseC_complexify_eq (q := m) (R := R) θ F).symm
        _ = HC := hnoiseC
        _ = longCodeComplexify H := hHC
    exact funext fun x => by
      exact_mod_cast congrFun hnoiseC' x
  have hF2 : Probability.avg (fun x : LongCodePoint m R => F x ^ 2) =
      ∑ α : LongCodePoint m R,
        Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) F α) := by
    unfold Probability.avg
    rw [sum_sq_eq F]
    field_simp
  have hcoeffF : ∀ α : LongCodePoint m R,
      longCodeFourierCoeffReal (q := m) (R := R) F α =
        (((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) *
          longCodeFourierCoeffReal (q := m) (R := R) H α := by
    intro α
    change longCodeFourierCoeff (q := m) (R := R)
      (longCodeComplexify (longCodeNoise (q := m) (R := R) θ⁻¹ H)) α = _
    rw [hF_C]
    rw [longCodeNoiseC_fourierCoeff_eq]
    rw [hHC]
  have hθle : θ ≤ 1 := by
    rcases hθ with ⟨hθ0, hθ2, _hθ3, _hθ4⟩
    nlinarith [sq_nonneg (θ - 1)]
  have hinv : 1 ≤ θ⁻¹ := (one_le_inv₀ hθpos).2 hθle
  have hweight : ∀ α : LongCodePoint m R,
      Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) F α) ≤
        (θ⁻¹ ^ (2 * d)) *
          Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) H α) := by
    intro α
    rw [hcoeffF α]
    rw [Complex.normSq_mul]
    rw [show Complex.normSq ((((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α)) =
        θ⁻¹ ^ (2 * longCodeDegree (q := m) α) by
      rw [show (((θ⁻¹ : ℝ) : ℂ) ^ longCodeDegree (q := m) α) =
          ((θ⁻¹ ^ longCodeDegree (q := m) α : ℝ) : ℂ) by norm_num]
      rw [Complex.normSq_ofReal]
      calc
        (θ⁻¹ ^ longCodeDegree (q := m) α) *
              (θ⁻¹ ^ longCodeDegree (q := m) α) =
            θ⁻¹ ^ (longCodeDegree (q := m) α + longCodeDegree (q := m) α) := by
              rw [pow_add]
        _ = θ⁻¹ ^ (2 * longCodeDegree (q := m) α) := by congr 1; omega]
    by_cases hdeg : longCodeDegree (q := m) α ≤ d
    · have hp := pow_le_pow_right₀ hinv (Nat.mul_le_mul_left 2 hdeg)
      exact mul_le_mul_of_nonneg_right hp (Complex.normSq_nonneg _)
    · have hz : longCodeFourierCoeffReal (q := m) (R := R) H α = 0 := by
        rw [show H = lowDegreePartReal d f by rfl]
        rw [longCodeFourierCoeffReal_lowDegreePartReal]
        simp [hdeg]
      simp [hz]
  have hF2le : Probability.avg (fun x : LongCodePoint m R => F x ^ 2) ≤
      (θ⁻¹ ^ (2 * d)) *
        Probability.avg (fun x : LongCodePoint m R => H x ^ 2) := by
    rw [hF2]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (LongCodePoint m R)))
      (fun α _ => hweight α)
    have hH2 : Probability.avg (fun x : LongCodePoint m R => H x ^ 2) =
        ∑ α : LongCodePoint m R,
          Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) H α) := by
      unfold Probability.avg
      rw [sum_sq_eq H]
      field_simp
    rw [hH2]
    rw [Finset.mul_sum]
    exact hsum
  have hhc := longCodeNoise_qaryHypercontractive24_anyLength
    (q := m) (R := R) hθ F
  rw [hnoise] at hhc
  have hhc' : Probability.avg (fun x : LongCodePoint m R => H x ^ 4) ≤
      (Probability.avg (fun x : LongCodePoint m R => F x ^ 2)) ^ 2 := by
    simpa [real_abs_pow_four] using hhc
  calc
    Probability.avg (fun x : LongCodePoint m R => lowDegreePartReal d f x ^ 4) =
        Probability.avg (fun x : LongCodePoint m R => H x ^ 4) := by rfl
    _ ≤ (Probability.avg (fun x : LongCodePoint m R => F x ^ 2)) ^ 2 := hhc'
    _ ≤ ((θ⁻¹ ^ (2 * d)) * Probability.avg (fun x : LongCodePoint m R => H x ^ 2)) ^ 2 := by
      have hF2nonneg : 0 ≤ Probability.avg (fun x : LongCodePoint m R => F x ^ 2) :=
        Probability.avg_nonneg (fun x => sq_nonneg _)
      gcongr
    _ = (θ⁻¹ ^ (2 * d)) ^ 2 *
        (Probability.avg (fun x : LongCodePoint m R => H x ^ 2)) ^ 2 := by ring
    _ = (θ⁻¹ ^ (2 * d)) ^ 2 *
        (Probability.avg (fun x : LongCodePoint m R => lowDegreePartReal d f x ^ 2)) ^ 2 := by rfl

end

end UniqueGames.RichGames
