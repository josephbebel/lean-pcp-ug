import Boolean.Polynomial.Basic
import Boolean.Polynomial.Eval
import Gaussian.Anticoncentration.DensityBounds
import Gaussian.Linear.PiSplitLast
import Slice.Harmonic.Polynomial.Decomp
import Slice.Harmonic.Gaussian.Measure
open Finset

/-!
# Degree-recursive Gaussian interval bound for multilinear polynomials

This file starts a Carbery–Wright style recursion for multilinear polynomials under the
standard product Gaussian `gaussianPi`.

The core observation is that a multilinear polynomial is affine in any fixed coordinate.
Conditioning on all other coordinates, the remaining one-dimensional interval probability
can be bounded by the Gaussian density supremum times the interval length, which is
`η / |slope|`. Splitting on whether the slope is small yields a recursion on the degree.
-/


open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace Gaussian

namespace SmallBall

open Slice.HarmonicDecomp
open Boolean

local notation3 "γ₁" => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))

noncomputable def pdfMaxENNReal : ENNReal :=
  ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi))

/-- Indicator of the event `|x| ≤ L`. -/
def absLeIndicator (L : ℝ) : ℝ → ℝ := fun x => if |x| ≤ L then 1 else 0

lemma absLeIndicator_nonneg (L x : ℝ) : 0 ≤ absLeIndicator L x := by
  by_cases h : |x| ≤ L <;> simp [absLeIndicator, h]

lemma absLeIndicator_le_one (L x : ℝ) : absLeIndicator L x ≤ 1 := by
  by_cases h : |x| ≤ L <;> simp [absLeIndicator, h]

lemma measurable_absLeIndicator (L : ℝ) : Measurable (absLeIndicator L) := by
  exact (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).piecewise
    (measurableSet_le measurable_abs measurable_const) measurable_const

lemma gaussianReal_Ioc_le_volume_mul_pdfMax (a b : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1) (Set.Ioc a b) ≤
      ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (Set.Ioc a b) := by
  simpa [Gaussian.gaussianReal_le_volume_mul_pdfMax] using
    (Gaussian.gaussianReal_le_volume_mul_pdfMax (s := Set.Ioc a b))

/-- Pointwise: for an affine function `t ↦ A + t * B`, interval mass is controlled by `η / |B|`.

This is stated in `ENNReal` form (probability ≤ `ofReal(pdfMax) * ofReal(length)`), which is
what we use in Fubini-style bounds. -/
lemma gaussianReal_preimage_Ioc_affine_le_of_ne_zero
    (A B σ η : ℝ) (hB : B ≠ 0) (hη_nonneg : 0 ≤ η) :
    (ProbabilityTheory.gaussianReal 0 1) {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η}
      ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ENNReal.ofReal (η / |B|) := by
  -- Enclose the preimage by an `Icc` interval whose length is exactly `η/|B|`.
  let u : ℝ := min ((σ - A) / B) ((σ + η - A) / B)
  let v : ℝ := max ((σ - A) / B) ((σ + η - A) / B)
  have hsubset :
      {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η} ⊆ Set.Icc u v := by
    intro t ht
    rcases ht with ⟨hlo, hup⟩
    by_cases hBpos : 0 < B
    · have hle_left : (σ - A) / B ≤ t := by
        have : σ - A < t * B := by linarith
        have := (div_lt_iff₀ hBpos).2 this
        exact this.le
      have hle_right : t ≤ (σ + η - A) / B := by
        have : t * B ≤ σ + η - A := by linarith
        have := (le_div_iff₀ hBpos).2 this
        simpa [div_eq_mul_inv, mul_assoc] using this
      refine ⟨?_, ?_⟩
      · exact le_trans (min_le_left _ _) hle_left
      · exact le_trans hle_right (le_max_right _ _)
    · have hBneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hBpos) hB
      have hle_left : (σ + η - A) / B ≤ t := by
        have : t * B ≤ σ + η - A := by linarith
        -- divide by negative: `(σ+η-A)/B ≤ t ↔ σ+η-A ≥ t*B`
        exact (div_le_iff_of_neg hBneg).2 (by linarith)
      have hle_right : t ≤ (σ - A) / B := by
        have htlt : t < (σ - A) / B := by
          have : σ - A < t * B := by linarith
          -- `t < (σ-A)/B ↔ t*B > σ-A` since `B<0`
          exact (lt_div_iff_of_neg hBneg).2 (by linarith)
        exact le_of_lt htlt
      refine ⟨?_, ?_⟩
      · -- `u ≤ (σ+η-A)/B ≤ t`
        exact le_trans (min_le_right _ _) hle_left
      · -- `t ≤ (σ-A)/B ≤ v`
        exact le_trans hle_right (le_max_left _ _)
  have hprob :
      (ProbabilityTheory.gaussianReal 0 1) {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η}
        ≤ (ProbabilityTheory.gaussianReal 0 1) (Set.Icc u v) :=
    measure_mono hsubset
  have hpdf :
      (ProbabilityTheory.gaussianReal 0 1) (Set.Icc u v) ≤
        ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (Set.Icc u v) :=
    Gaussian.gaussianReal_le_volume_mul_pdfMax (s := Set.Icc u v)
  have hvol : volume (Set.Icc u v) = ENNReal.ofReal (v - u) := by
    simpa using Real.volume_Icc u v
  have hlen : v - u = η / |B| := by
    -- The endpoints differ by `|((σ+η-A)/B) - ((σ-A)/B)| = |η/B| = η/|B|` for `η≥0`.
    have habs :
        v - u = |((σ + η - A) / B) - ((σ - A) / B)| := by
      -- For two points `a,b`, `max a b - min a b = |a-b|`.
      simpa [u, v, abs_sub_comm] using (max_sub_min_eq_abs ((σ - A) / B) ((σ + η - A) / B))
    have hdiff :
        ((σ + η - A) / B) - ((σ - A) / B) = η / B := by
      field_simp [hB]
      ring
    have : |η / B| = η / |B| := by
      -- `|η/B| = |η|/|B|` and `|η|=η` since `η≥0`.
      simp [abs_div, abs_of_nonneg hη_nonneg]
    calc
      v - u = |((σ + η - A) / B) - ((σ - A) / B)| := habs
      _ = |η / B| := by simpa [hdiff]
      _ = η / |B| := this
  calc
    (ProbabilityTheory.gaussianReal 0 1) {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η}
        ≤ (ProbabilityTheory.gaussianReal 0 1) (Set.Icc u v) := hprob
    _ ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (Set.Icc u v) := hpdf
    _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ENNReal.ofReal (v - u) := by
          simp [hvol, mul_assoc]
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ENNReal.ofReal (η / |B|) := by
          simp [hlen]

lemma gaussianReal_preimage_Ioc_affine_le_of_abs_ge
    (A B σ η L : ℝ) (hB : L ≤ |B|) (hL_pos : 0 < L) (hη_nonneg : 0 ≤ η) :
    γ₁ {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η}
      ≤ pdfMaxENNReal * ENNReal.ofReal (η / L) := by
  have hB0 : B ≠ 0 := by
    have : 0 < |B| := lt_of_lt_of_le hL_pos hB
    exact abs_ne_zero.1 this.ne'
  have hmain :=
    gaussianReal_preimage_Ioc_affine_le_of_ne_zero (A := A) (B := B) (σ := σ) (η := η) hB0 hη_nonneg
  have hmono : ENNReal.ofReal (η / |B|) ≤ ENNReal.ofReal (η / L) := by
    have hL_nonneg : 0 ≤ L := le_of_lt hL_pos
    have habs_pos : 0 < |B| := lt_of_lt_of_le hL_pos hB
    have hdiv : η / |B| ≤ η / L := by
      have hrecip : (1 / |B| : ℝ) ≤ 1 / L := by
        exact one_div_le_one_div_of_le hL_pos hB
      -- Multiply by `η ≥ 0`.
      have := mul_le_mul_of_nonneg_left hrecip hη_nonneg
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact ENNReal.ofReal_le_ofReal hdiv
  calc
    γ₁ {t : ℝ | σ < A + t * B ∧ A + t * B ≤ σ + η}
        ≤ pdfMaxENNReal * ENNReal.ofReal (η / |B|) := by
            simpa [pdfMaxENNReal] using hmain
    _ ≤ pdfMaxENNReal * ENNReal.ofReal (η / L) := by
          gcongr

lemma gaussianPi_interval_eval_le_add_slopeSmall
    {m : ℕ} (q : MultilinearPoly (m + 1))
    (σ η L : ℝ) (hη_nonneg : 0 ≤ η) (hL_pos : 0 < L) :
    (gaussianPi (m + 1)) {z : Fin (m + 1) → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ≤
      (gaussianPi m) {y : Fin m → ℝ | |(polySlope q).eval y| ≤ L} +
        pdfMaxENNReal * ENNReal.ofReal (η / L) := by
  classical
  -- Rewrite `γ^{m+1}` as the pushforward of `γ^m × γ^1` under `extendLast`.
  have hmap := (Gaussian.gaussianPi_map_splitLast_symm m)
  -- Switch to the map measure.
  have hmeas :
      Measurable ((Gaussian.splitLast m).symm : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ)) :=
    (Gaussian.splitLast m).symm.measurable
  let E : Set (Fin (m + 1) → ℝ) := {z : Fin (m + 1) → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
  have hE_meas : MeasurableSet E := by
    have hq : Measurable fun z : Fin (m + 1) → ℝ => q.eval z :=
      Boolean.MultilinearPoly.measurable_eval (n := m + 1) q
    exact (hq measurableSet_Ioi).inter (hq measurableSet_Iic)
  have :
      (gaussianPi (m + 1)) E =
        ((gaussianPi m).prod γ₁) ((Gaussian.splitLast m).symm ⁻¹' E) := by
    rw [← hmap]
    rw [MeasureTheory.Measure.map_apply hmeas hE_meas]
  -- Use `Measure.prod_apply` to integrate 1D probabilities.
  have hprod :
      ((gaussianPi m).prod γ₁) ((Gaussian.splitLast m).symm ⁻¹' E)
        =
        ∫⁻ y : Fin m → ℝ, γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ∂(gaussianPi m) := by
    simpa using (MeasureTheory.Measure.prod_apply (μ := gaussianPi m) (ν := γ₁)
      (hs := (hE_meas.preimage hmeas)))
  rw [this, hprod]
  -- Pointwise bound each 1D section by "small slope" + `pdfMax * η/L`.
  have hsec :
      ∀ y : Fin m → ℝ,
        γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E))
          ≤ (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) +
              pdfMaxENNReal * ENNReal.ofReal (η / L) := by
    intro y
    -- Rewrite the section as an affine interval event.
    have hsection :
        Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E) =
          {t : ℝ | σ < (polyBase q).eval y + t * (polySlope q).eval y ∧
              (polyBase q).eval y + t * (polySlope q).eval y ≤ σ + η} := by
      ext t
      -- Expand `splitLast.symm` and the definition of `E`.
      have hmulti : Slice.IsMultilinearFn q.eval := by
        intro i x t'
        simpa using Boolean.MultilinearPoly.eval_update q x i t'
      have hdecomp :
          q.eval (Slice.HarmonicDecomp.extendLast y t) =
            (polyBase q).eval y + t * (polySlope q).eval y := by
        calc
          q.eval (Slice.HarmonicDecomp.extendLast y t)
              = Slice.HarmonicDecomp.base (fun z : Fin (m + 1) → ℝ => q.eval z) y
                  + t * Slice.HarmonicDecomp.slope (fun z : Fin (m + 1) → ℝ => q.eval z) y := by
                    simpa using Slice.HarmonicDecomp.extendLast_decomp
                      (F := fun z : Fin (m + 1) → ℝ => q.eval z) hmulti y t
          _ =
              (polyBase q).eval y
                + t * Slice.HarmonicDecomp.slope (fun z : Fin (m + 1) → ℝ => q.eval z) y := by
                  rw [Slice.HarmonicDecomp.polyBase_eval_eq_base]
          _ = (polyBase q).eval y + t * (polySlope q).eval y := by
                  rw [Slice.HarmonicDecomp.polySlope_eval_eq_slope]
      simp [E, Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, hdecomp]
    by_cases hs : |(polySlope q).eval y| ≤ L
    · -- trivial bound by `1` when the slope is small
      have : γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ≤ 1 := by
        have h :
            γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ≤ γ₁ Set.univ := by
          exact measure_mono (μ := γ₁)
            (Set.subset_univ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)))
        simpa using h
      have hnonneg : 0 ≤ pdfMaxENNReal * ENNReal.ofReal (η / L) := by positivity
      simpa [hs, add_assoc, add_left_comm, add_comm] using le_trans this (le_add_of_nonneg_right hnonneg)
    · have hs' : L ≤ |(polySlope q).eval y| := le_of_not_ge hs
      have hmain :
          γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E))
            ≤ pdfMaxENNReal * ENNReal.ofReal (η / L) := by
        -- Use the affine interval-mass bound with `|B| ≥ L`.
        simpa [hsection] using
          gaussianReal_preimage_Ioc_affine_le_of_abs_ge
            (A := (polyBase q).eval y) (B := (polySlope q).eval y)
            (σ := σ) (η := η) (L := L) hs' hL_pos hη_nonneg
      simpa [hs] using hmain
  -- Integrate the pointwise bound.
  have hlin :
      (∫⁻ y : Fin m → ℝ, γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ∂gaussianPi m)
        ≤
        (∫⁻ y : Fin m → ℝ, (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) ∂gaussianPi m) +
          pdfMaxENNReal * ENNReal.ofReal (η / L) := by
    -- `lintegral` comparison with an additive constant.
    have hconst :
        (∫⁻ _y : Fin m → ℝ, pdfMaxENNReal * ENNReal.ofReal (η / L) ∂gaussianPi m) =
          pdfMaxENNReal * ENNReal.ofReal (η / L) := by
      simp [gaussianPi]
    have hle :
        (∫⁻ y : Fin m → ℝ, γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ∂gaussianPi m)
          ≤
          ∫⁻ y : Fin m → ℝ,
            ((if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) +
              pdfMaxENNReal * ENNReal.ofReal (η / L)) ∂gaussianPi m := by
      refine MeasureTheory.lintegral_mono_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro y
      exact hsec y
    -- Split the `lintegral` of a sum.
    have hsum :
        (∫⁻ y : Fin m → ℝ,
            ((if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) +
              pdfMaxENNReal * ENNReal.ofReal (η / L)) ∂gaussianPi m)
          =
          (∫⁻ y : Fin m → ℝ, (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) ∂gaussianPi m) +
            ∫⁻ _y : Fin m → ℝ, pdfMaxENNReal * ENNReal.ofReal (η / L) ∂gaussianPi m := by
      simpa using (MeasureTheory.lintegral_add
        (f := fun y : Fin m → ℝ => (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0))
        (g := fun _y : Fin m → ℝ => pdfMaxENNReal * ENNReal.ofReal (η / L)))
    calc
      (∫⁻ y : Fin m → ℝ, γ₁ (Prod.mk y ⁻¹' ((Gaussian.splitLast m).symm ⁻¹' E)) ∂gaussianPi m)
          ≤
            ∫⁻ y : Fin m → ℝ,
              ((if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) +
                pdfMaxENNReal * ENNReal.ofReal (η / L)) ∂gaussianPi m := hle
      _ = (∫⁻ y : Fin m → ℝ, (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) ∂gaussianPi m) +
            ∫⁻ _y : Fin m → ℝ, pdfMaxENNReal * ENNReal.ofReal (η / L) ∂gaussianPi m := hsum
      _ = (∫⁻ y : Fin m → ℝ, (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) ∂gaussianPi m) +
            pdfMaxENNReal * ENNReal.ofReal (η / L) := by simp [hconst]
  -- Turn the `lintegral` of the indicator into a measure.
  have hind :
      (∫⁻ y : Fin m → ℝ, (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0) ∂gaussianPi m)
        = (gaussianPi m) {y : Fin m → ℝ | |(polySlope q).eval y| ≤ L} := by
    let S : Set (Fin m → ℝ) := {y : Fin m → ℝ | |(polySlope q).eval y| ≤ L}
    have hS_meas : MeasurableSet S := by
      have hmeasSlope : Measurable fun y : Fin m → ℝ => (polySlope q).eval y :=
        Boolean.MultilinearPoly.measurable_eval (n := m) (polySlope q)
      exact measurableSet_le (hmeasSlope.abs) measurable_const
    have hfun :
        (fun y : Fin m → ℝ => (if |(polySlope q).eval y| ≤ L then (1 : ENNReal) else 0)) =
          S.indicator (fun _ : Fin m → ℝ => (1 : ENNReal)) := by
      funext y
      by_cases hy : |(polySlope q).eval y| ≤ L <;> simp [S, hy]
    simp [hfun, S, hS_meas]
  simpa [hind] using hlin

end SmallBall

end Gaussian

end
