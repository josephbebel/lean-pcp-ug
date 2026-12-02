import Gaussian.Anticoncentration.DensityBounds
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.CDF.Interval
import Gaussian.Measure.L2Distance
import Gaussian.Measure.Basic

/-!
# Gaussian interval mass via affine approximation

A Gaussian anti-concentration bound obtained by comparison with an affine functional, for use in
the CDF corollaries of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*,
CCC 2016).

The main result, `gaussianPi_real_interval_le_of_l2_close_affine`, is a direct interval-mass
comparison: if a function `u` is close in Gaussian `L²` to a normalized affine functional, then
the Gaussian mass of any short interval level set of `u` is controlled by

1. the corresponding affine interval mass, and
2. a Chebyshev error term coming from the `L²` distance.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

local notation3 "γ₁" => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))

lemma interval_preimage_subset_union_abs_sub
    {n : ℕ} (u a : (Fin n → ℝ) → ℝ)
    (σ η t : ℝ) (ht_nonneg : 0 ≤ t) :
    {x | σ < u x ∧ u x ≤ σ + η} ⊆
      {x | σ - t < a x ∧ a x ≤ σ + η + t} ∪
        {x | t ≤ |u x - a x|} := by
  intro x hx
  by_cases hclose : t ≤ |u x - a x|
  · exact Or.inr hclose
  · left
    have hclose' : |u x - a x| < t := lt_of_not_ge hclose
    have hleft : a x > σ - t := by
      by_contra hax
      have hsub : t ≤ u x - a x := by linarith [hx.1, hax]
      have habs : t ≤ |u x - a x| := by
        calc
          t ≤ u x - a x := hsub
          _ ≤ |u x - a x| := le_abs_self _
      exact hclose habs
    have hright : a x ≤ σ + η + t := by
      by_contra hax
      have hsub : t ≤ a x - u x := by linarith [hax, hx.2]
      have hnonneg : 0 ≤ a x - u x := by linarith
      have habs : t ≤ |u x - a x| := by
        calc
          t ≤ a x - u x := hsub
          _ = |a x - u x| := by rw [abs_of_nonneg hnonneg]
          _ = |u x - a x| := by rw [abs_sub_comm]
      exact hclose habs
    exact ⟨hleft, hright⟩

/-- Chebyshev's inequality: the Gaussian mass of `{x | t ≤ |u x - a x|}` is at most
`‖u - a‖₂² / t²`. -/
lemma gaussianPi_real_abs_sub_ge_le_l2Sq_div
    {n : ℕ} {u a : (Fin n → ℝ) → ℝ}
    (hL2 : Integrable (fun x : Fin n → ℝ => (u x - a x) ^ 2) (gaussianPi n))
    {t : ℝ} (ht : 0 < t) :
    (gaussianPi n).real {x | t ≤ |u x - a x|} ≤
      (gaussianL2Distance' n u a) ^ 2 / t ^ 2 := by
  have hnonneg : 0 ≤ᵐ[(gaussianPi n)] fun x : Fin n → ℝ => (u x - a x) ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have hmarkov :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := gaussianPi n) hnonneg hL2 (t ^ 2)
  have hset :
      {x | t ^ 2 ≤ (u x - a x) ^ 2} = {x | t ≤ |u x - a x|} := by
    ext x
    have ht_nonneg : 0 ≤ t := le_of_lt ht
    constructor
    · intro hx
      have hx' : t ^ 2 ≤ |u x - a x| ^ 2 := by simpa [sq_abs] using hx
      have hsqrt := Real.sqrt_le_sqrt hx'
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg] using hsqrt
    · intro hx
      have hx0 : t ≤ |u x - a x| := hx
      have hx' : t ^ 2 ≤ |u x - a x| ^ 2 := by
        have hmul := mul_le_mul hx0 hx0 ht_nonneg (abs_nonneg _)
        simpa [sq] using hmul
      simpa [sq_abs] using hx'
  have hnonneg_int : 0 ≤ ∫ x : Fin n → ℝ, (u x - a x) ^ 2 ∂(gaussianPi n) := by
    exact integral_nonneg (fun x => sq_nonneg _)
  have hsq :
      (gaussianL2Distance' n u a) ^ 2 =
        ∫ x : Fin n → ℝ, (u x - a x) ^ 2 ∂(gaussianPi n) := by
    unfold gaussianL2Distance'
    rw [Real.sq_sqrt]
    exact hnonneg_int
  have htsq_pos : 0 < t ^ 2 := by positivity
  rw [hset] at hmarkov
  have hdiv : (gaussianPi n).real {x | t ≤ |u x - a x|} ≤
      (∫ x : Fin n → ℝ, (u x - a x) ^ 2 ∂(gaussianPi n)) / t ^ 2 := by
    exact (le_div_iff₀ htsq_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmarkov)
  simpa [hsq] using hdiv

/-- For a unit vector `v`, the Gaussian mass of `{x | σ < ⟨v, x⟩ + c ≤ σ + η}` is at most
`η / √(2π)`, since `⟨v, x⟩` is a standard Gaussian with density bounded by `1 / √(2π)`. -/
lemma gaussianPi_real_interval_affine_le
    {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i) ^ 2 = 1)
    (c σ η : ℝ) (hη_nonneg : 0 ≤ η) :
    (gaussianPi n).real {x | σ < linearFunctional v x + c ∧ linearFunctional v x + c ≤ σ + η} ≤
      (1 / Real.sqrt (2 * Real.pi)) * η := by
  have hpre :
      {x | σ < linearFunctional v x + c ∧ linearFunctional v x + c ≤ σ + η} =
        (linearFunctional v) ⁻¹' Set.Ioc (σ - c) (σ + η - c) := by
    ext x
    constructor
    · intro hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmap :
      Measure.map (linearFunctional v) (gaussianPi n) = γ₁ := by
    simpa [gaussianPi] using (gaussianPi_map_linearFunctional (n := n) v hv)
  calc
    (gaussianPi n).real {x | σ < linearFunctional v x + c ∧ linearFunctional v x + c ≤ σ + η}
      = (Measure.map (linearFunctional v) (gaussianPi n)).real (Set.Ioc (σ - c) (σ + η - c)) := by
          rw [hpre, MeasureTheory.Measure.real, MeasureTheory.Measure.real]
          rw [Measure.map_apply (linearFunctional_measurable v) measurableSet_Ioc]
    _ = (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).real (Set.Ioc (σ - c) (σ + η - c)) := by
          rw [hmap]
    _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ((σ + η - c) - (σ - c)) := by
          have hle :=
            Gaussian.gaussianReal_le_volume_mul_pdfMax (s := Set.Ioc (σ - c) (σ + η - c))
          have hvol :
              volume (Set.Ioc (σ - c) (σ + η - c)) = ENNReal.ofReal ((σ + η - c) - (σ - c)) := by
            rw [volume_Ioc]
          have hrhs_ne_top :
              ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (Set.Ioc (σ - c) (σ + η - c)) ≠ ⊤ := by
            rw [hvol]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
          have hle' :
              ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) (Set.Ioc (σ - c) (σ + η - c))).toReal
                ≤
              (ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) *
                volume (Set.Ioc (σ - c) (σ + η - c))).toReal := by
            exact (ENNReal.toReal_le_toReal (by finiteness) hrhs_ne_top).2 hle
          have hconst_nonneg : 0 ≤ (1 / Real.sqrt (2 * Real.pi) : ℝ) := by positivity
          have hlen_nonneg : 0 ≤ (σ + η - c) - (σ - c) := by linarith
          have htoReal_rhs :
              (ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) *
                volume (Set.Ioc (σ - c) (σ + η - c))).toReal =
                (1 / Real.sqrt (2 * Real.pi)) * ((σ + η - c) - (σ - c)) := by
            rw [hvol, ENNReal.toReal_mul]
            rw [ENNReal.toReal_ofReal hconst_nonneg, ENNReal.toReal_ofReal hlen_nonneg]
          calc
            ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) (Set.Ioc (σ - c) (σ + η - c))).toReal
              ≤ (ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) *
                  volume (Set.Ioc (σ - c) (σ + η - c))).toReal := hle'
            _ = (1 / Real.sqrt (2 * Real.pi)) * ((σ + η - c) - (σ - c)) := htoReal_rhs
    _ = (1 / Real.sqrt (2 * Real.pi)) * η := by ring

/-- If `u` is `L²`-close to the affine functional `x ↦ ⟨v, x⟩ + c` with `‖v‖₂ = 1`, then for
every `t > 0` the Gaussian mass of `{x | σ < u x ≤ σ + η}` is at most
`(η + 2t) / √(2π) + ‖u - (⟨v, ·⟩ + c)‖₂² / t²`. -/
theorem gaussianPi_real_interval_le_of_l2_close_affine
    {n : ℕ} (u : (Fin n → ℝ) → ℝ)
    (v : Fin n → ℝ) (hv : ∑ i, (v i) ^ 2 = 1)
    (c σ η t : ℝ)
    (hη_nonneg : 0 ≤ η)
    (ht : 0 < t)
    (hL2 : Integrable
      (fun x : Fin n → ℝ => (u x - (linearFunctional v x + c)) ^ 2) (gaussianPi n)) :
    (gaussianPi n).real {x | σ < u x ∧ u x ≤ σ + η} ≤
      (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
        (gaussianL2Distance' n u (fun x => linearFunctional v x + c)) ^ 2 / t ^ 2 := by
  let A : Set (Fin n → ℝ) := {x | σ < u x ∧ u x ≤ σ + η}
  let B : Set (Fin n → ℝ) := {x | σ - t < linearFunctional v x + c ∧
    linearFunctional v x + c ≤ σ + η + t}
  let E : Set (Fin n → ℝ) := {x | t ≤ |u x - (linearFunctional v x + c)|}
  have hsub : A ⊆ B ∪ E := by
    intro x hx
    exact interval_preimage_subset_union_abs_sub
      (u := u) (a := fun y => linearFunctional v y + c) (σ := σ) (η := η) (t := t) (le_of_lt ht) hx
  have hA_le : (gaussianPi n).real A ≤ (gaussianPi n).real (B ∪ E) := by
    exact MeasureTheory.measureReal_mono hsub
  have hunion :
      (gaussianPi n).real (B ∪ E) ≤ (gaussianPi n).real B + (gaussianPi n).real E :=
    MeasureTheory.measureReal_union_le B E
  have hB :
      (gaussianPi n).real B ≤ (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) := by
    have hB0 :=
      gaussianPi_real_interval_affine_le (n := n) (v := v) hv c (σ - t) (η + 2 * t)
        (by linarith [hη_nonneg, le_of_lt ht])
    have hBset :
        B = {x | σ - t < linearFunctional v x + c ∧
          linearFunctional v x + c ≤ σ - t + (η + 2 * t)} := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, by linarith [hx.2]⟩
      · intro hx
        exact ⟨hx.1, by linarith [hx.2]⟩
    rw [hBset]
    exact hB0
  have hE :
      (gaussianPi n).real E ≤
        (gaussianL2Distance' n u (fun x => linearFunctional v x + c)) ^ 2 / t ^ 2 := by
    simpa [E] using
      gaussianPi_real_abs_sub_ge_le_l2Sq_div
        (n := n) (u := u) (a := fun x => linearFunctional v x + c) hL2 ht
  calc
    (gaussianPi n).real {x | σ < u x ∧ u x ≤ σ + η} = (gaussianPi n).real A := rfl
    _ ≤ (gaussianPi n).real (B ∪ E) := hA_le
    _ ≤ (gaussianPi n).real B + (gaussianPi n).real E := hunion
    _ ≤ (1 / Real.sqrt (2 * Real.pi)) * (η + 2 * t) +
          (gaussianL2Distance' n u (fun x => linearFunctional v x + c)) ^ 2 / t ^ 2 := by
            linarith

end

end
