import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Gaussian.Linear.Form
import Gaussian.Hermite.Multi.Level1Projection

/-!
# The Gaussian lower tail

The soundness half of the Gaussian SDP-gap theorem of Khot–O'Donnell, *SDP gaps and UGC-hardness
for Max-Cut-Gain* (Section 5.2, the SDP gap on Gaussian space), uses the Gaussian counterpart of
`Probability.exists_rademacher_lower_tail`: a mean-zero Gaussian of variance `σ² ≤ 1` has
probability at least `exp(−4C/σ²)` outside `(-2, 2)`. The paper calls it the "heavy tail" property
and quotes it without proof.

* `exists_gaussian_one_dim_lower_tail`: the one-dimensional statement.  Unlike the Rademacher
  case, which has to boost from the `σ`-scale to level `2` by splitting the coordinates into
  blocks, a Gaussian gives the far tail directly: the window `[2,3]` has length `1` and the density
  is decreasing on it, so `P(|Z| ≥ 2) ≥ P(2 ≤ Z ≤ 3) ≥ φ(3) = e^{−9/(2v)}/√(2πv)`, and `v ≤ 1`
  turns the normalizing factor into a constant.  `C := 2 + log(2π)` then suffices.
* `exists_gaussian_linear_lower_tail`: the `d`-dimensional form for a linear form
  `x ↦ ∑ᵢ aᵢxᵢ` under the standard Gaussian `γᵈ`. By `Gaussian.gaussianReal_map_linearForm` the
  pushforward of `γᵈ` along the linear form is `N(0, ∑ᵢaᵢ²)`, so the two tail probabilities are
  equal.

The constant `C` is chosen before the dimension, so the bound is uniform in `d`.
-/

namespace Probability

open MeasureTheory

/-- **The one-dimensional Gaussian heavy-tail property.**

`P(|N(0,v)| ≥ 2) ≥ exp(−4C/v)` for `0 < v ≤ 1`, with `C := 2 + log(2π)`.

The window `[2,3]` has length `1` and the density is decreasing on it, so the tail is at least the
density at `3`, namely `e^{−9/(2v)}/√(2πv)`; and `v ≤ 1` gives `1/√(2πv) ≥ 1/√(2π)`. -/
theorem exists_gaussian_one_dim_lower_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : NNReal, 0 < (v : ℝ) → (v : ℝ) ≤ 1 →
      Real.exp (-(4 * C) / (v : ℝ))
        ≤ ((ProbabilityTheory.gaussianReal 0 v) {t : ℝ | 2 ≤ |t|}).toReal := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlogpi : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  refine ⟨2 + Real.log (2 * Real.pi), by linarith, ?_⟩
  set C : ℝ := 2 + Real.log (2 * Real.pi) with hCdef
  intro v hv0 hv1
  have hvne : v ≠ 0 := fun h => by simp [h] at hv0
  -- the window `[2,3]` sits inside the tail
  have hsub : Set.Icc (2 : ℝ) 3 ⊆ {t : ℝ | 2 ≤ |t|} := by
    intro x hx
    have h2 : (2 : ℝ) ≤ x := hx.1
    show (2 : ℝ) ≤ |x|
    rw [abs_of_nonneg (by linarith)]
    exact h2
  -- the density is at least its value at the right endpoint on that window
  set p3 : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-9 / (2 * v)) with hp3def
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hlow : ∀ x ∈ Set.Icc (2 : ℝ) 3, p3 ≤ ProbabilityTheory.gaussianPDFReal 0 v x := by
    intro x hx
    rw [ProbabilityTheory.gaussianPDFReal, hp3def]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hsqrt_pos))
    refine Real.exp_le_exp.mpr ?_
    have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    · linarith
  -- integrate the constant bound over the window
  have hint : p3 ≤ ∫ x in Set.Icc (2 : ℝ) 3, ProbabilityTheory.gaussianPDFReal 0 v x := by
    have hmono := MeasureTheory.setIntegral_mono_on
      (μ := MeasureTheory.volume) (f := fun _ : ℝ => p3)
      (g := fun x => ProbabilityTheory.gaussianPDFReal 0 v x)
      (by
        have hfin : MeasureTheory.IsFiniteMeasure
            (MeasureTheory.volume.restrict (Set.Icc (2 : ℝ) 3)) := by
          constructor
          rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
          exact ENNReal.ofReal_lt_top
        exact MeasureTheory.integrable_const p3)
      ((ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn)
      measurableSet_Icc hlow
    have hconst : ∫ _x in Set.Icc (2 : ℝ) 3, p3 = p3 := by
      rw [MeasureTheory.setIntegral_const]
      have hvol : MeasureTheory.volume.real (Set.Icc (2 : ℝ) 3) = 1 := by
        rw [MeasureTheory.measureReal_def, Real.volume_Icc]
        norm_num
      rw [hvol, one_smul]
    linarith [hconst ▸ hmono]
  -- convert to the measure
  have hIcc : ENNReal.ofReal p3 ≤ ProbabilityTheory.gaussianReal 0 v (Set.Icc (2 : ℝ) 3) := by
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ hvne]
    exact ENNReal.ofReal_le_ofReal hint
  have hmono2 : ProbabilityTheory.gaussianReal 0 v (Set.Icc (2 : ℝ) 3)
      ≤ ProbabilityTheory.gaussianReal 0 v {t : ℝ | 2 ≤ |t|} := measure_mono hsub
  have hfin : ProbabilityTheory.gaussianReal 0 v {t : ℝ | 2 ≤ |t|} ≠ ⊤ := measure_ne_top _ _
  have hp3nonneg : 0 ≤ p3 := by rw [hp3def]; positivity
  have htoReal : p3 ≤ (ProbabilityTheory.gaussianReal 0 v {t : ℝ | 2 ≤ |t|}).toReal := by
    have h := ENNReal.toReal_mono hfin (le_trans hIcc hmono2)
    rwa [ENNReal.toReal_ofReal hp3nonneg] at h
  refine le_trans ?_ htoReal
  -- the numeric comparison
  have hsq_le : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.sqrt_le_sqrt
    nlinarith [hpi, hv1, hv0]
  have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
    inv_anti₀ hsqrt_pos hsq_le
  have hlogsqrt : Real.log (Real.sqrt (2 * Real.pi)) = Real.log (2 * Real.pi) / 2 :=
    Real.log_sqrt (le_of_lt hpi)
  have hinv_exp : (Real.sqrt (2 * Real.pi))⁻¹
      = Real.exp (-(Real.log (2 * Real.pi) / 2)) := by
    rw [← hlogsqrt, Real.exp_neg, Real.exp_log hsqrt2pi]
  have hstep : Real.exp (-(4 * C) / (v : ℝ))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / (2 * (v : ℝ))) := by
    rw [hinv_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hvinv : (1 : ℝ) ≤ 1 / (v : ℝ) := by
      rw [le_div_iff₀ hv0]; linarith
    have h1 : -(4 * C) / (v : ℝ) = -((8 + 4 * Real.log (2 * Real.pi)) / (v : ℝ)) := by
      rw [hCdef]; ring_nf
    have h2 : -(Real.log (2 * Real.pi) / 2) + -9 / (2 * (v : ℝ))
        = -(Real.log (2 * Real.pi) / 2) - (9 / 2) / (v : ℝ) := by ring
    rw [h1, h2]
    have h3 : (9 / 2 : ℝ) / (v : ℝ) + Real.log (2 * Real.pi) / 2
        ≤ (8 + 4 * Real.log (2 * Real.pi)) / (v : ℝ) := by
      rw [div_add' _ _ _ (ne_of_gt hv0)] at *
      rw [div_le_div_iff_of_pos_right hv0]
      nlinarith [hlogpi, hvinv, hv0, hv1]
    linarith
  refine le_trans hstep ?_
  rw [hp3def]
  exact mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.exp_pos _))

/-- **The Gaussian heavy-tail property for a linear form.**

There is `C ≥ 1` such that for every `d`, every `a : Fin d → ℝ` with `∑ᵢ aᵢ² = σ²` and
`0 < σ² ≤ 1`, the standard Gaussian measure of `{x | 2 ≤ |∑ᵢ aᵢxᵢ|}` is at least `exp(−4C/σ²)`.

The pushforward of `γᵈ` along `x ↦ ∑ᵢaᵢxᵢ` is `N(0, ∑ᵢaᵢ²)`
(`Gaussian.gaussianReal_map_linearForm`), so this is `exists_gaussian_one_dim_lower_tail`. Unlike
`Probability.exists_rademacher_lower_tail`, no hypothesis on the size of the individual
coefficients is needed. -/
theorem exists_gaussian_linear_lower_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (a : Fin d → ℝ) (σsq : ℝ), 0 < σsq → σsq ≤ 1 →
      ∑ i, a i ^ 2 = σsq →
      Real.exp (-(4 * C) / σsq)
        ≤ ((gaussianPi d) {x : Fin d → ℝ | 2 ≤ |∑ i, a i * x i|}).toReal := by
  obtain ⟨C, hC, h1d⟩ := exists_gaussian_one_dim_lower_tail
  refine ⟨C, hC, ?_⟩
  intro d a σsq hσ0 hσ1 hsum
  set v : NNReal := ⟨∑ i, a i ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg (a i)⟩ with hvdef
  have hvcoe : (v : ℝ) = σsq := hsum
  have hL : Measurable (fun x : Fin d → ℝ => ∑ i, a i * x i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have hset : MeasurableSet {t : ℝ | 2 ≤ |t|} :=
    measurableSet_le measurable_const measurable_id.abs
  have hmap : (gaussianPi d).map (fun x : Fin d → ℝ => ∑ i, a i * x i)
      = ProbabilityTheory.gaussianReal 0 v := Gaussian.gaussianReal_map_linearForm d a
  have hmeas : (gaussianPi d) {x : Fin d → ℝ | 2 ≤ |∑ i, a i * x i|}
      = (ProbabilityTheory.gaussianReal 0 v) {t : ℝ | 2 ≤ |t|} := by
    rw [← hmap, MeasureTheory.Measure.map_apply hL hset]
    rfl
  rw [hmeas, ← hvcoe]
  exact h1d v (by rw [hvcoe]; exact hσ0) (by rw [hvcoe]; exact hσ1)

end Probability
