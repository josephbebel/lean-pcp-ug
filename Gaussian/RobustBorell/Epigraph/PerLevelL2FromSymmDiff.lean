import Gaussian.NoiseStability.BorellDefs
import Gaussian.NoiseOp.StronglyMeasurable
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.NoiseStability.Indicator
import Gaussian.OU.Indicator
import Gaussian.Measure.Range01.Distance

/-!
# `L²` distance of smoothed indicators is bounded by the symmetric difference

This file proves that for measurable sets `A, B ⊆ ℝⁿ` and `t ≥ 0`,

`‖P_t 1_A - P_t 1_B‖²_{L²(γⁿ)} ≤ γⁿ(A △ B)`.

Pointwise, `(E ξ)² ≤ E ξ²` (Cauchy–Schwarz) applied to the noise representation of `P_t`, with
`ξ = 1_A - 1_B` and `ξ² = 1_{A△B}`, gives `(P_t 1_A - P_t 1_B)² ≤ P_t 1_{A△B}`; integrating and
using that `P_t` preserves the Gaussian mean gives the bound.
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-! ## Basic measurability/integrability for Gaussian indicators -/

lemma measurable_gaussianIndicator (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    Measurable (gaussianIndicator (n := n) A) := by
  classical
  unfold gaussianIndicator setIndicator'
  exact Measurable.ite hA measurable_const measurable_const

lemma integrable_gaussianIndicator (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    MeasureTheory.Integrable (gaussianIndicator (n := n) A) γn := by
  classical
  refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
  · exact (measurable_gaussianIndicator (n := n) A hA).aestronglyMeasurable
  · refine Filter.Eventually.of_forall ?_
    intro x
    -- `‖1_A‖ ≤ 1` pointwise.
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]

lemma gaussianMean_gaussianIndicator (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    gaussianMean n (gaussianIndicator (n := n) A) = gaussianMeasure' n A := by
  classical
  unfold Gaussian.gaussianMean _root_.gaussianMean gaussianMeasure'
  -- Convert `gaussianIndicator` into a `Set.indicator`.
  have hInd :
      (fun x : Fin n → ℝ => gaussianIndicator (n := n) A x) =
        (Set.indicator A (fun _ : Fin n → ℝ => (1 : ℝ))) := by
    funext x
    simp only [gaussianIndicator, setIndicator', Set.indicator]
  simp only [hInd, hA, integral_indicator_const, Measure.real, smul_eq_mul, mul_one]

/-! ## Main bound: `‖P_t 1_A - P_t 1_B‖²₂ ≤ γ(A △ B)` -/

/-- For measurable `A, B ⊆ ℝⁿ` and `t ≥ 0`,
`‖P_t 1_A - P_t 1_B‖²_{L²(γⁿ)} ≤ γⁿ(A △ B)`. -/
lemma gaussianL2Distance'_sq_ornsteinUhlenbeck'_gaussianIndicator_le_gaussianMeasure_symmDiff
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (t : ℝ) (ht : 0 ≤ t) :
    (gaussianL2Distance' n
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))) ^ 2 ≤
      gaussianMeasure' n (symmDiff A B) := by
  classical
  let PtA : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A)
  let PtB : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)
  let PtD : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (symmDiff A B))
  have hPtA01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) A t
  have hPtB01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) B t
  have hPtD01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (symmDiff A B) t

  have h0 :
      0 ≤ ∫ x : Fin n → ℝ, (PtA x - PtB x) ^ 2 ∂γn :=
    MeasureTheory.integral_nonneg (fun _x => sq_nonneg _)
  have hsq :
      (gaussianL2Distance' n PtA PtB) ^ 2 =
        ∫ x : Fin n → ℝ, (PtA x - PtB x) ^ 2 ∂γn := by
    simp only [gaussianL2Distance', PtA, PtB, Real.sq_sqrt h0]

  -- Pointwise Jensen: `(P_t(1_A-1_B))^2 ≤ P_t((1_A-1_B)^2) = P_t(1_{A△B})`.
  have hpoint : ∀ x, (PtA x - PtB x) ^ 2 ≤ PtD x := by
    intro x
    -- Write `P_t` as an integral in the noise variable and apply Cauchy–Schwarz.
    let ρ : ℝ := Real.exp (-t)
    let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
    let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z => fun i => ρ * x i + σ * z i
    let fz : (Fin n → ℝ) → ℝ := fun z =>
      gaussianIndicator (n := n) A (φ z) - gaussianIndicator (n := n) B (φ z)
    have hfz_meas : Measurable fz := by
      -- Measurability follows from measurability of the indicators and continuity of `φ`.
      have hφ_meas : Measurable φ := by
        have : Continuous φ := by
          refine continuous_pi ?_
          intro i
          have hconst : Continuous fun _a : Fin n → ℝ => ρ * x i := continuous_const
          have hlin : Continuous fun a : Fin n → ℝ => σ * a i :=
            continuous_const.mul (continuous_apply i)
          exact (hconst.add hlin).congr (by
            intro a
            rfl)
        exact this.measurable
      have hAmeas : Measurable (gaussianIndicator (n := n) A) :=
        measurable_gaussianIndicator (n := n) A hA
      have hBmeas : Measurable (gaussianIndicator (n := n) B) :=
        measurable_gaussianIndicator (n := n) B hB
      exact (hAmeas.comp hφ_meas).sub (hBmeas.comp hφ_meas)
    have hfz_bdd : ∀ z, |fz z| ≤ 1 := by
      intro z
      -- `fz z ∈ {-1,0,1}`.
      unfold fz
      simp only [gaussianIndicator, setIndicator']; split_ifs <;> norm_num

    have hcs :
        (∫ z : Fin n → ℝ, fz z ∂γn) ^ 2 ≤ ∫ z : Fin n → ℝ, (fz z) ^ 2 ∂γn :=
      sq_integral_le_integral_sq_of_abs_le_one (μ := γn) (f := fz) hfz_meas hfz_bdd

    -- Identify the left integral as `PtA x - PtB x`.
    have hPt_sub :
        PtA x - PtB x = ∫ z : Fin n → ℝ, fz z ∂γn := by
      -- `ornsteinUhlenbeck'` is `gaussianNoiseOp` with parameter `ρ = exp(-t)`.
      have hφ_meas : Measurable φ := by
        have : Continuous φ := by
          refine continuous_pi ?_
          intro i
          have hconst : Continuous fun _a : Fin n → ℝ => ρ * x i := continuous_const
          have hlin : Continuous fun a : Fin n → ℝ => σ * a i :=
            continuous_const.mul (continuous_apply i)
          exact (hconst.add hlin).congr (by
            intro a
            rfl)
        exact this.measurable
      have hIntA :
          MeasureTheory.Integrable
            (fun z : Fin n → ℝ => gaussianIndicator (n := n) A (φ z)) γn := by
        refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
        · exact (measurable_gaussianIndicator (n := n) A hA).comp hφ_meas |>.aestronglyMeasurable
        · refine Filter.Eventually.of_forall ?_
          intro z
          by_cases hz : (φ z) ∈ A <;> simp [gaussianIndicator, setIndicator', hz]
      have hIntB :
          MeasureTheory.Integrable
            (fun z : Fin n → ℝ => gaussianIndicator (n := n) B (φ z)) γn := by
        refine MeasureTheory.Integrable.of_bound ?_ (1 : ℝ) ?_
        · exact (measurable_gaussianIndicator (n := n) B hB).comp hφ_meas |>.aestronglyMeasurable
        · refine Filter.Eventually.of_forall ?_
          intro z
          by_cases hz : (φ z) ∈ B <;> simp [gaussianIndicator, setIndicator', hz]
      -- Expand the definitions and use linearity of the integral.
      unfold PtA PtB ornsteinUhlenbeck' gaussianNoiseOp
      simp only [ρ, σ, φ, fz, MeasureTheory.integral_sub hIntA hIntB]

    -- Identify the right integral as `PtD x`.
    have hPt_sq :
        PtD x = ∫ z : Fin n → ℝ, (fz z) ^ 2 ∂γn := by
      have hDmeas : MeasurableSet (symmDiff A B) := by
        -- symmetric difference of measurable sets is measurable
        simpa [symmDiff] using (hA.diff hB).union (hB.diff hA)
      unfold PtD ornsteinUhlenbeck' gaussianNoiseOp
      -- Rewrite the integrand using the pointwise identity `(... )^2 = 1_{A△B}`.
      have : (fun z : Fin n → ℝ =>
          gaussianIndicator (n := n) (symmDiff A B) (φ z)) =
          (fun z : Fin n → ℝ => (fz z) ^ 2) := by
        funext z
        simp [fz, gaussianIndicator_sub_sq_eq_symmDiff (n := n) (A := A) (B := B) (x := φ z)]
      simp only [ρ, σ, φ, this]

    -- `(PtA x - PtB x)² ≤ ∫ fz² = PtD x`.
    have : (PtA x - PtB x) ^ 2 ≤ PtD x := by
      have hcs' : (PtA x - PtB x) ^ 2 ≤ PtD x := by
        have := hcs
        simpa [hPt_sub, hPt_sq] using this
      exact hcs'
    exact this

  -- Integrate the pointwise bound.
  have hPtA_meas : Measurable PtA := by
    unfold PtA ornsteinUhlenbeck'
    simpa using
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
        (gaussianIndicator (n := n) A) (measurable_gaussianIndicator (n := n) A hA)).measurable
  have hPtB_meas : Measurable PtB := by
    unfold PtB ornsteinUhlenbeck'
    simpa using
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
        (gaussianIndicator (n := n) B) (measurable_gaussianIndicator (n := n) B hB)).measurable
  have hPtD_meas : Measurable PtD := by
    have hDmeas : MeasurableSet (symmDiff A B) := by
      simpa [symmDiff] using (hA.diff hB).union (hB.diff hA)
    unfold PtD ornsteinUhlenbeck'
    simpa using
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
        (gaussianIndicator (n := n) (symmDiff A B)) (measurable_gaussianIndicator (n := n) (symmDiff A B) hDmeas)).measurable

  have h_int_left :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => (PtA x - PtB x) ^ 2) γn := by
    -- bounded by 1
    refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
    · exact (hPtA_meas.sub hPtB_meas).pow_const 2 |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro x
      have h0 : 0 ≤ (PtA x - PtB x) ^ 2 := by positivity
      have habs : |PtA x - PtB x| ≤ 1 := by
        -- `PtA x, PtB x ∈ [0,1]` since they are OU-smoothed indicators.
        have hA01 :
            0 ≤ PtA x ∧ PtA x ≤ 1 := by
          simpa [PtA] using hPtA01 x
        have hB01 :
            0 ≤ PtB x ∧ PtB x ≤ 1 := by
          simpa [PtB] using hPtB01 x
        exact abs_sub_le_one_of_zero_le_le_one hA01.1 hA01.2 hB01.1 hB01.2
      have hsquare : (PtA x - PtB x) ^ 2 ≤ 1 := by
        exact sq_le_one_of_abs_le_one_real habs
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hsquare

  have h_int_right :
      MeasureTheory.Integrable PtD γn := by
    -- `0 ≤ PtD ≤ 1`
    refine MeasureTheory.Integrable.of_bound hPtD_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have h0 : 0 ≤ PtD x := by
      simpa [PtD] using (hPtD01 x).1
    have h1 : PtD x ≤ 1 := by
      simpa [PtD] using (hPtD01 x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1

  have h_int_mono :
      (∫ x : Fin n → ℝ, (PtA x - PtB x) ^ 2 ∂γn) ≤ ∫ x : Fin n → ℝ, PtD x ∂γn := by
    refine MeasureTheory.integral_mono h_int_left h_int_right ?_
    intro x
    exact hpoint x

  -- Evaluate the RHS integral using mean preservation.
  have hDmeas : MeasurableSet (symmDiff A B) := by
    simpa [symmDiff] using (hA.diff hB).union (hB.diff hA)
  have hPtD_mean :
      gaussianMean n PtD = gaussianMean n (gaussianIndicator (n := n) (symmDiff A B)) := by
    -- `E[P_t g] = E[g]`.
    have hIntD : MeasureTheory.Integrable (gaussianIndicator (n := n) (symmDiff A B)) γn :=
      integrable_gaussianIndicator (n := n) (symmDiff A B) hDmeas
    -- `ornsteinUhlenbeck'_preserves_mean` expects `t ≥ 0`.
    simpa [PtD] using ornsteinUhlenbeck'_preserves_mean (n := n)
      (f := gaussianIndicator (n := n) (symmDiff A B)) hIntD t ht
  have hPtD_int :
      (∫ x : Fin n → ℝ, PtD x ∂γn) = gaussianMeasure' n (symmDiff A B) := by
    -- Rewrite as a `gaussianMean` and simplify.
    have h1 :
        (∫ x : Fin n → ℝ, PtD x ∂γn) = gaussianMean n PtD := by
      simp [Gaussian.gaussianMean, _root_.gaussianMean]
    -- Use mean preservation and then compute the mean of the indicator.
    rw [h1, hPtD_mean, gaussianMean_gaussianIndicator (n := n) (A := symmDiff A B) hDmeas]

  rw [hsq]
  exact le_trans h_int_mono (by simp only [hPtD_int, le_refl])

end

end Gaussian.RobustBorell
