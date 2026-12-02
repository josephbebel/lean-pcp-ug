import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Gaussian.Measure.CauchySchwarz

/-!
# Gaussian mean of a centered Lipschitz test function

The cutoff argument in the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer
(CCC 2016) leaves the term `|gaussianMeanP n p (centeredAtZero ψ (harmonicExtension f))|`. This
file bounds it by the Lipschitz constant of `ψ` times the Gaussian L2 norm of the harmonic
extension (`abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Gaussian

variable {n r : ℕ}

/-- For a `C`-Lipschitz `ψ`, `|E_{𝒢_p}[ψ(f) - ψ(0)]| ≤ C * sqrt (E_{𝒢_p}[f²])`, where `f` is the
harmonic extension of a slice function. -/
lemma abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq
    (f : Slice n r → ℝ) (p : ℝ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ) :
    |gaussianMeanP n p (fun x => centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))|
      ≤ (C : ℝ) *
        Real.sqrt (gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ))) := by
  classical
  -- Unfold `gaussianMeanP` to an integral over `gaussianPi`.
  unfold gaussianMeanP Gaussian.gaussianMean
  let μ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μ := by infer_instance
  -- Abbreviate the affine pullback used in `gaussianMeanP`.
  let HE : (Fin n → ℝ) → ℝ :=
    fun x =>
      harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i)
  have hHE_meas : AEStronglyMeasurable HE μ := by
    -- `harmonicExtension` is continuous, hence measurable, and so is the affine map.
    have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
      MultilinearPoly.harmonicExtension_continuous f
    have hcontAff :
        Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
      refine continuous_pi ?_
      intro i
      -- `x ↦ p + c * x i`
      exact continuous_const.add (continuous_const.mul (continuous_apply i))
    have hmeas : Measurable HE := (hcontHE.comp hcontAff).measurable
    exact hmeas.aestronglyMeasurable
  have hHE_int_sq : Integrable (fun x : Fin n → ℝ => (HE x) ^ (2 : ℕ)) μ := by
    -- Integrability of the squared harmonic extension under the Gaussian.
    simpa [HE, Gaussian.gaussianPi, μ] using
      (GaussianIntegrability.integrable_harmonicExtension_sq_affine_gaussianPi (n := n) (r := r) f p)
  -- First, bound the integral of the centered test by the integral of its absolute value.
  have habs :
      |∫ x, centeredAtZero ψ (HE x) ∂μ|
        ≤ ∫ x, |centeredAtZero ψ (HE x)| ∂μ := by
    simpa using (MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := fun x => centeredAtZero ψ (HE x)))
  -- Then pointwise `|centeredAtZero ψ| ≤ C * |·|`.
  have hpoint : (fun x => |centeredAtZero ψ (HE x)|) ≤ᵐ[μ] fun x => (C : ℝ) * |HE x| := by
    filter_upwards with x
    exact le_trans (abs_centeredAtZero_le_lipschitz_mul_abs (C := C) (ψ := ψ) hψ (HE x)) (le_rfl)
  have hint :
      (∫ x, |centeredAtZero ψ (HE x)| ∂μ) ≤ (C : ℝ) * (∫ x, |HE x| ∂μ) := by
    -- Integrate the pointwise inequality (both sides are integrable).
    have : IsFiniteMeasure μ := by infer_instance
    have hHE_memLp : MemLp HE 2 μ := by
      -- `HE ∈ L2` since `HE^2` is integrable.
      exact (memLp_two_iff_integrable_sq (μ := μ) hHE_meas).2 (by
        simpa [pow_two] using hHE_int_sq)
    have hHE_int : Integrable HE μ := by
      -- `L2` implies `L1` for finite measures.
      exact hHE_memLp.integrable (hq1 := by norm_num)
    have hHE_int_abs : Integrable (fun x : Fin n → ℝ => |HE x|) μ := hHE_int.abs
    have hC_nonneg : 0 ≤ (C : ℝ) := by exact_mod_cast (show (0 : NNReal) ≤ C from bot_le)
    have hψ0_lip : LipschitzWith C (centeredAtZero ψ) :=
      LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
    have hHE_measurable : Measurable HE := by
      have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
        MultilinearPoly.harmonicExtension_continuous f
      have hcontAff :
          Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
        refine continuous_pi ?_
        intro i
        exact continuous_const.add (continuous_const.mul (continuous_apply i))
      exact (hcontHE.comp hcontAff).measurable
    have h_int_R : Integrable (fun x : Fin n → ℝ => (C : ℝ) * |HE x|) μ :=
      (hHE_int_abs.const_mul (C : ℝ))
    have h_int_L : Integrable (fun x : Fin n → ℝ => |centeredAtZero ψ (HE x)|) μ := by
      -- Compare to the integrable bound `x ↦ (C:ℝ) * |HE x|`.
      have h_meas_L : AEStronglyMeasurable (fun x : Fin n → ℝ => |centeredAtZero ψ (HE x)|) μ := by
        have hmeas : Measurable (fun x : Fin n → ℝ => centeredAtZero ψ (HE x)) :=
          (hψ0_lip.continuous.measurable.comp hHE_measurable)
        -- Use the measurable norm and then lift it to `AEStronglyMeasurable`.
        simpa only [Real.norm_eq_abs] using hmeas.norm.aestronglyMeasurable
      refine MeasureTheory.Integrable.mono (μ := μ) h_int_R h_meas_L ?_
      filter_upwards with x
      -- `‖|a|‖ = |a| ≤ (C:ℝ) * |HE x|`.
      have hx : |centeredAtZero ψ (HE x)| ≤ (C : ℝ) * |HE x| :=
        abs_centeredAtZero_le_lipschitz_mul_abs (C := C) (ψ := ψ) hψ (HE x)
      simpa [Real.norm_eq_abs, abs_abs] using hx
    have hle : (∫ x, |centeredAtZero ψ (HE x)| ∂μ) ≤ ∫ x, (C : ℝ) * |HE x| ∂μ :=
      MeasureTheory.integral_mono_ae (μ := μ) h_int_L h_int_R hpoint
    -- Pull out the constant.
    have hconst :
        (∫ x : Fin n → ℝ, (C : ℝ) * |HE x| ∂μ) = (C : ℝ) * (∫ x : Fin n → ℝ, |HE x| ∂μ) := by
      simpa using (MeasureTheory.integral_const_mul (μ := μ) (r := (C : ℝ)) (f := fun x => |HE x|))
    simpa [hconst, mul_assoc] using hle
  -- Finally, `E|HE| ≤ sqrt(E[HE^2])`.
  have hL1L2 :
      (∫ x, |HE x| ∂μ) ≤ Real.sqrt (∫ x, (HE x) ^ (2 : ℕ) ∂μ) :=
    integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure (μ := μ) HE hHE_meas hHE_int_sq

  calc
    |∫ x, centeredAtZero ψ (HE x) ∂μ|
        ≤ ∫ x, |centeredAtZero ψ (HE x)| ∂μ := habs
    _ ≤ (C : ℝ) * (∫ x, |HE x| ∂μ) := hint
    _ ≤ (C : ℝ) * Real.sqrt (∫ x, (HE x) ^ (2 : ℕ) ∂μ) := by
          gcongr
    _ = (C : ℝ) *
        Real.sqrt (gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ))) := by
          have hmean :
              (∫ x : Fin n → ℝ, (HE x) ^ (2 : ℕ) ∂μ) =
                gaussianMeanP n p
                  (fun x => (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ)) := by
            simp [gaussianMeanP, Gaussian.gaussianMean, _root_.gaussianMean, HE, μ]
          rw [hmean]

end

end

end
end Invariance.FKMW
