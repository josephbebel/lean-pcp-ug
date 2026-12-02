import Gaussian.Hypercontractivity.OU.SqrtTwoStatement
import Gaussian.OU.Positivity

/-!
# Reduction of the `L² → L³` estimate to nonnegative functions

Since `|U_ρ f| ≤ U_ρ |f|` pointwise (`abs_gaussianNoiseOp_le_gaussianNoiseOp_abs`, from
positivity of the Gaussian noise operator), the Gaussian `L² → L³` estimate at `ρ = 1/√2` for
all `f` follows from the case `f ≥ 0` applied to `|f|`
(`mooGaussianOUHypercontractiveSqrtTwo_of_nonneg`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The Gaussian `L² → L³` estimate at `ρ = 1/√2` for nonnegative functions: for every
measurable `f ≥ 0` with `f²` integrable, `(U_ρ f)³` is integrable and
`E[(U_ρ f)³] ≤ E[f²]^{3/2}`. -/
def MooGaussianOUHypercontractiveSqrtTwoNonneg : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
    Measurable f →
    Integrable (fun z => (f z) ^ (2 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) →
    (∀ z, 0 ≤ f z) →
    Integrable (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)

/-- The nonnegative case of the Gaussian `L² → L³` estimate at `ρ = 1/√2` implies the general
case `MooGaussianOUHypercontractiveSqrtTwo`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_nonneg
    (h_nonneg : MooGaussianOUHypercontractiveSqrtTwoNonneg) :
    MooGaussianOUHypercontractiveSqrtTwo := by
  intro n f hf_meas hf_int
  have habs_meas : Measurable (fun z => |f z|) := hf_meas.abs
  have habs_int :
      Integrable (fun z => ((fun z => |f z|) z) ^ (2 : ℕ))
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [pow_two] using hf_int
  have hnonneg_abs : ∀ z, 0 ≤ |f z| := fun z => abs_nonneg _
  have hnonneg_case :=
    h_nonneg (n := n) (fun z => |f z|) habs_meas habs_int hnonneg_abs
  have habs_noise_nonneg :
      ∀ z, 0 ≤ gaussianNoiseOp n (1 / Real.sqrt 2) (fun y => |f y|) z := by
    intro z
    unfold gaussianNoiseOp
    refine MeasureTheory.integral_nonneg ?_
    intro y
    exact hnonneg_abs _
  have hleft_stronglyMeasurable :
      MeasureTheory.StronglyMeasurable
        (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) := by
    convert
      ((stronglyMeasurable_gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) f hf_meas).norm.pow 3)
      using 1
  have hleft_aestronglyMeasurable :
      MeasureTheory.AEStronglyMeasurable
        (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    exact hleft_stronglyMeasurable.aestronglyMeasurable
  have hleft_int :
      Integrable (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ))
        (Gaussian.gaussianPi n) := by
    refine Integrable.mono' hnonneg_case.1 hleft_aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have hle :=
      pow_le_pow_left₀ (by positivity)
        (abs_gaussianNoiseOp_le_gaussianNoiseOp_abs
          (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) f z) 3
    simpa [Real.norm_eq_abs, abs_of_nonneg (habs_noise_nonneg z)] using hle
  calc
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ))
      ≤
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) (fun y => |f y|) z) ^ (3 : ℕ)) := by
      exact MeasureTheory.integral_mono_ae hleft_int hnonneg_case.1 <|
        Filter.Eventually.of_forall fun z =>
          pow_le_pow_left₀ (by positivity)
            (abs_gaussianNoiseOp_le_gaussianNoiseOp_abs
              (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) f z) 3
    _ ≤
      (Gaussian.gaussianMean n (fun z => ((fun z => |f z|) z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) :=
        hnonneg_case.2
    _ =
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with z
        simp [pow_two]

end

end Gaussian
