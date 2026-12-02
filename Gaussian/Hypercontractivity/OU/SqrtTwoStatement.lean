import Gaussian.NoiseOp.Basic

/-!
# Statement of the Gaussian `L² → L³` estimate at `ρ = 1/√2`

The Gaussian Ornstein–Uhlenbeck hypercontractive estimate `‖U_{1/√2} f‖₃ ≤ ‖f‖₂`, stated as a
`Prop` in terms of the Gaussian noise operator only.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

/-- The Gaussian `L² → L³` hypercontractive estimate at correlation `ρ = 1 / √2`: for every
dimension `n` and every measurable `f` with `f²` integrable,
`E[|U_ρ f|³] ≤ E[f²]^{3/2}`, where `U_ρ = gaussianNoiseOp n ρ`. -/
def MooGaussianOUHypercontractiveSqrtTwo : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
    Measurable f →
    Integrable (fun z => (f z) ^ (2 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) →
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)

end

end Gaussian
