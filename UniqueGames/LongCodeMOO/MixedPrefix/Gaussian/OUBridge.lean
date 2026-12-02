import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.NoiseOpReduction
import Gaussian.NoiseOp.Basic
import Gaussian.Hypercontractivity.OU.SqrtTwoStatement

/-!
# Hermite noise operator and the Ornstein–Uhlenbeck operator

This file identifies the Hermite-side noise operator `Gaussian.noiseOp` with the Gaussian
Ornstein–Uhlenbeck operator `gaussianNoiseOp`, and transfers the `L² → L³` hypercontractive
inequality at noise rate `1/√2` from the latter to the former.
-/

namespace UniqueGames
section

open MeasureTheory Gaussian

noncomputable section

lemma noiseOp_eq_gaussianNoiseOp
    {n : ℕ} (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    noiseOp ρ f = gaussianNoiseOp n ρ f := by
  funext x
  simp [noiseOp, gaussianNoiseOp, _root_.gaussianPi]


/-- Ornstein–Uhlenbeck hypercontractivity at `1/√2`, stated for `gaussianNoiseOp`, implies the
same inequality for `noiseOp`. -/
theorem mooGaussianNoiseOpHypercontractiveSqrtTwo_of_OU
    (hOU : MooGaussianOUHypercontractiveSqrtTwo) :
    MooGaussianNoiseOpHypercontractiveSqrtTwo := by
  intro n f hf_meas hf_int
  rw [noiseOp_eq_gaussianNoiseOp (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) f]
  simpa [one_div] using (hOU (n := n) f hf_meas hf_int)

end

end
end UniqueGames
