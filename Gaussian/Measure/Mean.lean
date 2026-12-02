import Gaussian.Measure.Basic

/-!
# Gaussian mean

`gaussianMean n f = ∫ f dγⁿ` for `f : ℝⁿ → ℝ`, the expectation under the standard Gaussian.
-/

/-- The Gaussian mean `E[f] = ∫ f(x) dγⁿ(x)` of `f : ℝⁿ → ℝ`, where `γⁿ = gaussianPi n` is the
`n`-dimensional standard Gaussian measure. -/
noncomputable abbrev gaussianMean (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ (x : Fin n → ℝ), f x ∂gaussianPi n

namespace Gaussian

/-- `Gaussian.gaussianMean` is `_root_.gaussianMean`, available inside the `Gaussian` namespace. -/
noncomputable abbrev gaussianMean := _root_.gaussianMean

/-- Functions that agree pointwise have the same Gaussian mean. -/
lemma gaussianMean_eq_of_pointwise {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ x, f x = g x) :
    gaussianMean n f = gaussianMean n g := by
  unfold gaussianMean _root_.gaussianMean
  simp [hfg]

end Gaussian
