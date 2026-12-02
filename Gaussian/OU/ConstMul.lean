import Gaussian.Measure.Mean
import Gaussian.NoiseOp.Basic

/-!
# Constant multiples under the noise operator and Gaussian means

The noise operator `gaussianNoiseOp n ρ` commutes with multiplication by a constant `c`, and the
Gaussian means of `(c f)²` and `(c f)³` are `c²` and `c³` times those of `f²` and `f³`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

lemma gaussianNoiseOp_const_mul
    {n : ℕ} (ρ c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    gaussianNoiseOp n ρ (fun z => c * f z) =
      fun z => c * gaussianNoiseOp n ρ f z := by
  funext x
  unfold gaussianNoiseOp
  rw [MeasureTheory.integral_const_mul]

lemma gaussianMean_sq_const_mul
    {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun z => (c * f z) ^ (2 : ℕ)) =
      c ^ (2 : ℕ) * Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
  rw [Gaussian.gaussianMean, _root_.gaussianMean, _root_.gaussianMean]
  have hrew :
      (fun z => (c * f z) ^ (2 : ℕ)) = fun z => c ^ (2 : ℕ) * (f z) ^ (2 : ℕ) := by
    funext z
    ring
  rw [hrew, MeasureTheory.integral_const_mul]

lemma gaussianMean_cube_const_mul
    {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun z => (c * f z) ^ (3 : ℕ)) =
      c ^ (3 : ℕ) * Gaussian.gaussianMean n (fun z => (f z) ^ (3 : ℕ)) := by
  rw [Gaussian.gaussianMean, _root_.gaussianMean, _root_.gaussianMean]
  have hrew :
      (fun z => (c * f z) ^ (3 : ℕ)) = fun z => c ^ (3 : ℕ) * (f z) ^ (3 : ℕ) := by
    funext z
    ring
  rw [hrew, MeasureTheory.integral_const_mul]

end

end Gaussian
