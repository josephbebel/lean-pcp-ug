import Gaussian.Hypercontractivity.Coordinate.LogSobolev

/-!
# The coordinate log-Sobolev inequality by induction on dimension

This file casts the Gaussian log-Sobolev inequality on `Fin n → ℝ` as an induction on `n`: the
case `n = 0` is proved here (`mooGaussianCoordinateLogSobolevEntropyFormAt_zero`), and the
inequality in every dimension follows from the induction step
`MooGaussianCoordinateLogSobolevEntropyStep`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The Gaussian log-Sobolev inequality in entropy form in dimension `n`: for every positive `C¹`
function `g` on `Fin n → ℝ`, `Ent_γ(g) ≤ ½ ∫ |∇g|²/g dγ`.

No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions). For `n ≥ 1` this makes the statement false, as for
`GaussianCoordinateLogSobolevEntropyForm`: a bounded positive `g` with infinite Fisher
information, such as `2 + sin (exp (x²))` in one coordinate, has right side `0` and positive
entropy. It holds for `n = 0` and is otherwise used only as a hypothesis. -/
def MooGaussianCoordinateLogSobolevEntropyFormAt (n : ℕ) : Prop :=
  ∀ (g : (Fin n → ℝ) → ℝ),
    (∀ x, 0 < g x) →
    ContDiff ℝ 1 g →
    gaussianEntropyCoord n g ≤
      ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian n

lemma mooGaussianCoordinateLogSobolevEntropyForm_iff_forall :
    GaussianCoordinateLogSobolevEntropyForm ↔
      ∀ n, MooGaussianCoordinateLogSobolevEntropyFormAt n := by
  constructor
  · intro h n g hg_pos hg_smooth
    exact h g hg_pos hg_smooth
  · intro h n g hg_pos hg_smooth
    exact h n g hg_pos hg_smooth

/-- The induction step for the coordinate log-Sobolev inequality: for every `n`, the inequality in
dimension `n` implies it in dimension `n + 1`. -/
def MooGaussianCoordinateLogSobolevEntropyStep : Prop :=
  ∀ n, MooGaussianCoordinateLogSobolevEntropyFormAt n →
    MooGaussianCoordinateLogSobolevEntropyFormAt (n + 1)

/-- The log-Sobolev inequality in dimension `0`, where every function is constant. -/
theorem mooGaussianCoordinateLogSobolevEntropyFormAt_zero :
    MooGaussianCoordinateLogSobolevEntropyFormAt 0 := by
  intro g hg_pos hg_smooth
  let x0 : Fin 0 → ℝ := fun i => nomatch i
  have hg_const : ∀ x, g x = g x0 := by
    intro x
    exact congrArg g (Subsingleton.elim x x0)
  have h_int_log :
      ∫ x, g x * Real.log (g x) ∂Gaussian.coordinateGaussian 0 = g x0 * Real.log (g x0) := by
    have hfun : (fun x => g x * Real.log (g x)) = fun _ => g x0 * Real.log (g x0) := by
      funext x
      rw [hg_const x]
    rw [hfun]
    simp [Gaussian.coordinateGaussian]
  have h_int :
      ∫ x, g x ∂Gaussian.coordinateGaussian 0 = g x0 := by
    have hfun : (fun x => g x) = fun _ => g x0 := by
      funext x
      rw [hg_const x]
    rw [hfun]
    simp [Gaussian.coordinateGaussian]
  have h_rhs :
      ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin 0, (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian 0 = 0 := by
    have hfun :
        (fun x => (1 / 2 : ℝ) * ((∑ i : Fin 0, (gradient' g x i) ^ (2 : ℕ)) / g x)) = fun _ => 0 := by
      funext x
      simp
    rw [hfun]
    simp [Gaussian.coordinateGaussian]
  rw [gaussianEntropyCoord, h_int_log, h_int, h_rhs]
  have hg0 : 0 < g x0 := hg_pos x0
  nlinarith

theorem mooGaussianCoordinateLogSobolevEntropyFormAt_of_zero_and_step
    (h0 : MooGaussianCoordinateLogSobolevEntropyFormAt 0)
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    ∀ n, MooGaussianCoordinateLogSobolevEntropyFormAt n := by
  intro n
  induction n with
  | zero =>
      simpa using h0
  | succ n ih =>
      exact hstep n ih

theorem mooGaussianCoordinateLogSobolevEntropyForm_of_zero_and_step
    (h0 : MooGaussianCoordinateLogSobolevEntropyFormAt 0)
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    GaussianCoordinateLogSobolevEntropyForm := by
  rw [mooGaussianCoordinateLogSobolevEntropyForm_iff_forall]
  exact mooGaussianCoordinateLogSobolevEntropyFormAt_of_zero_and_step h0 hstep

/-- The induction step alone gives the coordinate log-Sobolev inequality in every dimension. -/
theorem mooGaussianCoordinateLogSobolevEntropyForm_of_step
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    GaussianCoordinateLogSobolevEntropyForm := by
  exact mooGaussianCoordinateLogSobolevEntropyForm_of_zero_and_step
    mooGaussianCoordinateLogSobolevEntropyFormAt_zero hstep

theorem mooGaussianEuclideanLogSobolevSq_of_coordinate_zero_and_step
    (h0 : MooGaussianCoordinateLogSobolevEntropyFormAt 0)
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_coordinate
      (mooGaussianCoordinateLogSobolevEntropyForm_of_zero_and_step h0 hstep)

theorem mooGaussianEuclideanLogSobolevSq_of_coordinate_step
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_coordinate_zero_and_step
      mooGaussianCoordinateLogSobolevEntropyFormAt_zero hstep

end

end Gaussian
