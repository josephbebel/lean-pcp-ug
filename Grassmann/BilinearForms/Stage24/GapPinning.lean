import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.Stage24.HalfVariance
import Grassmann.BilinearForms.PhaseKernel.StableTwoSet
import Probability.Average.L2

/-!
# Row width two: gap pinning in odd directions

This file proves the gap-pinning lemma used in the row-width-two stability argument. An affine
Walsh function `f + β (-1)^{v ⬝ x}` (the conditional expectation of a function on the two halves
`v ⬝ x = 0` and `v ⬝ x = 1`) has, in every direction `t` with `v ⬝ t = 1`, derivative
`-2β (-1)^{v ⬝ x}`, whose distance to `{-1, 1}` is the constant `|2|β| - 1|`. So if `F` is within
`L²` distance `e` of the affine model and its derivative in direction `t` is within `L²` distance
`δ` of the signs, then `|2|β| - 1| ≤ δ + 2e`
(`abs_two_mul_abs_beta_sub_one_le_of_odd_derivative`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The distance from a real number to its nearest sign, i.e. to `{-1, 1}`. -/
def distanceToSign (r : ℝ) : ℝ :=
  |((roundSign r : Sign) : ℝ) - r|

/-- Nearest-sign distance depends only on the magnitude of its argument. -/
theorem distanceToSign_eq_abs_abs_sub_one (r : ℝ) :
    distanceToSign r = abs (|r| - 1) := by
  by_cases hr : 0 ≤ r
  · simp [distanceToSign, roundSign, hr, abs_of_nonneg hr, abs_sub_comm]
  · have hrneg : r < 0 := lt_of_not_ge hr
    simp [distanceToSign, roundSign, hr, abs_of_neg hrneg, abs_sub_comm]
    rw [show -r - 1 = -(r + 1) by ring, abs_neg]

/-- Distance to the two-point sign set is `1`-Lipschitz. -/
theorem distanceToSign_le_add_abs_sub (r s : ℝ) :
    distanceToSign s ≤ distanceToSign r + |r - s| := by
  have hnearest := sq_sub_roundSign_le_sq_sub_sign (roundSign r) s
  have habs : |((roundSign s : Sign) : ℝ) - s| ≤
      |((roundSign r : Sign) : ℝ) - s| := by
    nlinarith [sq_abs (((roundSign s : Sign) : ℝ) - s),
      sq_abs (((roundSign r : Sign) : ℝ) - s),
      abs_nonneg (((roundSign s : Sign) : ℝ) - s),
      abs_nonneg (((roundSign r : Sign) : ℝ) - s)]
  calc
    distanceToSign s ≤ |((roundSign r : Sign) : ℝ) - s| := habs
    _ = |(((roundSign r : Sign) : ℝ) - r) + (r - s)| := by ring_nf
    _ ≤ |((roundSign r : Sign) : ℝ) - r| + |r - s| := abs_add_le _ _
    _ = distanceToSign r + |r - s| := rfl

/-- Squared `L²` energy of one translation derivative is at most four times the original
energy. -/
theorem avg_sq_additiveDerivative_le_four_mul_avg_sq {q : ℕ}
    (E : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    Probability.avg (fun x ↦ additiveDerivative t E x ^ 2) ≤
      4 * Probability.avg (fun x ↦ E x ^ 2) := by
  calc
    Probability.avg (fun x ↦ additiveDerivative t E x ^ 2) ≤
        Probability.avg (fun x ↦ 2 * E (x + t) ^ 2 + 2 * E x ^ 2) := by
      apply Probability.avg_le_avg
      intro x
      unfold additiveDerivative
      nlinarith [sq_nonneg (E (x + t) + E x)]
    _ = 2 * Probability.avg (fun x ↦ E (x + t) ^ 2) +
        2 * Probability.avg (fun x ↦ E x ^ 2) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    _ = 4 * Probability.avg (fun x ↦ E x ^ 2) := by
      rw [avg_add_right t (fun x ↦ E x ^ 2)]
      ring

/-- `L²` norm of a translation derivative is at most twice the original `L²` norm. -/
theorem sqrt_avg_sq_additiveDerivative_le_two_mul_sqrt_avg_sq {q : ℕ}
    (E : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    Real.sqrt (Probability.avg (fun x ↦ additiveDerivative t E x ^ 2)) ≤
      2 * Real.sqrt (Probability.avg (fun x ↦ E x ^ 2)) := by
  calc
    Real.sqrt (Probability.avg (fun x ↦ additiveDerivative t E x ^ 2)) ≤
        Real.sqrt (4 * Probability.avg (fun x ↦ E x ^ 2)) := by
      exact Real.sqrt_le_sqrt (avg_sq_additiveDerivative_le_four_mul_avg_sq E t)
    _ = 2 * Real.sqrt (Probability.avg (fun x ↦ E x ^ 2)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num

/-- The affine Walsh function `x ↦ f + beta * (-1)^{v ⬝ x}`. -/
def affineWalshModel {q : ℕ} (f beta : ℝ) (v : Fin q → F2)
    (x : Fin q → F2) : ℝ :=
  f + beta * Grassmann.f2Sign (dotProduct v x)

/-- In a direction `t` with `v ⬝ t = 1` the Walsh character changes sign, so the affine Walsh
function has derivative `-2 * beta * (-1)^{v ⬝ x}`. -/
theorem additiveDerivative_affineWalshModel_of_dotProduct_eq_one {q : ℕ}
    (f beta : ℝ) (v t x : Fin q → F2) (ht : dotProduct v t = 1) :
    additiveDerivative t (affineWalshModel f beta v) x =
      -2 * beta * Grassmann.f2Sign (dotProduct v x) := by
  unfold additiveDerivative affineWalshModel
  have hadd : dotProduct v (x + t) = dotProduct v x + dotProduct v t := by
    change dotFunctional v (x + t) = dotFunctional v x + dotFunctional v t
    exact map_add (dotFunctional v) x t
  rw [hadd, ht, Grassmann.f2Sign_add,
    Grassmann.f2Sign_one]
  ring

/-- Along an odd direction, the affine Walsh derivative has constant nearest-sign
distance `|2 * |beta| - 1|`. -/
theorem distanceToSign_additiveDerivative_affineWalshModel_of_dotProduct_eq_one
    {q : ℕ} (f beta : ℝ) (v t x : Fin q → F2) (ht : dotProduct v t = 1) :
    distanceToSign (additiveDerivative t (affineWalshModel f beta v) x) =
      |2 * |beta| - 1| := by
  rw [distanceToSign_eq_abs_abs_sub_one,
    additiveDerivative_affineWalshModel_of_dotProduct_eq_one f beta v t x ht]
  congr 2
  rcases f2_eq_zero_or_one (dotProduct v x) with hzero | hone
  · simp [hzero]
  · simp [hone]

/-- Gap pinning: if `v ⬝ t = 1`, `F` is within `L²` distance `e` of `affineWalshModel f beta v`,
and the derivative of `F` in direction `t` is within `L²` distance `delta` of `{-1, 1}`, then
`|2 * |beta| - 1| ≤ delta + 2 * e`. -/
theorem abs_two_mul_abs_beta_sub_one_le_of_odd_derivative {q : ℕ}
    (F : (Fin q → F2) → ℝ) (f beta delta e : ℝ)
    (v t : Fin q → F2) (ht : dotProduct v t = 1)
    (hmodel : Real.sqrt (Probability.avg (fun x ↦
      (F x - affineWalshModel f beta v x) ^ 2)) ≤ e)
    (hsign : Real.sqrt (Probability.avg (fun x ↦
      distanceToSign (additiveDerivative t F x) ^ 2)) ≤ delta) :
    |2 * |beta| - 1| ≤ delta + 2 * e := by
  let M := affineWalshModel f beta v
  let E : (Fin q → F2) → ℝ := fun x ↦ F x - M x
  have hderivativeEq : ∀ x,
      additiveDerivative t F x - additiveDerivative t M x =
        additiveDerivative t E x := by
    intro x
    simp only [additiveDerivative, E]
    ring
  have hderivativeL2 : Real.sqrt (Probability.avg (fun x ↦
      (additiveDerivative t F x - additiveDerivative t M x) ^ 2)) ≤ 2 * e := by
    rw [show (fun x ↦ (additiveDerivative t F x - additiveDerivative t M x) ^ 2) =
        (fun x ↦ additiveDerivative t E x ^ 2) by
      funext x
      rw [hderivativeEq]]
    calc
      Real.sqrt (Probability.avg (fun x ↦ additiveDerivative t E x ^ 2)) ≤
          2 * Real.sqrt (Probability.avg (fun x ↦ E x ^ 2)) :=
        sqrt_avg_sq_additiveDerivative_le_two_mul_sqrt_avg_sq E t
      _ ≤ 2 * e := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hmodel
  have hsignL1 : Probability.avg (fun x ↦ distanceToSign (additiveDerivative t F x)) ≤
      delta := by
    calc
      Probability.avg (fun x ↦ distanceToSign (additiveDerivative t F x)) =
          Probability.avg (fun x ↦ |distanceToSign (additiveDerivative t F x)|) := by
        apply Probability.avg_eq_of_const
        intro x
        symm
        exact abs_of_nonneg (abs_nonneg _)
      _ ≤ Real.sqrt (Probability.avg (fun x ↦
          distanceToSign (additiveDerivative t F x) ^ 2)) :=
        Probability.avg_abs_le_sqrt_avg_sq_finite _
      _ ≤ delta := hsign
  have hderivativeL1 : Probability.avg (fun x ↦
      |additiveDerivative t F x - additiveDerivative t M x|) ≤ 2 * e := by
    exact (Probability.avg_abs_le_sqrt_avg_sq_finite
      (fun x ↦ additiveDerivative t F x - additiveDerivative t M x)).trans hderivativeL2
  calc
    |2 * |beta| - 1| = Probability.avg (fun _x : Fin q → F2 ↦ |2 * |beta| - 1|) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun x ↦ distanceToSign (additiveDerivative t F x) +
        |additiveDerivative t F x - additiveDerivative t M x|) := by
      apply Probability.avg_le_avg
      intro x
      rw [← distanceToSign_additiveDerivative_affineWalshModel_of_dotProduct_eq_one
        f beta v t x ht]
      exact distanceToSign_le_add_abs_sub _ _
    _ = Probability.avg (fun x ↦ distanceToSign (additiveDerivative t F x)) +
        Probability.avg (fun x ↦
          |additiveDerivative t F x - additiveDerivative t M x|) := Probability.avg_add _ _
    _ ≤ delta + 2 * e := add_le_add hsignL1 hderivativeL1

end
end Grassmann.BilinearForms
