import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.BilinearForms.Fiber.Cylinder.CylinderUnionFourier

/-!
# Exact centered moments of the cylinder union

Second and fourth moments of the cylinder union indicator.
-/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean
open Classical
open scoped BigOperators

/-- The centered union indicator has variance `mu(1-mu)`, equation (2.8). -/
theorem avg_centered_crossCylinderUnion_sq {n : ℕ} (t : BinaryVector n) :
    Probability.avg (fun x => (crossCylinderUnionIndicator t x -
      Probability.avg (crossCylinderUnionIndicator t)) ^ 2) =
    Probability.avg (crossCylinderUnionIndicator t) *
      (1 - Probability.avg (crossCylinderUnionIndicator t)) := by
  classical
  let f := crossCylinderUnionIndicator t
  let mu := Probability.avg f
  change Probability.avg (fun x => (f x - mu) ^ 2) = mu * (1 - mu)
  have hpoint : (fun x => (f x - mu) ^ 2) =
      fun x => (1 - 2 * mu) * f x + mu ^ 2 := by
    funext x
    by_cases hx : crossCylinderUnion t x
    · simp [f, crossCylinderUnionIndicator, hx]
      ring
    · simp [f, crossCylinderUnionIndicator, hx]
  rw [hpoint, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
  change (1 - 2 * mu) * mu + mu ^ 2 = mu * (1 - mu)
  ring

/-- The exact fourth moment from Section 2.3, before dividing by the
squared second moment in equation (2.11). -/
theorem avg_centered_crossCylinderUnion_fourth {n : ℕ} (t : BinaryVector n) :
    Probability.avg (fun x => (crossCylinderUnionIndicator t x -
      Probability.avg (crossCylinderUnionIndicator t)) ^ 4) =
    Probability.avg (crossCylinderUnionIndicator t) *
      (1 - Probability.avg (crossCylinderUnionIndicator t)) ^ 4 +
      (1 - Probability.avg (crossCylinderUnionIndicator t)) *
        Probability.avg (crossCylinderUnionIndicator t) ^ 4 := by
  classical
  let f := crossCylinderUnionIndicator t
  let mu := Probability.avg f
  change Probability.avg (fun x => (f x - mu) ^ 4) =
    mu * (1 - mu) ^ 4 + (1 - mu) * mu ^ 4
  have hpoint : (fun x => (f x - mu) ^ 4) =
      fun x => ((1 - mu) ^ 4 - mu ^ 4) * f x + mu ^ 4 := by
    funext x
    by_cases hx : crossCylinderUnion t x
    · simp [f, crossCylinderUnionIndicator, hx]
    · simp [f, crossCylinderUnionIndicator, hx]
      ring
  rw [hpoint, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
  change ((1 - mu) ^ 4 - mu ^ 4) * mu + mu ^ 4 =
    mu * (1 - mu) ^ 4 + (1 - mu) * mu ^ 4
  ring

/-- Equation (2.11): exact relative fourth moment of the actual nonconstant
partition-rank-two Fourier projection. This is the equality, not its limit. -/
theorem crossCylinderUnion_projection_kurtosis {n : ℕ} (t : BinaryVector n)
    (ht : t ≠ 0) :
    let h : TensorSpace n n n → ℝ := fun T =>
      ∑ A : TensorSpace n n n, if IsPartitionRankAtMostTwo A ∧ A ≠ 0 then
        tensorFourierCoeff (crossCylinderUnionIndicator t) A * tensorCharacter A T else 0
    let mu := Probability.avg (crossCylinderUnionIndicator t)
    Probability.avg (fun T => h T ^ 4) / Probability.avg (fun T => h T ^ 2) ^ 2 =
      ((1 - mu) ^ 3 + mu ^ 3) / (mu * (1 - mu)) := by
  dsimp only
  simp_rw [crossCylinderUnion_nonconstantProjection t ht]
  rw [avg_centered_crossCylinderUnion_fourth, avg_centered_crossCylinderUnion_sq]
  let mu := Probability.avg (crossCylinderUnionIndicator t)
  change (mu * (1 - mu) ^ 4 + (1 - mu) * mu ^ 4) / (mu * (1 - mu)) ^ 2 =
    ((1 - mu) ^ 3 + mu ^ 3) / (mu * (1 - mu))
  by_cases h0 : mu = 0
  · simp [h0]
  by_cases h1 : 1 - mu = 0
  · simp [h1]
  field_simp

end Grassmann.BilinearForms.Cylinders
