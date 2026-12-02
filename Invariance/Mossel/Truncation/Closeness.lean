import Invariance.Mossel.Truncation.MomentTail

/-!
# Closeness consequences of Mossel's truncation functional

In the proof of Mossel's Theorem 6.3, after applying Theorem 4.2 one knows that the Gaussian
replacement is close to `[0, 1]` in the sense of the truncation functional `ζ`, the second moment
of the distance to the interval. This file proves the finite Cauchy-Schwarz consequences used
there: if `X - clamp01 X` and `Y - clamp01 Y` have small second moments, the mean of `X` and the
mean of `X Y` are close to those of the clamped versions.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/--
Pointwise product perturbation by clamping to `[0,1]`: with `dx = x - clamp01 x` and
`dy = y - clamp01 y`, `|x y - clamp01 x · clamp01 y| ≤ |dx| |dy| + |dx| + |dy|`.

This is the pointwise inequality behind the Cauchy-Schwarz step after Mossel's Theorem 4.2.
-/
theorem abs_mul_sub_clamp01_mul_clamp01_le (x y : ℝ) :
    |x * y - clamp01 x * clamp01 y|
      ≤ |x - clamp01 x| * |y - clamp01 y| +
        |x - clamp01 x| + |y - clamp01 y| := by
  let dx := x - clamp01 x
  let dy := y - clamp01 y
  have hx : x = clamp01 x + dx := by
    dsimp [dx]
    ring
  have hy : y = clamp01 y + dy := by
    dsimp [dy]
    ring
  have hcx : |clamp01 x| ≤ 1 := by
    rw [abs_of_nonneg (clamp01_nonneg x)]
    exact clamp01_le_one x
  have hcy : |clamp01 y| ≤ 1 := by
    rw [abs_of_nonneg (clamp01_nonneg y)]
    exact clamp01_le_one y
  have hdxcy : |dx * clamp01 y| ≤ |dx| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg dx) hcy
  have hcxdy : |clamp01 x * dy| ≤ |dy| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg dy) hcx
  calc
    |x * y - clamp01 x * clamp01 y|
        = |dx * clamp01 y + clamp01 x * dy + dx * dy| := by
          dsimp [dx, dy]
          ring_nf
    _ ≤ |dx * clamp01 y + clamp01 x * dy| + |dx * dy| :=
          abs_add_le _ _
    _ ≤ |dx * clamp01 y| + |clamp01 x * dy| + |dx * dy| := by
          have h := abs_add_le (dx * clamp01 y) (clamp01 x * dy)
          linarith
    _ ≤ |dx| + |dy| + |dx * dy| := by
          linarith
    _ = |x - clamp01 x| * |y - clamp01 y| +
        |x - clamp01 x| + |y - clamp01 y| := by
          dsimp [dx, dy]
          rw [abs_mul]
          ring

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The mean shift caused by clamping is at most the square root of the second moment of the
clamping error: `|E X - E[clamp01 X]| ≤ √E[(X - clamp01 X)²]`. This is the mean-control step after
Mossel's Theorem 4.2 in the proof of Theorem 6.3.
-/
theorem abs_avg_sub_avg_clamp01_le_sqrt_secondMoment_clamp_error
    (P : FiniteProbabilityMass Ω) (X : Ω → ℝ) :
    |P.avg X - P.avg (fun ω : Ω => clamp01 (X ω))|
      ≤ Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
    (fun ω : Ω => X ω - clamp01 (X ω))).trans
      (avg_abs_le_sqrt_secondMoment P
        (fun ω : Ω => X ω - clamp01 (X ω)))

/--
Bilinear product closeness after clamping: with `ex = √E[(X - clamp01 X)²]` and
`ey = √E[(Y - clamp01 Y)²]`, `|E[XY] - E[clamp01 X · clamp01 Y]| ≤ ex ey + ex + ey`.

This is the product-control step after Mossel's Theorem 4.2
in the proof of Theorem 6.3.
-/
theorem abs_avg_mul_sub_avg_clamped_mul_le
    (P : FiniteProbabilityMass Ω) (X Y : Ω → ℝ) :
    |P.avg (fun ω : Ω => X ω * Y ω) -
        P.avg (fun ω : Ω => clamp01 (X ω) * clamp01 (Y ω))|
      ≤
    Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) *
        Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω)) +
      Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) +
      Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω)) := by
  let dx : Ω → ℝ := fun ω => X ω - clamp01 (X ω)
  let dy : Ω → ℝ := fun ω => Y ω - clamp01 (Y ω)
  have hmul :=
    avg_abs_mul_le_sqrt_secondMoment_mul_sqrt_secondMoment P dx dy
  have hmul' :
      P.avg (fun ω : Ω => |dx ω| * |dy ω|)
        ≤ Real.sqrt (P.secondMoment dx) * Real.sqrt (P.secondMoment dy) := by
    simpa [abs_mul] using hmul
  have hdx := avg_abs_le_sqrt_secondMoment P dx
  have hdy := avg_abs_le_sqrt_secondMoment P dy
  rw [← avg_sub]
  calc
    |P.avg (fun ω : Ω =>
        X ω * Y ω - clamp01 (X ω) * clamp01 (Y ω))|
        ≤
      P.avg (fun ω : Ω =>
        |X ω * Y ω - clamp01 (X ω) * clamp01 (Y ω)|) :=
        abs_avg_le_avg_abs P _
    _ ≤
      P.avg (fun ω : Ω =>
        |dx ω| * |dy ω| + |dx ω| + |dy ω|) := by
        exact P.avg_le_of_pointwise fun ω => by
          simpa [dx, dy] using abs_mul_sub_clamp01_mul_clamp01_le (X ω) (Y ω)
    _ =
      P.avg (fun ω : Ω => |dx ω| * |dy ω|) +
        P.avg (fun ω : Ω => |dx ω|) +
        P.avg (fun ω : Ω => |dy ω|) := by
        rw [Probability.FiniteProbabilityMass.avg_add,
          Probability.FiniteProbabilityMass.avg_add]
    _ ≤
        Real.sqrt (P.secondMoment dx) * Real.sqrt (P.secondMoment dy) +
        Real.sqrt (P.secondMoment dx) +
        Real.sqrt (P.secondMoment dy) := by
        linarith
    _ =
      Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) *
          Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω)) +
        Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) +
        Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω)) := by
        rfl

/--
Product closeness after clamping in terms of bounds on the error second moments: if
`E[(X - clamp01 X)²] ≤ δX` and `E[(Y - clamp01 Y)²] ≤ δY`, then
`|E[XY] - E[clamp01 X · clamp01 Y]| ≤ √δX √δY + √δX + √δY`.
-/
theorem abs_avg_mul_sub_avg_clamped_mul_le_of_errorSecondMoments
    (P : FiniteProbabilityMass Ω) (X Y : Ω → ℝ) {δX δY : ℝ}
    (hX : P.secondMoment (fun ω : Ω => X ω - clamp01 (X ω)) ≤ δX)
    (hY : P.secondMoment (fun ω : Ω => Y ω - clamp01 (Y ω)) ≤ δY) :
    |P.avg (fun ω : Ω => X ω * Y ω) -
        P.avg (fun ω : Ω => clamp01 (X ω) * clamp01 (Y ω))|
      ≤ Real.sqrt δX * Real.sqrt δY + Real.sqrt δX + Real.sqrt δY := by
  have hbase := abs_avg_mul_sub_avg_clamped_mul_le P X Y
  have hsqrtX :
      Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω))
        ≤ Real.sqrt δX :=
    Real.sqrt_le_sqrt hX
  have hsqrtY :
      Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω))
        ≤ Real.sqrt δY :=
    Real.sqrt_le_sqrt hY
  have hprod :
      Real.sqrt (P.secondMoment fun ω : Ω => X ω - clamp01 (X ω)) *
          Real.sqrt (P.secondMoment fun ω : Ω => Y ω - clamp01 (Y ω))
        ≤ Real.sqrt δX * Real.sqrt δY :=
    mul_le_mul hsqrtX hsqrtY (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
