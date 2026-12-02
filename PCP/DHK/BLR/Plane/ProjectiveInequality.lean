import Mathlib.Tactic

/-!
# Numeric projective-count inequality for the folded BLR plane

The two-dimensional homogeneous BLR lower bound reduces to a count over projective directions.
This file proves the real inequality that turns the count of determinant-zero pairs and
nondegenerate all-zero triples into the cubic lower bound for the best linear agreement.
-/

namespace PCP.DHK

namespace HadLintest

/--
For reals `q ≥ 2` and `0 ≤ r ≤ q + 1` (the field size and the number of zero projective
directions), `(1 + r (q - 1))³ ≤ q² (q³ + q² - q + (q - 1) r (r - 1) (r - 2))`.
The left side is the cube of the zero-fiber size `1 + r (q - 1)`.
-/
theorem blrPlane_projective_count_ineq
    {q r : ℝ} (hq : 2 ≤ q) (hr0 : 0 ≤ r) (hr : r ≤ q + 1) :
    (1 + r * (q - 1)) ^ (3 : ℕ) ≤
      q ^ (2 : ℕ) *
        (q ^ (3 : ℕ) + q ^ (2 : ℕ) - q +
          (q - 1) * r * (r - 1) * (r - 2)) := by
  let s : ℝ := q + 1 - r
  have hs0 : 0 ≤ s := by
    dsimp [s]
    linarith
  have hsle : s ≤ q + 1 := by
    dsimp [s]
    linarith
  have hcoef : 0 ≤ 2 * q - 1 := by
    linarith
  have hs_sq : s ^ (2 : ℕ) ≤ (q + 1) * s := by
    nlinarith [hs0, hsle]
  have hterm :
      (2 * q - 1) * s ^ (2 : ℕ) ≤ (2 * q - 1) * ((q + 1) * s) :=
    mul_le_mul_of_nonneg_left hs_sq hcoef
  have hbracket :
      0 ≤ q ^ (2 : ℕ) + 3 * q ^ (2 : ℕ) * s -
        (2 * q - 1) * s ^ (2 : ℕ) := by
    nlinarith [hterm, hq]
  have hdiff :
      q ^ (2 : ℕ) *
          (q ^ (3 : ℕ) + q ^ (2 : ℕ) - q +
            (q - 1) * r * (r - 1) * (r - 2)) -
        (1 + r * (q - 1)) ^ (3 : ℕ)
        =
      (q - 1) * s *
        (q ^ (2 : ℕ) + 3 * q ^ (2 : ℕ) * s -
          (2 * q - 1) * s ^ (2 : ℕ)) := by
    dsimp [s]
    ring
  have hnonneg :
      0 ≤
        q ^ (2 : ℕ) *
            (q ^ (3 : ℕ) + q ^ (2 : ℕ) - q +
              (q - 1) * r * (r - 1) * (r - 2)) -
          (1 + r * (q - 1)) ^ (3 : ℕ) := by
    rw [hdiff]
    have hq1 : 0 ≤ q - 1 := by
      linarith
    exact mul_nonneg (mul_nonneg hq1 hs0) hbracket
  linarith

end HadLintest

end PCP.DHK
