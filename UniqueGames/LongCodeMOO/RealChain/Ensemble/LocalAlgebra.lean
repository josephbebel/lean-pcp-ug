import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real

/-!
# Elementary inequalities for affine third moments

Real inequalities used in the third-moment estimates for an affine function `a + Z` of a mean-zero
variable `Z` in `UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive`: a pointwise
expansion bound for `|a + z|³` with `a ≥ 0`, identities for `x^{3/2}`, and the lower bound
`a³ + (3/4) a B + (1/8) B^{3/2} ≤ (a² + B)^{3/2}`.
-/

namespace UniqueGames
section

/-- For `a ≥ 0`: `|a + z|³ ≤ a³ + 3a²z + 3az² + |z|³`. -/
lemma abs_add_cube_le_nonneg
    {a z : ℝ} (ha : 0 ≤ a) :
    |a + z| ^ (3 : ℕ) ≤
      a ^ (3 : ℕ) + 3 * a ^ (2 : ℕ) * z + 3 * a * z ^ (2 : ℕ) + |z| ^ (3 : ℕ) := by
  by_cases hz : 0 ≤ z
  · have hsum : 0 ≤ a + z := by
      linarith
    rw [abs_of_nonneg hsum, abs_of_nonneg hz]
    ring_nf
    exact le_rfl
  · have hz' : z < 0 := lt_of_not_ge hz
    by_cases hsum : 0 ≤ a + z
    · rw [abs_of_nonneg hsum]
      have hzpow : z ^ (3 : ℕ) ≤ (-z) ^ (3 : ℕ) := by
        have hodd : z ^ (3 : ℕ) = -((-z) ^ (3 : ℕ)) := by
          ring
        nlinarith [sq_nonneg ((-z) ^ (1 : ℕ)), hodd]
      have habs : |z| ^ (3 : ℕ) = (-z) ^ (3 : ℕ) := by
        simp [abs_of_neg hz']
      nlinarith [hzpow, habs]
    · have hsum' : a + z < 0 := lt_of_not_ge hsum
      rw [abs_of_neg hsum', abs_of_neg hz']
      ring_nf
      have haux : 0 ≤ 2 * a ^ (3 : ℕ) + 6 * a ^ (2 : ℕ) * z + 6 * a * z ^ (2 : ℕ) := by
        have hs1 : 0 ≤ (a + (3 / 2 : ℝ) * z) ^ (2 : ℕ) := by
          positivity
        have hs2 : 0 ≤ z ^ (2 : ℕ) := by
          positivity
        nlinarith
      nlinarith [haux]

lemma rpow_three_halves_eq_sqrt_mul
    (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num]
  rw [Real.rpow_add_of_nonneg hx (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.rpow_one]

lemma rpow_three_halves_sq
    (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = x ^ (3 : ℕ) := by
  rw [rpow_three_halves_eq_sqrt_mul x hx]
  rw [pow_two]
  have hsq : Real.sqrt x * Real.sqrt x = x := by
    nlinarith [Real.sq_sqrt hx]
  calc
    (Real.sqrt x * x) * (Real.sqrt x * x) = (Real.sqrt x * Real.sqrt x) * (x * x) := by
      ring
    _ = x * (x * x) := by
      rw [hsq]
    _ = x ^ (3 : ℕ) := by
      ring

/-- For `a, B ≥ 0`: `a³ + (3/4) a B + (1/8) B^{3/2} ≤ (a² + B)^{3/2}`. -/
lemma affine_local_target_of_quarter_and_eighth
    {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * B + (1 / 8 : ℝ) * B ^ (3 / 2 : ℝ)
      ≤
    (a ^ (2 : ℕ) + B) ^ (3 / 2 : ℝ) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hs : (a ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = a ^ (3 : ℕ) := by
      rw [rpow_three_halves_eq_sqrt_mul (a ^ (2 : ℕ)) (by positivity)]
      have hsqrt' : Real.sqrt (a ^ (2 : ℕ)) = |a| := by
        simpa [pow_two] using (Real.sqrt_sq_eq_abs a)
      rw [hsqrt', abs_of_nonneg ha]
      ring
    simp [hs]
  · let s : ℝ := Real.sqrt B
    have hs0 : 0 ≤ s := by
      dsimp [s]
      exact Real.sqrt_nonneg B
    have hBsq : B = s ^ (2 : ℕ) := by
      dsimp [s]
      simpa [pow_two] using (Real.sq_sqrt hB).symm
    rw [hBsq]
    have hSrpow : (s ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = s ^ (3 : ℕ) := by
      rw [rpow_three_halves_eq_sqrt_mul (s ^ (2 : ℕ)) (by positivity)]
      have hs_sq : Real.sqrt (s ^ (2 : ℕ)) = s := by
        simpa [pow_two, abs_of_nonneg hs0] using (Real.sqrt_sq_eq_abs s)
      rw [hs_sq]
      ring
    rw [hSrpow]
    have hpoly :
        (a ^ (2 : ℕ) + s ^ (2 : ℕ)) ^ (3 : ℕ) -
            (a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * s ^ (2 : ℕ) + (1 / 8 : ℝ) * s ^ (3 : ℕ)) ^ (2 : ℕ)
          =
        s ^ (2 : ℕ) * (4 * a ^ (2 : ℕ) + 3 * s ^ (2 : ℕ)) *
          (24 * a ^ (2 : ℕ) - 4 * a * s + 21 * s ^ (2 : ℕ)) / 64 := by
      ring
    have hnonneg :
        0 ≤ s ^ (2 : ℕ) * (4 * a ^ (2 : ℕ) + 3 * s ^ (2 : ℕ)) *
          (24 * a ^ (2 : ℕ) - 4 * a * s + 21 * s ^ (2 : ℕ)) / 64 := by
      have hnonneg2 : 0 ≤ 24 * a ^ (2 : ℕ) - 4 * a * s + 21 * s ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (2 * a - s)]
      positivity
    have hsq :
        (a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * s ^ (2 : ℕ) + (1 / 8 : ℝ) * s ^ (3 : ℕ)) ^ (2 : ℕ)
          ≤
        (a ^ (2 : ℕ) + s ^ (2 : ℕ)) ^ (3 : ℕ) := by
      nlinarith [hpoly, hnonneg]
    have hleft_nonneg :
        0 ≤ a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * s ^ (2 : ℕ) + (1 / 8 : ℝ) * s ^ (3 : ℕ) := by
      positivity
    have hright_nonneg : 0 ≤ (a ^ (2 : ℕ) + s ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
      positivity
    have hsqr2 :
        (a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * s ^ (2 : ℕ) + (1 / 8 : ℝ) * s ^ (3 : ℕ)) ^ (2 : ℕ)
          ≤ ((a ^ (2 : ℕ) + s ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [rpow_three_halves_sq (a ^ (2 : ℕ) + s ^ (2 : ℕ)) (by positivity)]
      exact hsq
    have habs := sq_le_sq.mp hsqr2
    rw [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] at habs
    exact habs

end
end UniqueGames
