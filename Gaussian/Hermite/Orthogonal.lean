import Gaussian.Hermite.Integral
import Gaussian.Hermite.IntegralZero

/-!
# Orthogonality of univariate Hermite polynomials

`∫ h_m h_n dγ = n! · δ_{m,n}` for the probabilists' Hermite polynomials.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
/-- Orthogonality of univariate Hermite polynomials: `∫ h_m(x) h_n(x) dγ(x) = n! · δ_{m,n}`.

The diagonal case is `integral_hermite_sq_gaussianReal`. Off the diagonal, if one index is `0`
the integral is `∫ h_k dγ = 0`; otherwise `integral_hermite_recursion` reduces `(m, n)` to
`(m - 1, n - 1)`. -/
theorem integral_hermite_mul_hermite_gaussianReal (m n : ℕ) :
    ∫ x, aeval x (hermite m) * aeval x (hermite n) ∂(gaussianReal 0 1) =
      if m = n then n.factorial else 0 := by
  by_cases hmn : m = n
  · -- If m = n: use integral_hermite_sq_gaussianReal
    simp only [hmn, ↓reduceIte]
    rw [show (fun x => aeval x (hermite n) * aeval x (hermite n)) =
        (fun x => (aeval x (hermite n))^2) by funext x; ring]
    exact integral_hermite_sq_gaussianReal n
  · -- If m ≠ n: reduce both indices until one of them is 0
    simp only [hmn, ↓reduceIte]
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · -- m = 0
      subst hm0
      simp only [hermite_zero, map_one, one_mul]
      rcases n with _ | n'
      · exact absurd rfl hmn
      · convert integral_hermite_pos_zero (n' + 1) (by omega) using 1
        simp only [Nat.cast_zero]
    · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · -- n = 0
        subst hn0
        simp only [hermite_zero, map_one, mul_one]
        rcases m with _ | m'
        · exact absurd rfl hmn
        · convert integral_hermite_pos_zero (m' + 1) (by omega) using 1
          simp only [Nat.cast_zero]
      · -- m ≥ 1 and n ≥ 1
        -- Apply recursion: ∫ h_m h_n dγ = m · ∫ h_{m-1} h_{n-1} dγ
        rw [integral_hermite_recursion m n hn_pos]
        -- m - 1 ≠ n - 1 since m ≠ n
        have hmn' : m - 1 ≠ n - 1 := fun h => hmn (Nat.sub_one_cancel hm_pos hn_pos h)
        -- `∫ h_{m-1} h_{n-1} dγ = 0` by induction
        have hrec : ∫ x, aeval x (hermite (m - 1)) * aeval x (hermite (n - 1)) ∂gaussianReal 0 1 =
            if m - 1 = n - 1 then (n - 1).factorial else 0 :=
          integral_hermite_mul_hermite_gaussianReal (m - 1) (n - 1)
        simp only [hmn', ↓reduceIte] at hrec
        rw [hrec]
        simp only [Nat.cast_zero, mul_zero]
end Gaussian
