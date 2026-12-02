import Gaussian.Hermite.Approximants.SuperlevelBasics
import Gaussian.Hermite.Multi.ApproximantGrowth

namespace Gaussian

open GaussianBV

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

lemma superlevelApprox_mul_hermiteMulti_has_poly_growth
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (α : Fin n → ℕ) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖superlevelApprox (n := n) u t k x * hermiteMulti (n := n) α x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  have hA_bound : ∀ x : Rn(n), ‖superlevelApprox (n := n) u t k x‖ ≤ 1 := by
    intro x
    have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
      (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
    have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
      (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  exact boundedApproximant_mul_hermiteMulti_has_poly_growth (n := n)
    (A := superlevelApprox (n := n) u t k) (α := α) hA_bound

/--
Polynomial growth for the Frechet derivative of `x ↦ superlevelApprox(x) * H_α(x)`, assuming a
coordinate gradient-growth bound for `u`.

This is the only place where the hypotheses on `u` enter the Hermite bookkeeping for
`superlevelApprox`.
-/
lemma fderiv_superlevelApprox_mul_hermiteMulti_has_poly_growth_of_grad_has_poly_growth
    (u : Rn(n) → ℝ) (t : ℝ) (k : ℕ) (α : Fin n → ℕ)
    (hu_smooth : ContDiff ℝ 1 u)
    (hu_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n), ‖gradient' u x i‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Rn(n),
        ‖fderiv ℝ (fun z : Rn(n) => superlevelApprox (n := n) u t k z * hermiteMulti (n := n) α z) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  have hsmoothA : ContDiff ℝ 1 (superlevelApprox (n := n) u t k) :=
    superlevelApprox_contDiff (n := n) (u := u) (t := t) (k := k) hu_smooth
  have hA_bound : ∀ x : Rn(n), ‖superlevelApprox (n := n) u t k x‖ ≤ 1 := by
    intro x
    have hx0 : 0 ≤ superlevelApprox (n := n) u t k x :=
      (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).1
    have hx1 : superlevelApprox (n := n) u t k x ≤ 1 :=
      (superlevelApprox_range_Icc (n := n) (u := u) (t := t) (k := k) x).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  have hA_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i : Fin n, ∀ x : Rn(n),
          ‖gradient' (superlevelApprox (n := n) u t k) x i‖ ≤ C * (1 + ‖x‖ ^ m) :=
    superlevelApprox_grad_has_poly_growth_of_grad_has_poly_growth (n := n)
      (u := u) (t := t) (k := k) (hu_smooth := hu_smooth) hu_grad_growth
  exact fderiv_boundedApproximant_mul_hermiteMulti_has_poly_growth_of_grad_has_poly_growth
    (n := n) (A := superlevelApprox (n := n) u t k) (α := α)
    (hA_smooth := hsmoothA) (hA_bound := hA_bound) (hA_grad_growth := hA_grad_growth)


end BV

end

end Gaussian
