import UniqueGames.EldanMoshkovitz.ProjectedHermite.Polynomial
import UniqueGames.EldanMoshkovitz.Polynomial.KernelLevels

/-!
# The `h₃` spectral-to-one-variable reduction

This file combines the two steps of Lemma 6.2 of Eldan–Moshkovitz for the projected-Hermite
kernel on the sphere.  First, inside the quadratic form of the source `f`, the kernel is replaced
by its zonal polynomial `q(⟨x, y⟩)`.  Then the resulting polynomial quadratic form is matched to
the form of a single one-variable spherical polynomial section `x ↦ h(x_i)`.  The same `q` is
used in both steps.
-/

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The `h₃` part of Proposition 6.2.1: for `f ∈ L²` of the sphere there are polynomials `q, h`
of degree at most `k` such that `∬ K(x, y) f(x) f(y) = ∬ u(x) u(y) q(⟨x, y⟩)` over two independent
uniform points of the sphere, where `K` is the projected-Hermite kernel and `u` is the `L²` class
of the zonal section `x ↦ h(x_i)`. -/
theorem exists_projectedHermiteKernel_oneVariable_quadratic_form_match
    {n k : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∃ q : Polynomial ℝ, ∃ h : Polynomial ℝ,
      ∃ u : Lp ℝ 2 (sphereLaw n),
        q.degree ≤ (k : WithBot ℕ) ∧
        u = spherePolynomialL2 hn
          (spherePolynomialZonalSection h (Pi.single i 1)) ∧
        h.degree ≤ (k : WithBot ℕ) ∧
        (∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
            ∂sphereLaw n ∂sphereLaw n) =
          ∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
            ∂sphereLaw n ∂sphereLaw n := by
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomialLevelFamilies (d := k) hn
  obtain ⟨q, hq, hkernel⟩ :=
    exists_projectedHermiteKernel_zonal hn hij
      (F := fun x y : Fin n → ℝ => f x * f y)
  obtain ⟨h, u, hu, hdeg, huNorm, hquad⟩ :=
    exists_spherePolynomialLevel_oneVariable_quadratic_form_match
      hn hij p hpdeg hp hspan q hq f hf
  refine ⟨q, h, u, hq, hu, hdeg, ?_⟩
  calc
    (∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, q.eval (x ⬝ᵥ y) * (f x * f y)
          ∂sphereLaw n ∂sphereLaw n := hkernel
    _ = ∫ x, ∫ y, f x * f y * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = ∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := hquad

end

end UniqueGames.EldanMoshkovitz
