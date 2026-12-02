import UniqueGames.EldanMoshkovitz.ProjectedHermite.Spectral
import UniqueGames.EldanMoshkovitz.Radial.Argument

/-!
# The `h₃` one-variable section as a radial source

The spectral part of Lemma 6.2 of Eldan–Moshkovitz writes the `h₃` quadratic form through a
one-variable polynomial section `x ↦ h(x_i)` on the sphere.  This file composes `h` with the
scaling `z ↦ z / √n`; the radial function `x ↦ h((x_i √n / |x|) / √n)` of §6.3 then agrees with
the section on the unit sphere, so the `h₃` quadratic form can be written with that radial
source.
-/

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The polynomial `z ↦ h(z / √n)`, used to extend the spherical section `x ↦ h(x_i)` to the
radial function `radialPolynomialFunction` of §6.3. -/

def radialSectionPolynomial {n : ℕ} (h : Polynomial ℝ) : Polynomial ℝ :=
  h.comp (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X)

lemma radialSectionPolynomial_eval {n : ℕ} (hn : 0 < n) (h : Polynomial ℝ) (z : ℝ) :
    Polynomial.eval z (radialSectionPolynomial (n := n) h) =
      h.eval (z / Real.sqrt (n : ℝ)) := by
  unfold radialSectionPolynomial
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hs : (Real.sqrt (n : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  field_simp

lemma radialSectionPolynomial_natDegree_le {n : ℕ} (h : Polynomial ℝ) :
    (radialSectionPolynomial (n := n) h).natDegree ≤ h.natDegree := by
  unfold radialSectionPolynomial
  have hdeg := Polynomial.natDegree_comp_le
    (p := h) (q := Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X)
  have hqdeg :
      (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X).natDegree ≤ 1 := by
    calc
      (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X).natDegree ≤
          (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹)).natDegree + Polynomial.X.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 := by simp
  calc
    (h.comp (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X)).natDegree ≤
        h.natDegree * (Polynomial.C ((Real.sqrt (n : ℝ))⁻¹) * Polynomial.X).natDegree := hdeg
    _ ≤ h.natDegree * 1 := Nat.mul_le_mul_left _ hqdeg
    _ = h.natDegree := Nat.mul_one _

lemma radialPolynomialFunction_zonalSection_on_unit {n : ℕ} (hn : 0 < n)
    (h : Polynomial ℝ) (i : Fin n) {x : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) :
    radialPolynomialFunction (radialSectionPolynomial (n := n) h) i x =
      MvPolynomial.eval x (spherePolynomialZonalSection h (Pi.single i 1)) := by
  rw [radialPolynomialFunction_on_unit
    (p := radialSectionPolynomial (n := n) h) i hx]
  rw [radialSectionPolynomial_eval hn]
  rw [spherePolynomialZonalSection_eval]
  simp [dotProduct, Pi.single_apply]
  have hs : (Real.sqrt (n : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  congr 1
  field_simp

/-- The `h₃` quadratic form with a radial source: for `f ∈ L²` of the sphere there are
polynomials `q, h` of degree at most `k` such that
`∬ K(x, y) f(x) f(y) = ∬ R(x) R(y) q(⟨x, y⟩)` over two independent uniform points of the
sphere, where `K` is the projected-Hermite kernel and `R` is the radial function
`radialPolynomialFunction (radialSectionPolynomial h) i`. -/

theorem exists_projectedHermiteKernel_radial_quadratic_form_match
    {n k : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∃ q : Polynomial ℝ, ∃ h : Polynomial ℝ,
      q.degree ≤ (k : WithBot ℕ) ∧
      h.degree ≤ (k : WithBot ℕ) ∧
      (∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
          ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y,
          radialPolynomialFunction (radialSectionPolynomial (n := n) h) i x *
            radialPolynomialFunction (radialSectionPolynomial (n := n) h) i y *
              q.eval (x ⬝ᵥ y) ∂sphereLaw n ∂sphereLaw n := by
  obtain ⟨q, h, u, hq, hu, hh, hquad⟩ :=
    exists_projectedHermiteKernel_oneVariable_quadratic_form_match hn hij f hf
  refine ⟨q, h, hq, hh, ?_⟩
  have hu_ae : ∀ᵐ x ∂(sphereLaw n),
      u x = MvPolynomial.eval x (spherePolynomialZonalSection h (Pi.single i 1)) := by
    rw [hu]
    filter_upwards [(memLp_two_eval_sphereLaw hn
      (spherePolynomialZonalSection h (Pi.single i 1))).coeFn_toLp] with x hx
    exact hx
  calc
    (∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := hquad
    _ = ∫ x, ∫ y,
          radialPolynomialFunction (radialSectionPolynomial (n := n) h) i x *
            radialPolynomialFunction (radialSectionPolynomial (n := n) h) i y *
              q.eval (x ⬝ᵥ y) ∂sphereLaw n ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [hu_ae, ae_dotProduct_self_sphereLaw hn] with x hux hx
      apply integral_congr_ae
      filter_upwards [hu_ae, ae_dotProduct_self_sphereLaw hn] with y huy hy
      rw [hux, huy]
      rw [radialPolynomialFunction_zonalSection_on_unit hn h i hx,
        radialPolynomialFunction_zonalSection_on_unit hn h i hy]

end

end UniqueGames.EldanMoshkovitz
