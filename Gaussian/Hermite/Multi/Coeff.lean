import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi
import Gaussian.Hermite.Multi.Mean
import Gaussian.Hermite.Multi.Index

/-!
# Hermite coefficients

The Hermite coefficient `hermiteCoeff f α = ⟨f, Ĥ_α⟩_{L²(γⁿ)}`, where `Ĥ_α = H_α / √(∏ᵢ αᵢ!)` is
the normalized Hermite polynomial, and its values on constants (`hermiteCoeff_const`) and on
coordinate functions (`hermiteCoeff_coord`).
-/

namespace Gaussian
variable {n : ℕ}
local notation3 "μg" => (_root_.gaussianPi n)

/-- The Hermite coefficient of `f` at `α`: `⟨f, Ĥ_α⟩_{L²(γⁿ)} = 𝔼[f H_α] / √(∏ᵢ αᵢ!)`, the inner
product of `f` with the normalized Hermite polynomial `Ĥ_α = H_α / √(∏ᵢ αᵢ!)`. -/
noncomputable def hermiteCoeff (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) : ℝ :=
  (∫ x, f x * hermiteMulti α x ∂(_root_.gaussianPi n)) / ∏ i, Real.sqrt ((α i).factorial : ℝ)

/-- A constant `c` has Hermite coefficient `c` at `α = 0` and `0` elsewhere. -/
lemma hermiteCoeff_const (c : ℝ) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (fun _ : Fin n → ℝ => c) α = if α = 0 then c else 0 := by
  classical
  by_cases hα : α = 0
  · subst hα
    simp [hermiteCoeff, hermiteMulti, _root_.gaussianPi]
  · -- For α ≠ 0, the integral of `hermiteMulti α` is 0.
    have hmean : (∫ x : Fin n → ℝ, hermiteMulti (n := n) α x ∂μg) = 0 := by
      have := gaussianMean_hermiteMulti (n := n) α
      simpa [_root_.gaussianMean, _root_.gaussianPi, hα] using this
    have hnum : (∫ x : Fin n → ℝ, (c * hermiteMulti (n := n) α x) ∂μg) = 0 := by
      simpa [hmean, mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μg) (r := c)
          (f := fun x : Fin n → ℝ => hermiteMulti (n := n) α x))
    simp [hermiteCoeff, hα, hnum]

/-- The coordinate function `x ↦ xᵢ` has Hermite coefficient `1` at `eᵢ` and `0` elsewhere. -/
lemma hermiteCoeff_coord (i : Fin n) (α : Fin n → ℕ) :
    hermiteCoeff (n := n) (fun x : Fin n → ℝ => x i) α =
      if α = unitMultiIndex (n := n) i then 1 else 0 := by
  classical
  -- First rewrite `x i` as a Hermite polynomial.
  have hx : (fun x : Fin n → ℝ => x i) = hermiteMulti (n := n) (unitMultiIndex (n := n) i) := by
    funext x
    unfold hermiteMulti unitMultiIndex
    -- Only the `i`-th factor is nontrivial; the others are `hermite 0 = 1`.
    classical
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      have : (if i = j then 1 else 0) = 0 := by simp [Ne.symm hji]
      simp [this, Polynomial.hermite_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hx]
  by_cases hα : α = unitMultiIndex (n := n) i
  · subst hα
    -- `∫ H_{eᵢ}² = ∏ⱼ (eᵢ)ⱼ! = 1`, and the normalizing denominator is `1`.
    have hint :
        (∫ x : Fin n → ℝ,
            hermiteMulti (n := n) (unitMultiIndex (n := n) i) x *
              hermiteMulti (n := n) (unitMultiIndex (n := n) i) x ∂μg) = 1 := by
      have h :=
        hermiteMulti_orthogonal (n := n) (unitMultiIndex (n := n) i) (unitMultiIndex (n := n) i)
      -- Simplify the `if`-branch and the product of factorials (all entries are 0 or 1).
      have hprod : (∏ j : Fin n, ((unitMultiIndex (n := n) i j).factorial : ℝ)) = 1 := by
        classical
        have hfac : ∀ j : Fin n, (unitMultiIndex (n := n) i j).factorial = 1 := by
          intro j
          by_cases hij : i = j
          · subst hij; simp [unitMultiIndex]
          · simp [unitMultiIndex, hij]
        simp [hfac]
      have h' :
          (∫ x : Fin n → ℝ,
              hermiteMulti (n := n) (unitMultiIndex (n := n) i) x *
                hermiteMulti (n := n) (unitMultiIndex (n := n) i) x ∂μg) =
            ∏ j : Fin n, ((unitMultiIndex (n := n) i j).factorial : ℝ) := by
        simpa using h
      exact h'.trans hprod
    have hden :
        (∏ j : Fin n, Real.sqrt ((unitMultiIndex (n := n) i j).factorial : ℝ)) = 1 := by
      classical
      have hsqrt : ∀ j : Fin n, Real.sqrt ((unitMultiIndex (n := n) i j).factorial : ℝ) = 1 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [unitMultiIndex]
        · simp [unitMultiIndex, hij]
      simp [hsqrt]
    simp [hermiteCoeff, hint, hden]
  · -- Off-diagonal orthogonality gives 0.
    have hint :
        (∫ x : Fin n → ℝ,
            hermiteMulti (n := n) (unitMultiIndex (n := n) i) x *
              hermiteMulti (n := n) α x ∂μg) = 0 := by
      have h :=
        hermiteMulti_orthogonal (n := n) (unitMultiIndex (n := n) i) α
      have hne : unitMultiIndex (n := n) i ≠ α := by
        simpa [eq_comm] using hα
      simpa [hne] using h
    simp [hermiteCoeff, hint, hα]
end Gaussian

-- Mean and linear subtraction are treated by `hermiteCoeff_linearApprox` in
-- `Gaussian.Hermite.Expansion.LinearApproxCoeff`.
