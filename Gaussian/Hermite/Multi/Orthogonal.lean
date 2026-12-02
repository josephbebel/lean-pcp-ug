import Gaussian.Hermite.Orthogonal

/-!
# Orthogonality of multivariate Hermite polynomials

`∫ H_α H_β dγⁿ = ∏ᵢ αᵢ! · δ_{α,β}`, and orthonormality of the polynomials
`H_α / √(∏ᵢ αᵢ!)`.
-/

namespace Gaussian
open BigOperators Finset Real MeasureTheory ProbabilityTheory Polynomial

noncomputable section

variable {n : ℕ}

/-- Multivariate Hermite polynomials are orthogonal with respect to `γⁿ`:
`∫ H_α(x) H_β(x) dγⁿ(x) = ∏ᵢ (αᵢ)! · δ_{α,β}`.

Since `γⁿ = ⊗ᵢ γ` and `H_α = ∏ᵢ h_{αᵢ}`, the integral factors into a product of univariate
integrals, each given by `integral_hermite_mul_hermite_gaussianReal`. -/
theorem hermiteMulti_orthogonal (α β : Fin n → ℕ) :
    ∫ x, hermiteMulti α x * hermiteMulti β x ∂(_root_.gaussianPi n) =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  simp only [hermiteMulti]
  -- Rewrite the integrand: (∏ᵢ h_{αᵢ}) * (∏ᵢ h_{βᵢ}) = ∏ᵢ (h_{αᵢ} * h_{βᵢ})
  have h_integrand : (fun (x : Fin n → ℝ) => (∏ i, aeval (x i) (hermite (α i))) *
      (∏ i, aeval (x i) (hermite (β i)))) =
      (fun (x : Fin n → ℝ) => ∏ i, (aeval (x i) (hermite (α i)) * aeval (x i) (hermite (β i)))) := by
    funext x
    rw [← Finset.prod_mul_distrib]
  rw [h_integrand]
  let f : (i : Fin n) → ℝ → ℝ := fun i y => aeval y (hermite (α i)) * aeval y (hermite (β i))
  -- Apply Fubini: ∫ ∏ᵢ fᵢ(xᵢ) dμⁿ = ∏ᵢ ∫ fᵢ dμ
  have h_fubini := @MeasureTheory.integral_fintype_prod_eq_prod ℝ (Fin n) _ _
    (fun _ => ℝ) f (fun _ => inferInstance) (fun _ => gaussianReal 0 1) (fun _ => inferInstance)
  simp only [_root_.gaussianPi]
  convert h_fubini using 1
  -- Each factor: ∫ h_{αᵢ} * h_{βᵢ} dγ = if αᵢ = βᵢ then (βᵢ)! else 0
  have h_each : ∀ i, ∫ x, f i x ∂(gaussianReal 0 1) =
      if α i = β i then ((β i).factorial : ℝ) else 0 := fun i => by
    have := integral_hermite_mul_hermite_gaussianReal (α i) (β i)
    simp only [Nat.cast_ite, Nat.cast_zero] at this
    exact this
  simp only [h_each]
  by_cases hαβ : α = β
  · -- Case α = β: all conditions hold, product is ∏ᵢ (αᵢ)! = ∏ᵢ (βᵢ)!
    simp only [hαβ, ↓reduceIte]
  · -- Case α ≠ β: at least one factor is 0, so product is 0
    simp only [hαβ, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra h
      push Not at h
      exact hαβ (funext h)
    symm
    refine Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ i) ?_
    exact ite_eq_right hi

/-- Orthonormality: the polynomials `H_α / √(∏ᵢ αᵢ!)` satisfy
`∫ (H_α/√(∏ αᵢ!)) (H_β/√(∏ βᵢ!)) dγⁿ = δ_{α,β}`. -/
theorem hermiteMulti_orthonormal (α β : Fin n → ℕ) :
    ∫ x, (hermiteMulti α x / ∏ i, Real.sqrt ((α i).factorial : ℝ)) *
         (hermiteMulti β x / ∏ i, Real.sqrt ((β i).factorial : ℝ)) ∂(_root_.gaussianPi n) =
      if α = β then 1 else 0 := by
  have h_sqrt_α_pos : 0 < ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ) :=
    Finset.prod_pos (fun i _ => Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (α i))))
  have h_sqrt_β_pos : 0 < ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ) :=
    Finset.prod_pos (fun i _ => Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (β i))))
  have h_sqrt_α_ne : ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ) ≠ 0 := ne_of_gt h_sqrt_α_pos
  have h_sqrt_β_ne : ∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ) ≠ 0 := ne_of_gt h_sqrt_β_pos
  have h_integrand : (fun x => (hermiteMulti α x / ∏ i, Real.sqrt ((α i).factorial : ℝ)) *
      (hermiteMulti β x / ∏ i, Real.sqrt ((β i).factorial : ℝ))) =
      (fun x => (hermiteMulti α x * hermiteMulti β x) /
        ((∏ i, Real.sqrt ((α i).factorial : ℝ)) * (∏ i, Real.sqrt ((β i).factorial : ℝ)))) := by
    funext x; field_simp
  rw [h_integrand]
  rw [integral_div ((∏ i, Real.sqrt ((α i).factorial : ℝ)) * (∏ i, Real.sqrt ((β i).factorial : ℝ)))]
  rw [hermiteMulti_orthogonal]
  by_cases hαβ : α = β
  · -- Case α = β: ∏(α_i)! / (∏√(α_i)!)² = 1
    simp only [hαβ, ↓reduceIte]
    have h_denom : (∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)) *
        (∏ i : Fin n, Real.sqrt ((β i).factorial : ℝ)) = ∏ i : Fin n, ((β i).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      congr 1
      funext i
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [h_denom]
    field_simp
  · -- Case α ≠ β: 0 / ... = 0
    simp only [hαβ, ↓reduceIte, zero_div]
end
end Gaussian
