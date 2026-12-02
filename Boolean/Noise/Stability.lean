import Boolean.Cube.Functions
import Boolean.Fourier.Basis
import Boolean.Fourier.Basic
import Mathlib.Tactic

/-!
# Noise stability on the Boolean cube

`booleanNoiseStability ρ f = Σ_S ρ^|S| f̂(S)²` for functions on `BooleanCube n`, with the bounds
`Stab_ρ(f) ≤ ‖f‖₂²` and `Stab_ρ(f) ≤ 1` for `[0,1]`-valued `f` (`|ρ| ≤ 1`), and its value on
constants.
-/

open Finset

namespace Boolean

open BigOperators Real

/-- Boolean noise stability `Stab_ρ(f) = E_ρ[f(X) f(Y)]`, in its spectral form
`Stab_ρ(f) = Σ_S ρ^|S| f̂(S)²`, which is how `Cube.noiseStability` defines it. -/
noncomputable def booleanNoiseStability {n : ℕ} (ρ : ℝ) (f : BooleanCube n → ℝ) : ℝ :=
  Cube.noiseStability (ι := Fin n) ρ f

/-- Noise stability is bounded by the squared `L²` norm for `|ρ| ≤ 1`. -/
lemma booleanNoiseStability_le_l2sq {n : ℕ} (f : BooleanCube n → ℝ) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    booleanNoiseStability ρ f ≤ Cube.ip f f := by
  unfold booleanNoiseStability Cube.noiseStability
  have parseval := Cube.parseval_coeffs (ι := Fin n) f
  calc ∑ S : Finset (Fin n), ρ ^ S.card * (Cube.fhat f S) ^ 2
      ≤ ∑ S : Finset (Fin n), |ρ ^ S.card| * (Cube.fhat f S) ^ 2 := by
        apply Finset.sum_le_sum
        intro S _
        apply mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), 1 * (Cube.fhat f S) ^ 2 := by
        apply Finset.sum_le_sum
        intro S _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [abs_pow]
        apply pow_le_one₀ (abs_nonneg _) hρ
    _ = ∑ S : Finset (Fin n), (Cube.fhat f S) ^ 2 := by simp
    _ = Cube.ip f f := parseval

/-- Noise stability is bounded by `1` for `[0,1]`-valued functions when `|ρ| ≤ 1`. -/
lemma booleanNoiseStability_le_one {n : ℕ} (f : BooleanCube n → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    booleanNoiseStability ρ f ≤ 1 := by
  have h1 : booleanNoiseStability ρ f ≤ Cube.ip f f := booleanNoiseStability_le_l2sq f ρ hρ
  have h2 : Cube.ip f f ≤ 1 := by
    unfold Cube.ip Cube.avg
    have hcard_pos : (0 : ℝ) < 2^n := by positivity
    have hsum : ∑ x : Cube.Ω (Fin n), f x * f x ≤ 2^n := by
      have hcard_eq : (2 : ℝ)^n = Fintype.card (Cube.Ω (Fin n)) := by
        simp [Cube.Ω, Fintype.card_bool]
      rw [hcard_eq]
      calc ∑ x : Cube.Ω (Fin n), f x * f x
          ≤ ∑ x : Cube.Ω (Fin n), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            have hfx := h x
            calc f x * f x ≤ 1 * f x := mul_le_mul_of_nonneg_right hfx.2 hfx.1
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hfx.2 (by norm_num)
              _ = 1 := by ring
        _ = Fintype.card (Cube.Ω (Fin n)) := by simp
    have hcard_eq : (Fintype.card (Cube.Ω (Fin n)) : ℝ) = 2^n := by
      simp [Cube.Ω, Fintype.card_bool]
    rw [one_div, hcard_eq]
    calc (2^n : ℝ)⁻¹ * ∑ x : Cube.Ω (Fin n), f x * f x
        ≤ (2^n : ℝ)⁻¹ * (2^n : ℝ) := by
          apply mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  linarith

/-- The noise stability of the constant function `c` is `c²`. -/
lemma booleanNoiseStability_const {n : ℕ} (c : ℝ) (ρ : ℝ) :
    booleanNoiseStability ρ (fun _ : BooleanCube n => c) = c^2 := by
  unfold booleanNoiseStability Cube.noiseStability
  -- `f̂(∅) = c` and `f̂(S) = 0` for `S ≠ ∅`, so the sum is `ρ⁰ c² = c²`
  have h_mean : Cube.fhat (fun _ : Cube.Ω (Fin n) => c) ∅ = c := by
    unfold Cube.fhat Cube.ip Cube.avg Cube.χ
    simp
  have h_zero : ∀ S : Finset (Fin n), S ≠ ∅ → Cube.fhat (fun _ : Cube.Ω (Fin n) => c) S = 0 := by
    intro S hS
    -- Use orthogonality: ⟪χ_∅, χ_S⟫ = 0 for S ≠ ∅
    have orthog := Cube.chi_orthonormal (ι := Fin n) ∅ S
    have h_ne : ∅ ≠ S := fun h => hS h.symm
    simp only [h_ne, ↓reduceIte] at orthog
    -- χ_∅ = 1, so ⟪χ_∅, χ_S⟫ = ⟪1, χ_S⟫ = 0
    have h1 : Cube.χ (∅ : Finset (Fin n)) = fun _ : Cube.Ω (Fin n) => (1 : ℝ) := by
      ext x; unfold Cube.χ; simp
    rw [h1] at orthog
    unfold Cube.fhat
    have hcard_eq : (Fintype.card (Cube.Ω (Fin n)) : ℝ) = 2^n := by
      simp [Cube.Ω, Fintype.card_bool]
    unfold Cube.ip Cube.avg
    simp only [one_div]
    have sum_factor : ∑ x : Cube.Ω (Fin n), c * Cube.χ S x = c * ∑ x, Cube.χ S x := by
      rw [Finset.mul_sum]
    rw [sum_factor]
    unfold Cube.ip Cube.avg at orthog
    simp only [one_div, one_mul] at orthog
    have hcard : (Fintype.card (Cube.Ω (Fin n)) : ℝ) ≠ 0 := by
      rw [hcard_eq]; positivity
    have inv_ne : (Fintype.card (Cube.Ω (Fin n)) : ℝ)⁻¹ ≠ 0 := inv_ne_zero hcard
    have sum_zero : ∑ x : Cube.Ω (Fin n), Cube.χ S x = 0 := by
      by_contra h_ne_zero
      have : (Fintype.card (Cube.Ω (Fin n)) : ℝ)⁻¹ * ∑ x, Cube.χ S x ≠ 0 :=
        mul_ne_zero inv_ne h_ne_zero
      exact this orthog
    simp [sum_zero]
  rw [Finset.sum_eq_single ∅]
  · simp [h_mean]
  · intro S _ hS
    rw [h_zero S hS, sq, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ∅) h

end Boolean
