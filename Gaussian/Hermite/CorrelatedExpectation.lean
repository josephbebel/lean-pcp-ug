import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Multi.NormIntegrable
import Gaussian.Hermite.ComposedIntegrable
import Gaussian.NoiseStability.Expectation
import Gaussian.NoiseOp.Basic
import Gaussian.Hermite.Multi.NoiseOp
import Gaussian.Hermite.Multi.Index

/-!
# Correlated expectations of multivariate Hermite polynomials

For `ρ`-correlated standard Gaussian vectors `(X, Y)` with `0 ≤ ρ ≤ 1`,
`𝔼[H_α(X) H_β(Y)] = ρ^{|α|} ∏ᵢ αᵢ! · δ_{α,β}`. The proof writes `Y = ρX + σZ` with
`σ = √(1 - ρ²)` and `Z` independent of `X`, recognizes the inner expectation over `Z` as the
noise operator, and combines the eigenvalue identity `T_ρ H_β = ρ^{|β|} H_β` with Hermite
orthogonality.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian Gaussian.Hermite

/-- For `ρ`-correlated standard Gaussian vectors `(X, Y)` with `0 ≤ ρ ≤ 1`,
`𝔼_ρ[H_α(X) H_β(Y)] = ρ^{|α|} · ∏ᵢ (αᵢ)!` if `α = β`, and `0` otherwise.

Proof outline:
1. Write `Y = ρX + σZ` with `Z` independent of `X` and use Fubini
   (`gaussianExpectation_eq_iterated_integral`).
2. The inner expectation `𝔼_Z[H_β(ρX + σZ)]` is `T_ρ H_β(X)`, which equals `ρ^{|β|} H_β(X)`
   (`noiseOp_hermiteMulti`).
3. Orthogonality: `𝔼[H_α H_β] = δ_{α,β} · ∏(αᵢ)!` (`hermiteMulti_orthogonal`).
-/
theorem correlatedExpectation_hermiteMulti (α β : Fin n → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    gaussianExpectation ρ (fun x y => hermiteMulti α x * hermiteMulti β y) =
      if α = β then ρ ^ (multiDegree α) * ∏ i, ((α i).factorial : ℝ) else 0 := by
  let σ := Real.sqrt (1 - ρ^2)
  let γn := Gaussian.gaussianPi n

  -- Measurability of `hermiteMulti` (continuity of polynomial evaluation)
  have hα_meas : Measurable (hermiteMulti α) := by
    unfold hermiteMulti
    exact Finset.measurable_prod _ (fun i _ =>
      (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))
  have hβ_meas : Measurable (hermiteMulti β) := by
    unfold hermiteMulti
    exact Finset.measurable_prod _ (fun i _ =>
      (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))

  -- Measurability of `F(x, y) = H_α(x) H_β(y)`
  have hF_meas : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
      hermiteMulti α xy.1 * hermiteMulti β xy.2) :=
    (hα_meas.comp measurable_fst).mul (hβ_meas.comp measurable_snd)

  -- Integrability: Hermite products have polynomial growth
  have hF_int : Integrable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
      hermiteMulti α z₁z₂.1 * hermiteMulti β (fun i => ρ * z₁z₂.1 i + σ * z₁z₂.2 i))
      (γn.prod γn) := by
    -- `integrable_prod_iff` reduces to integrability of the sections and of the norm integral
    have hF_aesm : AEStronglyMeasurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        hermiteMulti α z₁z₂.1 * hermiteMulti β (fun i => ρ * z₁z₂.1 i + σ * z₁z₂.2 i))
        (γn.prod γn) := by
      apply AEStronglyMeasurable.mul
      · exact hα_meas.comp measurable_fst |>.aestronglyMeasurable
      · have h_lin : Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
            (fun i => ρ * z₁z₂.1 i + σ * z₁z₂.2 i)) :=
          Measurable.of_eval (fun i =>
            (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
              (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
        exact (hβ_meas.comp h_lin).aestronglyMeasurable
    rw [integrable_prod_iff hF_aesm]
    constructor
    · -- For every `x`, `z ↦ H_α(x) H_β(ρx + σz)` is integrable in `z`
      filter_upwards with x
      -- `H_β(ρx + σz) = ∏ᵢ h_{βᵢ}(ρxᵢ + σzᵢ)`, a product of integrable one-dimensional factors
      have h_inner : Integrable (fun z : Fin n → ℝ =>
          hermiteMulti β (fun i => ρ * x i + σ * z i)) (Gaussian.gaussianPi n) := by
        simp only [hermiteMulti, Gaussian.gaussianPi]
        exact Integrable.fintype_prod
          (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
          (f := fun i z => aeval (ρ * x i + σ * z) (hermite (β i))) (fun i =>
          hermite_composed_integrable_gaussianReal (β i) (ρ * x i) σ)
      exact h_inner.const_mul (hermiteMulti α x)
    · -- The norm integral `x ↦ ‖H_α(x)‖ ∫_z ‖H_β(ρx + σz)‖ dγ(z)` is bounded by `‖H_α(x)‖` times
      -- a polynomial in `x`, hence Gaussian-integrable
      exact integrable_norm_integral_hermiteMulti_composed α β ρ σ

  -- Fubini: integrate over `Z` first
  have h_tower := gaussianExpectation_eq_iterated_integral ρ
    (fun x y => hermiteMulti α x * hermiteMulti β y) hF_meas hF_int

  rw [h_tower]


  -- Inner integral = noise operator, eigenvalue identity, then orthogonality
  calc ∫ x, ∫ z, hermiteMulti α x * hermiteMulti β (fun i => ρ * x i + σ * z i) ∂γn ∂γn
      = ∫ x, hermiteMulti α x * ∫ z, hermiteMulti β (fun i => ρ * x i + σ * z i) ∂γn ∂γn := by
        congr 1 with x
        rw [← integral_const_mul]
    _ = ∫ x, hermiteMulti α x * noiseOp ρ (hermiteMulti β) x ∂γn := by
        congr 1
    _ = ∫ x, hermiteMulti α x * (ρ ^ multiDegree β * hermiteMulti β x) ∂γn := by
        congr 1 with x
        rw [noiseOp_hermiteMulti β ρ hρ x]
    _ = ∫ x, ρ ^ multiDegree β * (hermiteMulti α x * hermiteMulti β x) ∂γn := by
        congr 1 with x
        ring
    _ = ρ ^ multiDegree β * ∫ x, hermiteMulti α x * hermiteMulti β x ∂γn := by
        simpa using
          (MeasureTheory.integral_const_mul (μ := γn) (ρ ^ multiDegree β)
            (fun x : Fin n → ℝ => hermiteMulti α x * hermiteMulti β x))
    _ = ρ ^ multiDegree β * (if α = β then ∏ i, ((α i).factorial : ℝ) else 0) := by
        rw [hermiteMulti_orthogonal]
    _ = if α = β then ρ ^ (multiDegree α) * ∏ i, ((α i).factorial : ℝ) else 0 := by
        by_cases hαβ : α = β
        · simp only [hαβ, ↓reduceIte]
        · simp only [hαβ, ↓reduceIte, mul_zero]
end Gaussian
