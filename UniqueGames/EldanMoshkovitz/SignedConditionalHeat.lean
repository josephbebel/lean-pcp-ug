import UniqueGames.EldanMoshkovitz.ConditionalHeat
import UniqueGames.EldanMoshkovitz.LowDegreeConsistency

/-!
# The signed noise coefficient in §6.3's conditional heat step

In equation (21) of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*,
the noise coefficient is the signed `θ₁`, while the heat-eigenvalue identity
`integral_spectator_hermite_mul_affine_gaussian_eq_rpow` is stated with the nonnegative
coefficient `√(1−ρ²)`.  The standard Gaussian is invariant under `y ↦ −y`, so any `τ` with
`τ² = 1 − ρ²` gives the same conditional average; this file proves the identity for such `τ`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

/-- The heat-eigenvalue identity with a signed noise coefficient: if `0 ≤ ρ < 1` and
`τ² = 1 − ρ²`, then
`∫ J(z) ∫ H_α(x) ∫ h((ρx + τy)/scale z) dγ(y) dγ(x) dγᵐ(z)
  = ρ^{|α|} ∫ J(z) ∫ H_α(x) h(x/scale z) dγ(x) dγᵐ(z)`,
under the integrability hypotheses of `integral_spectator_hermite_mul_affine_gaussian_eq_rpow`. -/
theorem integral_signed_spectator_hermite_mul_affine_gaussian_eq_rpow
    {m : ℕ} (α : Fin 1 → ℕ) (ρ τ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρτ : τ ^ 2 = 1 - ρ ^ 2)
    (J : (Fin m → ℝ) → ℝ) (h : (Fin 1 → ℝ) → ℝ)
    (scale : (Fin m → ℝ) → ℝ) (hh : Measurable h)
    (hleft : ∀ z : Fin m → ℝ,
      Integrable
        (fun z₁z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          Gaussian.hermiteMulti α z₁z₂.1 *
            h (fun i =>
              (ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i) / scale z))
        ((gaussianPi 1).prod (gaussianPi 1)))
    (hright : ∀ z : Fin m → ℝ,
      Integrable
        (fun z₁z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          h (fun i => z₁z₂.1 i / scale z) *
            Gaussian.hermiteMulti α
              (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((gaussianPi 1).prod (gaussianPi 1)))
    (hbiv : ∀ z : Fin m → ℝ,
      Integrable
        (fun xy : Fin 1 → ℝ × ℝ =>
          Gaussian.hermiteMulti α (fun i => (xy i).1) *
            h (fun i => (xy i).2 / scale z))
        (Measure.pi (fun _ : Fin 1 => Gaussian.bivariateGaussian ρ))) :
    (∫ z : Fin m → ℝ,
      J z *
        ∫ x : Fin 1 → ℝ,
          Gaussian.hermiteMulti α x *
            ∫ y : Fin 1 → ℝ,
              h (fun i => (ρ * x i + τ * y i) / scale z)
              ∂(gaussianPi 1)
          ∂(gaussianPi 1)
      ∂(gaussianPi m)) =
      ρ ^ (Gaussian.multiDegree α) *
        ∫ z : Fin m → ℝ,
          J z *
            ∫ x : Fin 1 → ℝ,
              Gaussian.hermiteMulti α x * h (fun i => x i / scale z)
              ∂(gaussianPi 1)
        ∂(gaussianPi m) := by
  have hsqrt_abs : Real.sqrt (1 - ρ ^ 2) = |τ| := by
    rw [← hρτ, Real.sqrt_sq_eq_abs]
  let Sτ : (Fin m → ℝ) → ℝ := fun z =>
    ∫ x : Fin 1 → ℝ,
      Gaussian.hermiteMulti α x *
        ∫ y : Fin 1 → ℝ,
          h (fun i => (ρ * x i + τ * y i) / scale z)
          ∂(gaussianPi 1)
      ∂(gaussianPi 1)
  let Sσ : (Fin m → ℝ) → ℝ := fun z =>
    ∫ x : Fin 1 → ℝ,
      Gaussian.hermiteMulti α x *
        ∫ y : Fin 1 → ℝ,
          h (fun i =>
            (ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i) / scale z)
          ∂(gaussianPi 1)
      ∂(gaussianPi 1)
  let T : (Fin m → ℝ) → ℝ := fun z =>
    ∫ x : Fin 1 → ℝ,
      Gaussian.hermiteMulti α x * h (fun i => x i / scale z) ∂(gaussianPi 1)
  have hsign : ∀ z : Fin m → ℝ, Sτ z = Sσ z := by
    intro z
    unfold Sτ Sσ
    apply integral_congr_ae
    filter_upwards with x
    by_cases hτ0 : 0 ≤ τ
    · have hτeq : τ = Real.sqrt (1 - ρ ^ 2) := by
        rw [hsqrt_abs, abs_of_nonneg hτ0]
      simp [hτeq]
    · have hτneg : τ < 0 := lt_of_not_ge hτ0
      have hτeq : τ = -Real.sqrt (1 - ρ ^ 2) := by
        rw [hsqrt_abs, abs_of_neg hτneg]
        ring
      have harg : Measurable (fun y : Fin 1 → ℝ =>
          fun i => (ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i) / scale z) := by
        fun_prop
      let F : (Fin 1 → ℝ) → ℝ := fun y =>
        h (fun i =>
          (ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i) / scale z)
      have hF : AEStronglyMeasurable F (gaussianPi 1) :=
        (hh.comp harg).aestronglyMeasurable
      have hneg := integral_neg_comp (n := 1) F hF
      have hy :
          (∫ y : Fin 1 → ℝ,
            h (fun i => (ρ * x i + τ * y i) / scale z) ∂(gaussianPi 1)) =
            ∫ y : Fin 1 → ℝ,
              h (fun i =>
                (ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i) / scale z)
              ∂(gaussianPi 1) := by
        simpa [F, hτeq, mul_neg] using hneg
      rw [hy]
  change (∫ z : Fin m → ℝ, J z * Sτ z ∂(gaussianPi m)) =
    ρ ^ (Gaussian.multiDegree α) * ∫ z : Fin m → ℝ, J z * T z ∂(gaussianPi m)
  calc
    (∫ z : Fin m → ℝ, J z * Sτ z ∂(gaussianPi m)) =
        ∫ z : Fin m → ℝ, J z * Sσ z ∂(gaussianPi m) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hsign z]
    _ = ρ ^ (Gaussian.multiDegree α) * ∫ z : Fin m → ℝ, J z * T z ∂(gaussianPi m) := by
      simpa [Sσ, T] using
        (integral_spectator_hermite_mul_affine_gaussian_eq_rpow
          (α := α) (ρ := ρ) hρ0 hρ1 J h scale hh hleft hright hbiv)

end

end UniqueGames.EldanMoshkovitz
