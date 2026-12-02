import UniqueGames.EldanMoshkovitz.HeatEigenvalue

/-!
# Conditioning on the spectator coordinates in §6.3

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.3,
applies the heat eigenvalue identity after conditioning on the independent `Γ₃` coordinates. In the
paper's notation, the step is

```text
E[J(Γ₃) H_α(Γ₁) h((ρ Γ₁ + √(1−ρ²) Γ₂) / s(Γ₃))]
  = ρ^α E[J(Γ₃) H_α(Γ₁) h(Γ₁ / s(Γ₃))].
```

This file proves that step (`integral_spectator_hermite_mul_affine_gaussian_eq_rpow`). The
one-dimensional active variable is represented by `Fin 1 → ℝ`, matching the multivariate
Hermite/noise API; `scale` is the paper's `s(Γ₃) = √(|Γ₃|²/n)` when the step is applied in the
rotated-frame calculation. The proof applies `integral_hermiteMulti_mul_affine_gaussian_eq_rpow`
for each fixed value of the spectator and then integrates that equality.

The integrability hypotheses are stated for each value of the spectator, because the heat
eigenvalue identity is itself stated under integrability hypotheses.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

/-- **The heat eigenvalue identity, conditioned on a spectator variable.** For `0 ≤ ρ < 1`, a
measurable `h`, any `J` and `scale`, and the integrability hypotheses of
`integral_hermiteMulti_mul_affine_gaussian_eq_rpow` at each value `z` of the spectator,

`E_z[J(z) E_x[H_α(x) E_y h((ρx + √(1−ρ²) y)/scale z)]] = ρ^|α| E_z[J(z) E_x[H_α(x) h(x/scale z)]]`,

with `x, y` one-dimensional standard Gaussians and `z` an `m`-dimensional one. -/
theorem integral_spectator_hermite_mul_affine_gaussian_eq_rpow
    {m : ℕ} (α : Fin 1 → ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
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
              h (fun i =>
                (ρ * x i + Real.sqrt (1 - ρ ^ 2) * y i) / scale z)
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
  let S : (Fin m → ℝ) → ℝ := fun z =>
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
  have hpoint : ∀ z : Fin m → ℝ, S z = ρ ^ (Gaussian.multiDegree α) * T z := by
    intro z
    have hmeas_z : Measurable (fun x : Fin 1 → ℝ => h (fun i => x i / scale z)) := by
      apply hh.comp
      exact Measurable.of_eval (fun i =>
        (measurable_pi_apply i).div measurable_const)
    have hheat := integral_hermiteMulti_mul_affine_gaussian_eq_rpow
      (n := 1) α ρ hρ0 hρ1 (fun x : Fin 1 → ℝ => h (fun i => x i / scale z)) hmeas_z
      (hleft z) (hright z) (hbiv z)
    simpa [S, T] using hheat
  change (∫ z : Fin m → ℝ, J z * S z ∂(gaussianPi m)) =
    ρ ^ (Gaussian.multiDegree α) * ∫ z : Fin m → ℝ, J z * T z ∂(gaussianPi m)
  calc
    (∫ z : Fin m → ℝ, J z * S z ∂(gaussianPi m)) =
        ∫ z : Fin m → ℝ, J z * (ρ ^ (Gaussian.multiDegree α) * T z) ∂(gaussianPi m) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hpoint z]
    _ = ρ ^ (Gaussian.multiDegree α) * ∫ z : Fin m → ℝ, J z * T z ∂(gaussianPi m) := by
      rw [show (fun z : Fin m → ℝ => J z * (ρ ^ (Gaussian.multiDegree α) * T z)) =
          (fun z => ρ ^ (Gaussian.multiDegree α) * (J z * T z)) by
            funext z
            ring]
      rw [integral_const_mul]

end

end UniqueGames.EldanMoshkovitz
