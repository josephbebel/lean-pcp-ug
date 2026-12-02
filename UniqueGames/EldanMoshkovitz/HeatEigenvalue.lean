import Gaussian.NoiseStability.ExpectationSwap
import Gaussian.Hermite.Multi.NoiseOp

/-!
# The heat-semigroup eigenvalue identity of §6.3

The rotated-frame calculation in §6.3 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*) uses the identity

```text
E[H_α(Γ₁) h(ρ Γ₁ + σ Γ₂)]
  = ρ^{|α|} E[H_α(Γ₁) h(Γ₁)],
```

where `Γ₁, Γ₂` are independent standard Gaussians, `σ = √(1 - ρ²)` and `0 ≤ ρ < 1`. This file
proves it for an arbitrary measurable `h`. The three integrability hypotheses are needed: the
Bochner integral of a non-integrable function is `0`, so without them the identity can fail.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators MeasureTheory ProbabilityTheory
open Gaussian.Hermite

noncomputable section

variable {n : ℕ}

/-- **Heat eigenvalue identity** (Eldan–Moshkovitz, §6.3). For `0 ≤ ρ < 1`, a multi-index `α`
and measurable `h` satisfying the three integrability hypotheses,

```text
∫ x, H_α(x) · ∫ z, h(ρx + √(1−ρ²)z) dγⁿ(z) dγⁿ(x) = ρ^{|α|} ∫ x, H_α(x) h(x) dγⁿ(x).
```

The proof identifies the inner average with the Gaussian noise operator applied to `h`, moves
the operator onto `H_α` by the symmetry of the correlated Gaussian pair, and uses that `H_α` is
an eigenfunction with eigenvalue `ρ^{|α|}`. -/
theorem integral_hermiteMulti_mul_affine_gaussian_eq_rpow
    (α : Fin n → ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : (Fin n → ℝ) → ℝ) (hh_meas : Measurable h)
    (hleft :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          Gaussian.hermiteMulti α z₁z₂.1 *
            h (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((gaussianPi n).prod (gaussianPi n)))
    (hright :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          h z₁z₂.1 *
            Gaussian.hermiteMulti α
              (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((gaussianPi n).prod (gaussianPi n)))
    (hbiv :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Gaussian.hermiteMulti α (fun i => (xy i).1) * h (fun i => (xy i).2))
        (Measure.pi (fun _ : Fin n => Gaussian.bivariateGaussian ρ))) :
    (∫ x : Fin n → ℝ,
        Gaussian.hermiteMulti α x *
          ∫ z : Fin n → ℝ,
            h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂(gaussianPi n)
        ∂(gaussianPi n)) =
      ρ ^ (Gaussian.multiDegree α) *
        ∫ x : Fin n → ℝ, Gaussian.hermiteMulti α x * h x ∂(gaussianPi n) := by
  classical
  have hα_meas : Measurable (Gaussian.hermiteMulti α) := by
    unfold Gaussian.hermiteMulti
    exact Finset.measurable_prod _ (fun i _ =>
      (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i))

  have hleft_tower :=
    Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp
      (n := n) ρ (Gaussian.hermiteMulti α) h hα_meas hh_meas hleft
  have hright_tower :=
    Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp
      (n := n) ρ h (Gaussian.hermiteMulti α) hh_meas hα_meas hright

  have hswap :=
    Gaussian.gaussianExpectation_swap (n := n) ρ (by simpa [abs_of_nonneg hρ0] using hρ1)
      (fun x y => Gaussian.hermiteMulti α x * h y) hbiv
  have hcomm :
      ∫ x : Fin n → ℝ, Gaussian.hermiteMulti α x * Gaussian.gaussianNoiseOp n ρ h x ∂(gaussianPi n) =
        ∫ x : Fin n → ℝ, h x * Gaussian.gaussianNoiseOp n ρ (Gaussian.hermiteMulti α) x ∂(gaussianPi n) := by
    calc
      ∫ x : Fin n → ℝ, Gaussian.hermiteMulti α x * Gaussian.gaussianNoiseOp n ρ h x ∂(gaussianPi n)
          = Gaussian.gaussianExpectation (n := n) ρ (fun x y => Gaussian.hermiteMulti α x * h y) :=
            hleft_tower.symm
      _ = Gaussian.gaussianExpectation (n := n) ρ (fun x y => Gaussian.hermiteMulti α y * h x) := by
        exact hswap.symm
      _ = Gaussian.gaussianExpectation (n := n) ρ (fun x y => h x * Gaussian.hermiteMulti α y) := by
        congr 1
        funext x y
        ring
      _ = ∫ x : Fin n → ℝ, h x * Gaussian.gaussianNoiseOp n ρ (Gaussian.hermiteMulti α) x ∂(gaussianPi n) :=
        hright_tower

  have hρ01 : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨hρ0, le_of_lt hρ1⟩
  have heigen (x : Fin n → ℝ) :
      Gaussian.gaussianNoiseOp n ρ (Gaussian.hermiteMulti α) x =
        ρ ^ (Gaussian.multiDegree α) * Gaussian.hermiteMulti α x := by
    simpa [Gaussian.gaussianNoiseOp, Gaussian.noiseOp] using Gaussian.noiseOp_hermiteMulti α ρ hρ01 x

  calc
    ∫ x : Fin n → ℝ,
        Gaussian.hermiteMulti α x *
          ∫ z : Fin n → ℝ,
            h (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂(gaussianPi n)
        ∂(gaussianPi n)
        = ∫ x : Fin n → ℝ,
            Gaussian.hermiteMulti α x * Gaussian.gaussianNoiseOp n ρ h x ∂(gaussianPi n) := by
          rfl
    _ = ∫ x : Fin n → ℝ,
          h x * Gaussian.gaussianNoiseOp n ρ (Gaussian.hermiteMulti α) x ∂(gaussianPi n) := hcomm
    _ = ∫ x : Fin n → ℝ,
          h x * (ρ ^ (Gaussian.multiDegree α) * Gaussian.hermiteMulti α x) ∂(gaussianPi n) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [heigen]
    _ = ρ ^ (Gaussian.multiDegree α) *
          ∫ x : Fin n → ℝ, Gaussian.hermiteMulti α x * h x ∂(gaussianPi n) := by
          rw [show (fun x : Fin n → ℝ =>
              h x * (ρ ^ (Gaussian.multiDegree α) * Gaussian.hermiteMulti α x)) =
              (fun x => ρ ^ (Gaussian.multiDegree α) * (Gaussian.hermiteMulti α x * h x)) by
                funext x
                ring]
          rw [integral_const_mul]

end

end UniqueGames.EldanMoshkovitz
