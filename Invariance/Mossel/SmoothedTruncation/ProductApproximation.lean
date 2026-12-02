import Invariance.Mossel.SmoothedTruncation.LowDegreeApproximation

/-!
# Smooth approximation of the product truncation `χ`

This file proves the product half of the approximation argument in Theorem 4.2 of Mossel,
*Gaussian bounds for noise correlation of functions*. A scalar smoothing of `clamp01` with values
in `[0,1]` and uniform error `C₀ λ` gives, coordinatewise, a smooth approximation of
`χ = truncProd` with error `C₀ k λ`. Combined with an invariance estimate (Theorem 4.1, called CJ
in Lean names) of size `C₁ A^d λ^{-2} √τ` for the smoothed product, this gives the low-degree
error `(2C₀k + C₁) A^d τ^{1/6}` for `χ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The coordinatewise smooth approximation `∏ᵢ clipSmooth λ (xᵢ)` of `χ = truncProd`. -/
def truncProdSmoothApprox
    (clipSmooth : ℝ → ℝ → ℝ) (lam : ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, clipSmooth lam (x i)

/--
If `clipSmooth λ` takes values in `[0,1]` and is within `C₀ λ` of `clamp01`, then
`|χ(x) - truncProdSmoothApprox clipSmooth λ x| ≤ C₀ k λ` for every `x : Fin k → ℝ`.
-/
theorem abs_truncProd_sub_truncProdSmoothApprox_le_of_scalarApprox
    {k : ℕ} {clipSmooth : ℝ → ℝ → ℝ} {C₀ lam : ℝ}
    (hclip_range : ∀ t : ℝ, 0 ≤ clipSmooth lam t ∧ clipSmooth lam t ≤ 1)
    (hclip_approx : ∀ t : ℝ, |clamp01 t - clipSmooth lam t| ≤ C₀ * lam)
    (x : Fin k → ℝ) :
    |truncProd x - truncProdSmoothApprox clipSmooth lam x|
      ≤ C₀ * (k : ℝ) * lam := by
  have hprod :
      |(∏ i : Fin k, clamp01 (x i)) -
          ∏ i : Fin k, clipSmooth lam (x i)|
        ≤ ∑ i : Fin k, |clamp01 (x i) - clipSmooth lam (x i)| := by
    exact abs_finset_prod_sub_prod_le_sum_abs_sub_of_mem_Icc
      (s := (Finset.univ : Finset (Fin k)))
      (u := fun i : Fin k => clamp01 (x i))
      (v := fun i : Fin k => clipSmooth lam (x i))
      (fun i _hi => clamp01_mem_Icc (x i))
      (fun i _hi => hclip_range (x i))
  calc
    |truncProd x - truncProdSmoothApprox clipSmooth lam x|
        ≤ ∑ i : Fin k, |clamp01 (x i) - clipSmooth lam (x i)| := by
          simpa [truncProd, truncProdSmoothApprox] using hprod
    _ ≤ ∑ _i : Fin k, C₀ * lam := by
          exact Finset.sum_le_sum fun i _hi => hclip_approx (x i)
    _ = C₀ * (k : ℝ) * lam := by
          simp
          ring

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/-- Averaged form of `abs_truncProd_sub_truncProdSmoothApprox_le_of_scalarApprox`: the
averages of `χ(R)` and of its smooth approximation under any finite law differ by at most
`C₀ k λ`. -/
theorem abs_avg_truncProd_sub_avg_truncProdSmoothApprox_le_of_scalarApprox
    (μ : FiniteProbabilityMass Ω)
    {k : ℕ} {clipSmooth : ℝ → ℝ → ℝ} {C₀ lam : ℝ}
    (hclip_range : ∀ t : ℝ, 0 ≤ clipSmooth lam t ∧ clipSmooth lam t ≤ 1)
    (hclip_approx : ∀ t : ℝ, |clamp01 t - clipSmooth lam t| ≤ C₀ * lam)
    (R : Ω → Fin k → ℝ) :
    |μ.avg (fun x : Ω => truncProd (R x)) -
        μ.avg (fun x : Ω => truncProdSmoothApprox clipSmooth lam (R x))|
      ≤ C₀ * (k : ℝ) * lam := by
  calc
    |μ.avg (fun x : Ω => truncProd (R x)) -
        μ.avg (fun x : Ω => truncProdSmoothApprox clipSmooth lam (R x))|
        =
      |μ.avg (fun x : Ω =>
        truncProd (R x) - truncProdSmoothApprox clipSmooth lam (R x))| := by
        rw [avg_sub]
    _ ≤ μ.avg (fun x : Ω =>
          |truncProd (R x) - truncProdSmoothApprox clipSmooth lam (R x)|) :=
        abs_avg_le_avg_abs μ _
    _ ≤ μ.avg (fun _x : Ω => C₀ * (k : ℝ) * lam) := by
        exact μ.avg_le_of_pointwise fun x =>
          abs_truncProd_sub_truncProdSmoothApprox_le_of_scalarApprox
            hclip_range hclip_approx (R x)
    _ = C₀ * (k : ℝ) * lam := by
        rw [FiniteProbabilityMass.avg_const]

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
Low-degree `χ = truncProd` estimate of Mossel's Theorem 4.2 from a scalar smooth clamp. If
`C₀ ≥ 0`, `A ≥ 1`, `τ > 0`, `clipSmooth λ` takes values in `[0,1]` and is within `C₀ λ` of
`clamp01` for every `λ > 0`, and the averages of the smoothed products of `R` and `S` differ by
at most `C₁ A^d λ^{-2} √τ` for every `λ > 0`, then the averages of `χ(R)` and `χ(S)` differ by at
most `(2C₀k + C₁) A^d τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    (clipSmooth : ℝ → ℝ → ℝ)
    {C₀ C₁ A τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) (hτ : 0 < τ)
    (hclip_range : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, 0 ≤ clipSmooth lam t ∧ clipSmooth lam t ≤ 1)
    (hclip_approx : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, |clamp01 t - clipSmooth lam t| ≤ C₀ * lam)
    (hcj : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => truncProdSmoothApprox clipSmooth lam (R x)) -
          PS.avg (fun x : ΩS => truncProdSmoothApprox clipSmooth lam (S x))|
        ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * (C₀ * (k : ℝ)) + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  refine abs_avg_truncProd_twoMass_le_of_smoothApproximation
    PR PS R S
    (fun lam => PR.avg fun x : ΩR => truncProdSmoothApprox clipSmooth lam (R x))
    (fun lam => PS.avg fun x : ΩS => truncProdSmoothApprox clipSmooth lam (S x))
    (mul_nonneg hC₀ (Nat.cast_nonneg k)) hA hτ ?_ ?_ hcj
  · intro lam hlam
    exact abs_avg_truncProd_sub_avg_truncProdSmoothApprox_le_of_scalarApprox
      PR (hclip_range lam hlam) (hclip_approx lam hlam) R
  · intro lam hlam
    have h :=
      abs_avg_truncProd_sub_avg_truncProdSmoothApprox_le_of_scalarApprox
        PS (hclip_range lam hlam) (hclip_approx lam hlam) S
    simpa [abs_sub_comm] using h

end FiniteProbabilityMass

end

end Invariance.Mossel
