import Invariance.Mossel.SmoothedTruncation.PowerEndpoint

/-!
# Low-degree smooth-approximation estimates for Mossel's truncation theorem

This file proves the approximation step of Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions*. Suppose the averages of `ζ = trunc` (resp. `χ = truncProd`) are within
`C₀ λ²` (resp. `C₀ λ`) of the averages of a smooth test at scale `λ`, and the invariance
principle (Theorem 4.1, called CJ in Lean names) bounds the difference of the smooth averages by
`C₁ A^d λ^{-1} √τ` (resp. `C₁ A^d λ^{-2} √τ`). Choosing `λ = τ^{1/6}` bounds the difference of the
averages of `ζ` by `(2C₀ + C₁) A^d τ^{1/3}` and of `χ` by `(2C₀ + C₁) A^d τ^{1/6}`.

The smooth approximations themselves are constructed in
`Invariance.Mossel.SmoothedTruncation.ExplicitZeta` and
`Invariance.Mossel.SmoothedTruncation.Clamp`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

lemma one_le_pow_of_one_le {A : ℝ} (hA : 1 ≤ A) (d : ℕ) :
    1 ≤ A ^ d := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hAnonneg : 0 ≤ A := le_trans zero_le_one hA
      have hpow_nonneg : 0 ≤ A ^ d := pow_nonneg hAnonneg d
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ A ^ d * A := mul_le_mul ih hA zero_le_one hpow_nonneg
        _ = A ^ (d + 1) := by ring

lemma rpow_one_six_sq {τ : ℝ} (hτ : 0 < τ) :
    (τ ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = τ ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  norm_num

lemma inv_rpow_one_six_mul_sqrt {τ : ℝ} (hτ : 0 < τ) :
    (1 / τ ^ (1 / 6 : ℝ)) * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hτ.le]
  rw [← Real.rpow_add hτ]
  norm_num

lemma inv_rpow_one_six_sq_mul_sqrt {τ : ℝ} (hτ : 0 < τ) :
    (1 / (τ ^ (1 / 6 : ℝ)) ^ (2 : ℕ)) * Real.sqrt τ =
      τ ^ (1 / 6 : ℝ) := by
  rw [rpow_one_six_sq hτ]
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hτ.le]
  rw [← Real.rpow_add hτ]
  norm_num

lemma rpow_one_six_nonneg {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ τ ^ (1 / 6 : ℝ) := by
  positivity

lemma rpow_one_third_nonneg {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ τ ^ (1 / 3 : ℝ) := by
  positivity

/--
Low-degree `ζ = trunc` estimate from a smooth approximation, the approximation step of Mossel's
Theorem 4.2. If `C₀ ≥ 0`, `A ≥ 1`, `τ > 0`, the smooth averages `smoothR λ`, `smoothS λ` are
within `C₀ λ²` of the averages of `ζ(R)` and `ζ(S)`, and differ from each other by at most
`C₁ A^d λ^{-1} √τ`, for every `λ > 0`, then the averages of `ζ(R)` and `ζ(S)` differ by at most
`(2C₀ + C₁) A^d τ^{1/3}`. The proof takes `λ = τ^{1/6}`.
-/
theorem abs_avg_trunc_twoMass_le_of_smoothApproximation
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    (smoothR smoothS : ℝ → ℝ)
    {C₀ C₁ A τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) (hτ : 0 < τ)
    (happroxR : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => trunc (R x)) - smoothR lam| ≤ C₀ * lam ^ (2 : ℕ))
    (happroxS : ∀ lam : ℝ, 0 < lam →
      |smoothS lam - PS.avg (fun x : ΩS => trunc (S x))| ≤ C₀ * lam ^ (2 : ℕ))
    (hcj : ∀ lam : ℝ, 0 < lam →
      |smoothR lam - smoothS lam| ≤
        C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => trunc (R x)) -
        PS.avg (fun x : ΩS => trunc (S x))|
      ≤ (2 * C₀ + C₁) * A ^ d * τ ^ (1 / 3 : ℝ) := by
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  let ER : ℝ := PR.avg fun x : ΩR => trunc (R x)
  let ES : ℝ := PS.avg fun x : ΩS => trunc (S x)
  have htri :
      |ER - ES| ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| +
        |smoothS lam - ES| := by
    calc
      |ER - ES|
          = |(ER - smoothR lam) + (smoothR lam - smoothS lam) +
              (smoothS lam - ES)| := by ring_nf
      _ ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| +
          |smoothS lam - ES| := by
            have h₁ :
                |(ER - smoothR lam) + (smoothR lam - smoothS lam) +
                    (smoothS lam - ES)|
                  ≤ |(ER - smoothR lam) + (smoothR lam - smoothS lam)| +
                    |smoothS lam - ES| :=
              abs_add_le ((ER - smoothR lam) + (smoothR lam - smoothS lam))
                (smoothS lam - ES)
            have h₂ :
                |(ER - smoothR lam) + (smoothR lam - smoothS lam)|
                  ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| :=
              abs_add_le (ER - smoothR lam) (smoothR lam - smoothS lam)
            linarith
  have hraw :
      |ER - ES| ≤
        C₀ * lam ^ (2 : ℕ) +
          C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) +
            C₀ * lam ^ (2 : ℕ) := by
    have hR := happroxR lam hlam
    have hS := happroxS lam hlam
    have hC := hcj lam hlam
    linarith
  have hlamsq : lam ^ (2 : ℕ) = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact rpow_one_six_sq hτ
  have hlaminv : (1 / lam) * Real.sqrt τ = τ ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    exact inv_rpow_one_six_mul_sqrt hτ
  have hApow : 1 ≤ A ^ d := one_le_pow_of_one_le hA d
  have hτpow : 0 ≤ τ ^ (1 / 3 : ℝ) := rpow_one_third_nonneg hτ
  have hscale : τ ^ (1 / 3 : ℝ) ≤ A ^ d * τ ^ (1 / 3 : ℝ) := by
    nlinarith
  have hC₀scale :
      C₀ * τ ^ (1 / 3 : ℝ) ≤ C₀ * (A ^ d * τ ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left hscale hC₀
  calc
    |ER - ES|
        ≤ C₀ * lam ^ (2 : ℕ) +
          C₁ * A ^ d * ((1 / lam) * Real.sqrt τ) +
            C₀ * lam ^ (2 : ℕ) := hraw
    _ =
        C₀ * τ ^ (1 / 3 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 3 : ℝ) +
            C₀ * τ ^ (1 / 3 : ℝ) := by
          rw [hlamsq, hlaminv]
    _ ≤ (2 * C₀ + C₁) * A ^ d * τ ^ (1 / 3 : ℝ) := by
          nlinarith

/--
Low-degree `χ = truncProd` estimate from a smooth approximation, the approximation step of
Mossel's Theorem 4.2. If `C₀ ≥ 0`, `A ≥ 1`, `τ > 0`, the smooth averages `smoothR λ`,
`smoothS λ` are within `C₀ λ` of the averages of `χ(R)` and `χ(S)`, and differ from each other by
at most `C₁ A^d λ^{-2} √τ`, for every `λ > 0`, then the averages of `χ(R)` and `χ(S)` differ by
at most `(2C₀ + C₁) A^d τ^{1/6}`. The proof takes `λ = τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_smoothApproximation
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    (smoothR smoothS : ℝ → ℝ)
    {C₀ C₁ A τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) (hτ : 0 < τ)
    (happroxR : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => truncProd (R x)) - smoothR lam| ≤ C₀ * lam)
    (happroxS : ∀ lam : ℝ, 0 < lam →
      |smoothS lam - PS.avg (fun x : ΩS => truncProd (S x))| ≤ C₀ * lam)
    (hcj : ∀ lam : ℝ, 0 < lam →
      |smoothR lam - smoothS lam| ≤
        C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * C₀ + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam : 0 < lam := by
    dsimp [lam]
    positivity
  let ER : ℝ := PR.avg fun x : ΩR => truncProd (R x)
  let ES : ℝ := PS.avg fun x : ΩS => truncProd (S x)
  have htri :
      |ER - ES| ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| +
        |smoothS lam - ES| := by
    calc
      |ER - ES|
          = |(ER - smoothR lam) + (smoothR lam - smoothS lam) +
              (smoothS lam - ES)| := by ring_nf
      _ ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| +
          |smoothS lam - ES| := by
            have h₁ :
                |(ER - smoothR lam) + (smoothR lam - smoothS lam) +
                    (smoothS lam - ES)|
                  ≤ |(ER - smoothR lam) + (smoothR lam - smoothS lam)| +
                    |smoothS lam - ES| :=
              abs_add_le ((ER - smoothR lam) + (smoothR lam - smoothS lam))
                (smoothS lam - ES)
            have h₂ :
                |(ER - smoothR lam) + (smoothR lam - smoothS lam)|
                  ≤ |ER - smoothR lam| + |smoothR lam - smoothS lam| :=
              abs_add_le (ER - smoothR lam) (smoothR lam - smoothS lam)
            linarith
  have hraw :
      |ER - ES| ≤
        C₀ * lam +
          C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) +
            C₀ * lam := by
    have hR := happroxR lam hlam
    have hS := happroxS lam hlam
    have hC := hcj lam hlam
    linarith
  have hlaminv_sq :
      (1 / lam ^ (2 : ℕ)) * Real.sqrt τ = τ ^ (1 / 6 : ℝ) := by
    dsimp [lam]
    exact inv_rpow_one_six_sq_mul_sqrt hτ
  have hApow : 1 ≤ A ^ d := one_le_pow_of_one_le hA d
  have hτpow : 0 ≤ τ ^ (1 / 6 : ℝ) := rpow_one_six_nonneg hτ
  have hscale : τ ^ (1 / 6 : ℝ) ≤ A ^ d * τ ^ (1 / 6 : ℝ) := by
    nlinarith
  have hC₀scale :
      C₀ * τ ^ (1 / 6 : ℝ) ≤ C₀ * (A ^ d * τ ^ (1 / 6 : ℝ)) :=
    mul_le_mul_of_nonneg_left hscale hC₀
  calc
    |ER - ES|
        ≤ C₀ * lam +
          C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) +
            C₀ * lam := hraw
    _ =
        C₀ * τ ^ (1 / 6 : ℝ) +
          C₁ * A ^ d * τ ^ (1 / 6 : ℝ) +
            C₀ * τ ^ (1 / 6 : ℝ) := by
          rw [hlaminv_sq]
    _ ≤ (2 * C₀ + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
          nlinarith

end FiniteProbabilityMass

end

end Invariance.Mossel
