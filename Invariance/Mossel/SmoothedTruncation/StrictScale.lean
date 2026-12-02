import Invariance.Mossel.SmoothedTruncation.ProductApproximation
import Invariance.Mossel.SmoothedTruncation.Clamp

/-!
# Product smoothing estimates at scales `λ < 1`

In the product case of Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of
functions*, the smoothing scale is `λ = τ^{1/6}`, which is less than `1` when `τ < 1`. The
explicit derivative bounds for `transitionSmoothClamp` (`ClampDerivativeGrowth`) hold exactly
for `0 < λ < 1`. This file restates the low-degree and power-law estimates for `χ = truncProd`
with the invariance hypothesis (Theorem 4.1, called CJ in Lean names) required only for
`0 < λ < 1`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

lemma rpow_one_six_lt_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    τ ^ (1 / 6 : ℝ) < 1 := by
  exact Real.rpow_lt_one hτ0.le hτ1 (by norm_num)

/--
Version of `abs_avg_truncProd_twoMass_le_of_smoothApproximation` with the invariance hypothesis
only for `0 < λ < 1`: for `0 < τ < 1`, the averages of `χ(R)` and `χ(S)` differ by at most
`(2C₀ + C₁) A^d τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_smoothApproximation_strictScale
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    (smoothR smoothS : ℝ → ℝ)
    {C₀ C₁ A τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (happroxR : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => truncProd (R x)) - smoothR lam| ≤ C₀ * lam)
    (happroxS : ∀ lam : ℝ, 0 < lam →
      |smoothS lam - PS.avg (fun x : ΩS => truncProd (S x))| ≤ C₀ * lam)
    (hcj : ∀ lam : ℝ, 0 < lam → lam < 1 →
      |smoothR lam - smoothS lam| ≤
        C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * C₀ + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  let lam : ℝ := τ ^ (1 / 6 : ℝ)
  have hlam0 : 0 < lam := by
    dsimp [lam]
    positivity
  have hlam1 : lam < 1 := by
    dsimp [lam]
    exact rpow_one_six_lt_one hτ0 hτ1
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
    have hR := happroxR lam hlam0
    have hS := happroxS lam hlam0
    have hC := hcj lam hlam0 hlam1
    linarith
  have hlaminv_sq :
      (1 / lam ^ (2 : ℕ)) * Real.sqrt τ = τ ^ (1 / 6 : ℝ) := by
    dsimp [lam]
    exact inv_rpow_one_six_sq_mul_sqrt hτ0
  have hApow : 1 ≤ A ^ d := one_le_pow_of_one_le hA d
  have hτpow : 0 ≤ τ ^ (1 / 6 : ℝ) := rpow_one_six_nonneg hτ0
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

/--
Version of `abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj` with the invariance
hypothesis only for `0 < λ < 1`: for `0 < τ < 1`, the averages of `χ(R)` and `χ(S)` differ by
at most `(2C₀k + C₁) A^d τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj_strictScale
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    (clipSmooth : ℝ → ℝ → ℝ)
    {C₀ C₁ A τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hclip_range : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, 0 ≤ clipSmooth lam t ∧ clipSmooth lam t ≤ 1)
    (hclip_approx : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, |clamp01 t - clipSmooth lam t| ≤ C₀ * lam)
    (hcj : ∀ lam : ℝ, 0 < lam → lam < 1 →
      |PR.avg (fun x : ΩR => truncProdSmoothApprox clipSmooth lam (R x)) -
          PS.avg (fun x : ΩS => truncProdSmoothApprox clipSmooth lam (S x))|
        ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * (C₀ * (k : ℝ)) + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  refine abs_avg_truncProd_twoMass_le_of_smoothApproximation_strictScale
    PR PS R S
    (fun lam => PR.avg fun x : ΩR => truncProdSmoothApprox clipSmooth lam (R x))
    (fun lam => PS.avg fun x : ΩS => truncProdSmoothApprox clipSmooth lam (S x))
    (mul_nonneg hC₀ (Nat.cast_nonneg k)) hA hτ0 hτ1 ?_ ?_ hcj
  · intro lam hlam
    exact abs_avg_truncProd_sub_avg_truncProdSmoothApprox_le_of_scalarApprox
      PR (hclip_range lam hlam) (hclip_approx lam hlam) R
  · intro lam hlam
    have h :=
      abs_avg_truncProd_sub_avg_truncProdSmoothApprox_le_of_scalarApprox
        PS (hclip_range lam hlam) (hclip_approx lam hlam) S
    simpa [abs_sub_comm] using h

/--
Low-degree estimate for `χ = truncProd` with `transitionSmoothClamp` and the invariance
hypothesis only for `0 < λ < 1`: for `A ≥ 1` and `0 < τ < 1`, the averages of `χ(R)` and `χ(S)`
differ by at most `(2k + C₁) A^d τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_transitionSmoothClamp_cj_strictScale
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    {C₁ A τ : ℝ}
    (hA : 1 ≤ A) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hcj : ∀ lam : ℝ, 0 < lam → lam < 1 →
      |PR.avg (fun x : ΩR => truncProdSmoothApprox transitionSmoothClamp lam (R x)) -
          PS.avg (fun x : ΩS => truncProdSmoothApprox transitionSmoothClamp lam (S x))|
        ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * (k : ℝ) + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  have h :=
    abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj_strictScale
      PR PS R S transitionSmoothClamp
      (C₀ := 1) (C₁ := C₁) (A := A) (τ := τ)
      (by norm_num) hA hτ0 hτ1
      (fun lam hlam t => transitionSmoothClamp_range hlam t)
      (fun lam hlam t => by
        simpa using abs_clamp01_sub_transitionSmoothClamp_le hlam t)
      hcj
  simpa [mul_assoc] using h

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]
variable {m n k : ℕ}

/--
Coefficient-level power-law bound for `χ = truncProd` with `transitionSmoothClamp`, with the
invariance hypothesis only for `0 < λ < 1`. For `A > 1`, `K ≥ log A + 1` and `C₁ ≥ 0` there are
`c, C > 0` such that, for `0 < γ < 1`, `0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`:
if for every `λ ∈ (0,1)` the averages of the smoothed product of the degree-`≤ d` part differ by
at most `C₁ A^d λ^{-2} √τ`, and the high-degree variance is at most `e^{-2γd}`, then the averages
of `χ(Q)` differ by at most `C τ^{cγ/K}`. This is the scale range used in Mossel's Theorem 4.2,
where `λ = τ^{1/6}` and `τ < 1/2`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionSmoothClamp_cj_strictScale
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam → lam < 1 →
          |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
              (fun x : NonemptyTensorPowerType ΩR n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PR ER d x)) -
            (FiniteProbabilityMass.tensorPrefixMass PS n).avg
              (fun x : NonemptyTensorPowerType ΩS n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PS ES d x))|
            ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  have hL : 0 ≤ 2 * (k : ℝ) + C₁ := by positivity
  rcases Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff
      PR PS ER ES (A := A) (K := K) (L := 2 * (k : ℝ) + C₁)
      (β := 1 / 6) hA hK hL (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hcj htail
  have hτ1 : τ < 1 := by linarith
  have hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
        ≤ (2 * (k : ℝ) + C₁) *
          (A ^ d * τ ^ (1 / 6 : ℝ)) := by
    have h :=
      FiniteProbabilityMass.abs_avg_truncProd_twoMass_le_of_transitionSmoothClamp_cj_strictScale
        (FiniteProbabilityMass.tensorPrefixMass PR n)
        (FiniteProbabilityMass.tensorPrefixMass PS n)
        (fun x : NonemptyTensorPowerType ΩR n =>
          Q.lowDegreeTensorPrefixEval PR ER d x)
        (fun x : NonemptyTensorPowerType ΩS n =>
          Q.lowDegreeTensorPrefixEval PS ES d x)
        (C₁ := C₁) (A := A) (τ := τ)
        (le_of_lt hA) hτ0 hτ1 hcj
    simpa [mul_assoc] using h
  exact hend γ τ hγ0 hγ1 hτ0 hτhalf hlow htail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
