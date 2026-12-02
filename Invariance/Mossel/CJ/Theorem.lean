import Invariance.Mossel.CJ.LindebergTaylor
import Invariance.Mossel.CJ.Summation

/-!
# Theorem 4.1 (invariance principle) from coordinate Taylor data

This file combines the two main pieces of the proof of Theorem 4.1 of Mossel, *Gaussian bounds
for noise correlation of functions* (the invariance principle for test functions with bounded
third derivatives, called CJ in Lean names): the one-coordinate Taylor cancellation estimate and
the final summation of influence errors. The per-coordinate assumptions are bundled in
`CJCoordinateTaylorData`, so the main theorems do not expose the Taylor-remainder algebra at
every coordinate.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- The hypercontractivity parameter `η = (1/2) α^{1/6}`, the lower bound on `η_3(α)` in
Proposition 3.18 of Mossel (Wolff's bound), used in the proof of Theorem 4.1. -/
def mosselWolffEta (α : ℝ) : ℝ :=
  (1 / 2) * α ^ (1 / 6 : ℝ)

/-- The factor `(8 / √α)^d`, which equals `η^{-3d}` for Wolff's `η = (1/2) α^{1/6}`. -/
def mosselCjAlphaFactor (α : ℝ) (d : ℕ) : ℝ :=
  (8 / Real.sqrt α) ^ d

theorem mosselWolffEta_pos {α : ℝ} (hα : 0 < α) :
    0 < mosselWolffEta α := by
  unfold mosselWolffEta
  positivity

/--
The arithmetic normalization in the proof of Theorem 4.1 of Mossel: with `η = (1/2) α^{1/6}`,
one has `η^{-3d} = (8 / √α)^d`.
-/
theorem inv_mosselWolffEta_pow_eq_alphaFactor {α : ℝ}
    (hα : 0 < α) (d : ℕ) :
    1 / (mosselWolffEta α) ^ (3 * d) = mosselCjAlphaFactor α d := by
  unfold mosselWolffEta mosselCjAlphaFactor
  have hroot :
      (α ^ (1 / 6 : ℝ)) ^ (3 * d) = (Real.sqrt α) ^ d := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (le_of_lt hα)]
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (le_of_lt hα)]
    congr 1
    norm_num
    ring
  have hsqrt_ne : Real.sqrt α ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hα)
  rw [mul_pow, hroot]
  rw [div_pow]
  field_simp [hsqrt_ne]
  norm_num
  ring_nf
  rw [show Real.sqrt α ^ d * (Real.sqrt α)⁻¹ ^ d * 8 ^ d =
      (Real.sqrt α * (Real.sqrt α)⁻¹) ^ d * 8 ^ d by
        rw [mul_pow]]
  rw [mul_inv_cancel₀ hsqrt_ne, one_pow, one_mul]
  rw [Nat.mul_comm d 3, pow_mul]
  norm_num

/--
All one-coordinate data needed to apply the Taylor-cancellation Lindeberg step
at a fixed coordinate of the hybrid chain.  The functions `R` and `S` are the
two one-coordinate increments, while `lowR` and `lowS` are the expected Taylor
terms of degree `< 3` on the two sides.
-/
structure CJCoordinateTaylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : Probability.FiniteProbabilityMass Ω) (k d : ℕ)
    (B η I ER ES : ℝ) where
  R : Fin k → Ω → ℝ
  S : Fin k → Ω → ℝ
  lowR : ι → ℝ
  lowS : ι → ℝ
  low_match : ∀ a : ι, lowR a = lowS a
  R_taylor :
    |ER - ∑ a : ι, lowR a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|))
  S_taylor :
    |ES - ∑ a : ι, lowS a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))
  R_l3_l2 : ∀ j : Fin k,
    (P.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
      (1 / η ^ d) * Real.sqrt (P.secondMoment (R j))
  S_l3_l2 : ∀ j : Fin k,
    (P.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
      (1 / η ^ d) * Real.sqrt (P.secondMoment (S j))
  R_second : ∀ j : Fin k, P.secondMoment (R j) ≤ I
  S_second : ∀ j : Fin k, P.secondMoment (S j) ≤ I

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Theorem 4.1 of Mossel, in the form obtained once each coordinate of the hybrid chain has the
Taylor-cancellation data of the proof. For `Q` of degree `≤ d` with `Var(Q) ≤ 1` and all
influences at most `τ`, the conclusion is `|E 0 - E n| ≤ 2 d B k^3 η^{-3d} √τ`.
-/
theorem cjEndpointError_le_paper_of_taylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : Probability.FiniteProbabilityMass Ω)
    {τ : ℝ} {d : ℕ} {B η : ℝ}
    (E : ℕ → ℝ)
    (hB : 0 ≤ B) (hη : 0 < η)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateTaylorData (Ω := Ω) (ι := ι) P k d B η (Q.influence i)
        (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / η ^ (3 * d) := by
  refine Q.cjEndpointError_le_paper E hB hη hsupp hsmall hvar ?_
  intro i
  rcases hdata i with
    ⟨R, S, lowR, lowS, hlow, hR_taylor, hS_taylor,
      hR_l3_l2, hS_l3_l2, hR_second, hS_second⟩
  have hstep :=
    FiniteProbabilityMass.cjOneCoordinateExpectationDifference_le_eta_of_taylor
      P R S (E (i : ℕ)) (E ((i : ℕ) + 1)) lowR lowS
      hB hη (Q.influence_nonneg i)
      hlow hR_taylor hS_taylor
      hR_l3_l2 hS_l3_l2 hR_second hS_second
  calc
    |E (i : ℕ) - E ((i : ℕ) + 1)|
        ≤ 2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
          (Q.influence i * Real.sqrt (Q.influence i)) := hstep
    _ =
        cjLindebergStepConstant B η d k *
          (Q.influence i * Real.sqrt (Q.influence i)) := by
        unfold cjLindebergStepConstant
        ring

/--
Theorem 4.1 of Mossel with Wolff's value `η = (1/2) α^{1/6}` substituted:
`|E 0 - E n| ≤ 2 d B k^3 (8 / √α)^d √τ`, the bound as displayed in the paper.
-/
theorem cjEndpointError_le_paper_alpha_of_taylorData
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : Probability.FiniteProbabilityMass Ω)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα : 0 < α) (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (hdata : ∀ i : Fin n,
      CJCoordinateTaylorData (Ω := Ω) (ι := ι) P k d B
        (mosselWolffEta α) (Q.influence i)
        (E (i : ℕ)) (E ((i : ℕ) + 1))) :
    |E 0 - E n| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        mosselCjAlphaFactor α d * Real.sqrt τ := by
  have hη : 0 < mosselWolffEta α := mosselWolffEta_pos hα
  have hbase :=
    Q.cjEndpointError_le_paper_of_taylorData
      P E hB hη hsupp hsmall hvar hdata
  calc
    |E 0 - E n|
        ≤ 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
          Real.sqrt τ / (mosselWolffEta α) ^ (3 * d) := hbase
    _ =
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        mosselCjAlphaFactor α d * Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              Real.sqrt τ / (mosselWolffEta α) ^ (3 * d)
            =
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              (1 / (mosselWolffEta α) ^ (3 * d)) * Real.sqrt τ by
            ring]
        rw [inv_mosselWolffEta_pow_eq_alphaFactor hα d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
