import Invariance.Mossel.Hypercontractivity.Vector

/-!
# One-coordinate Lindeberg estimates

This file formalizes the quantitative estimate in the middle of the proof of Theorem 4.1 of
Mossel, *Gaussian bounds for noise correlation of functions* (the invariance principle, called
CJ in Lean names). After Taylor expansion and cancellation of the terms of degree `< 3`, the
remaining error is controlled by ordered third moments of the one-coordinate increments.
Hypercontractivity and the coordinate second-moment bound convert this into the paper's
`2 B k^3 η^{-3d} I^{3/2}` estimate.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
One-coordinate Taylor error estimate after the hypercontractive third-moment
bound has been applied to the two increments `R` and `S`.
-/
theorem cjOneCoordinateTaylorError_le_hypercontractive
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (R S : Fin k → Ω → ℝ)
    {error B K I : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hI : 0 ≤ I)
    (hTaylor :
      error ≤ B *
        ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))))
    (hR_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (P.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (P.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, P.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, P.secondMoment (S j) ≤ I) :
    error ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) * K ^ (3 : ℕ) *
        (I * Real.sqrt I) := by
  have hR :=
    sum_orderedTriple_avg_abs_le_commonSecondMoment
      P R hK hR_l3_l2 hR_second
  have hS :=
    sum_orderedTriple_avg_abs_le_commonSecondMoment
      P S hK hS_l3_l2 hS_second
  have hsum :
      (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))
        ≤
      ((k : ℝ) ^ (3 : ℕ) *
          (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) +
        ((k : ℝ) ^ (3 : ℕ) *
          (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) := by
    exact add_le_add hR hS
  calc
    error
        ≤ B *
          ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
              P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)) +
            (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
              P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))) := hTaylor
    _ ≤ B *
        (((k : ℝ) ^ (3 : ℕ) *
            (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I)) +
          ((k : ℝ) ^ (3 : ℕ) *
            (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I))) :=
        mul_le_mul_of_nonneg_left hsum hB
    _ = 2 * B * (k : ℝ) ^ (3 : ℕ) * K ^ (3 : ℕ) *
        (I * Real.sqrt I) := by
        have hsqrt_mul : Real.sqrt I * Real.sqrt I = I := by
          rw [← sq, Real.sq_sqrt hI]
        have hsqrt_cube :
            K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I =
              K ^ (3 : ℕ) * (I * Real.sqrt I) := by
          rw [show K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I =
              K ^ (3 : ℕ) * ((Real.sqrt I * Real.sqrt I) * Real.sqrt I) by ring]
          rw [hsqrt_mul]
        rw [hsqrt_cube]
        ring

/--
The same estimate with the hypercontractive constant written in the paper's
degree form `eta^{-d}`.
-/
theorem cjOneCoordinateTaylorError_le_eta
    (P : FiniteProbabilityMass Ω) {k d : ℕ}
    (R S : Fin k → Ω → ℝ)
    {error B η I : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η)
    (hI : 0 ≤ I)
    (hTaylor :
      error ≤ B *
        ((∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |R a ω * R b ω * R c ω|)) +
          (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
            P.avg (fun ω : Ω => |S a ω * S b ω * S c ω|))))
    (hR_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (R j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (P.secondMoment (R j)))
    (hS_l3_l2 : ∀ j : Fin k,
      (P.thirdAbsMoment (S j)) ^ (1 / 3 : ℝ) ≤
        (1 / η ^ d) * Real.sqrt (P.secondMoment (S j)))
    (hR_second : ∀ j : Fin k, P.secondMoment (R j) ≤ I)
    (hS_second : ∀ j : Fin k, P.secondMoment (S j) ≤ I) :
    error ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
  have hK_nonneg : 0 ≤ 1 / η ^ d := by
    positivity
  have hbase :=
    cjOneCoordinateTaylorError_le_hypercontractive
      P R S hB hK_nonneg hI hTaylor hR_l3_l2 hS_l3_l2 hR_second hS_second
  calc
    error
        ≤ 2 * B * (k : ℝ) ^ (3 : ℕ) * (1 / η ^ d) ^ (3 : ℕ) *
          (I * Real.sqrt I) := hbase
    _ = 2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (I * Real.sqrt I) := by
        field_simp [pow_ne_zero d hη.ne', pow_ne_zero (3 * d) hη.ne']
        ring

end FiniteProbabilityMass

end

end Invariance.Mossel
