import Invariance.Mossel.Hypercontractivity.PropBdd

/-!
# Elementary exponential absorption

In the invariance bounds derived from Theorem 4.1 of Mossel, "Gaussian bounds for noise correlation
of functions" (the invariance principle, called CJ in Lean names), polynomial prefactors such as
`d · B^d` are absorbed into a larger exponential base. This file proves the two elementary
inequalities used: `C d B^d ≤ (2CB)^d` for `C, B ≥ 1` (`nat_mul_pow_le_two_mul_pow`), and
`C d B^d ≤ (2 max(C,1) max(B,1))^d` for `B ≥ 0` (`mul_nat_mul_pow_le_maxAbsorb_pow`).
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

/--
For `C, B ≥ 1` and every `d`, `C d B^d ≤ (2CB)^d`: the linear prefactor `d` is absorbed by
doubling the exponential base.
-/
theorem nat_mul_pow_le_two_mul_pow
    {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∀ d : ℕ, C * (d : ℝ) * B ^ d ≤ (2 * C * B) ^ d
  | 0 => by
      simp
  | d + 1 => by
      have hd_le_nat : d + 2 ≤ 2 ^ (d + 1) :=
        Nat.succ_le_of_lt (n := d + 1) Nat.lt_two_pow_self
      have hd_le : (((d + 1 : ℕ) : ℝ) + 1) ≤ 2 ^ (d + 1) := by
        exact_mod_cast hd_le_nat
      have hBpow_one : (1 : ℝ) ≤ B ^ (d + 1) := by
        calc
          (1 : ℝ) = 1 ^ (d + 1) := by simp
          _ ≤ B ^ (d + 1) := by gcongr
      have hCpow : C ≤ C ^ (d + 1) := by
        calc
          C = C * 1 := by ring
          _ ≤ C * C ^ d := by
                gcongr
                calc
                  (1 : ℝ) = 1 ^ d := by simp
                  _ ≤ C ^ d := by gcongr
          _ = C ^ (d + 1) := by rw [pow_succ']
      calc
        C * ((d + 1 : ℕ) : ℝ) * B ^ (d + 1)
            ≤ C * ((((d + 1 : ℕ) : ℝ) + 1)) * B ^ (d + 1) := by
              nlinarith
        _ ≤ C * (2 ^ (d + 1) : ℝ) * B ^ (d + 1) := by
              gcongr
        _ ≤ C ^ (d + 1) * (2 ^ (d + 1) : ℝ) * B ^ (d + 1) := by
              gcongr
        _ = (2 * C * B) ^ (d + 1) := by
              rw [pow_succ', pow_succ', pow_succ']
              ring

/--
For `B ≥ 0` and every `d`, `C d B^d ≤ (2 max(C,1) max(B,1))^d`.
-/
theorem mul_nat_mul_pow_le_maxAbsorb_pow
    {C B : ℝ} (hB0 : 0 ≤ B) :
    ∀ d : ℕ,
      C * (d : ℝ) * B ^ d
        ≤ (2 * max C 1 * max B 1) ^ d := by
  intro d
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hB_le : B ≤ max B 1 := le_max_left B 1
  have hBpow :
      B ^ d ≤ (max B 1) ^ d :=
    pow_le_pow_left₀ hB0 hB_le d
  have hnatB :
      (d : ℝ) * B ^ d ≤ (d : ℝ) * (max B 1) ^ d :=
    mul_le_mul_of_nonneg_left hBpow (Nat.cast_nonneg d)
  have hleft :
      C * ((d : ℝ) * B ^ d)
        ≤ max C 1 * ((d : ℝ) * (max B 1) ^ d) := by
    exact mul_le_mul hC_le hnatB
      (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hB0 d))
      (by positivity)
  calc
    C * (d : ℝ) * B ^ d
        = C * ((d : ℝ) * B ^ d) := by ring
    _ ≤ max C 1 * ((d : ℝ) * (max B 1) ^ d) := hleft
    _ = max C 1 * (d : ℝ) * (max B 1) ^ d := by ring
    _ ≤ (2 * max C 1 * max B 1) ^ d :=
        nat_mul_pow_le_two_mul_pow
          (show 1 ≤ max C 1 from le_max_right C 1)
          (show 1 ≤ max B 1 from le_max_right B 1)
          d

end

end Invariance.Mossel
