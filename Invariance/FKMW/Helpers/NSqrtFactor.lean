import Mathlib.Tactic

/-!
# Identities for `1/√n`

Small identities and bounds for the factor `1/√n` and its powers, as they appear in the
Lindeberg replacement error terms.
-/

namespace Invariance.FKMW

section

section

lemma abs_one_div_sqrt_nat_eq
    {n : ℕ} (hn_pos : 0 < n) :
    |(1 / Real.sqrt (n : ℝ) : ℝ)| = (1 / Real.sqrt (n : ℝ) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hnonneg : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
  simp

lemma one_div_sqrt_nat_le_one
    {n : ℕ} (hn_pos : 0 < n) :
    (1 / Real.sqrt (n : ℝ) : ℝ) ≤ 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have h1_le_n : (1 : ℕ) ≤ n := Nat.succ_le_iff.2 hn_pos
  have h1_le_nR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast h1_le_n
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt h1_le_nR
  simpa [one_div] using (inv_le_one_of_one_le₀ h1_le_sqrt)

lemma abs_one_div_sqrt_nat_pow_three_mul_eq
    {n : ℕ} (hn_pos : 0 < n) :
    (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have habs : |(1 / Real.sqrt (n : ℝ) : ℝ)| = (1 / Real.sqrt (n : ℝ) : ℝ) :=
    abs_one_div_sqrt_nat_eq hn_pos
  have hcalc :
      ((1 / Real.sqrt (n : ℝ) : ℝ) ^ (3 : ℕ)) * (n : ℝ) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
    have : Real.sqrt (n : ℝ) ^ (2 : ℕ) = (n : ℝ) := by
      simp [pow_two]
    field_simp [hsqrt_ne]
    simp only [this]
  simpa [habs, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hcalc

lemma sqrt_abs_one_div_sqrt_nat_sq
    {n : ℕ} (hn_pos : 0 < n) :
    Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hnonneg : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
  calc
    Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) = |(1 / Real.sqrt (n : ℝ) : ℝ)| := by
      simp [pow_two]
    _ = (1 / Real.sqrt (n : ℝ) : ℝ) := by
      rw [abs_of_nonneg hnonneg]

end

end

end Invariance.FKMW
