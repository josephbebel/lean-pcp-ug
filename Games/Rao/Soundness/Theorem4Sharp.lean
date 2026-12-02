import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Games.Rao.Theorem4Sharp

/-!
# Decay of the sharper Theorem 4 bounds

`Games.Rao.Soundness.Theorem4` derives soundness amplification from the Theorem 4 constants
`raoTheorem4Alpha`.  This file proves the corresponding decay facts for the sharper constants
`raoTheorem4SharpAlpha` and `raoTheorem4SharpRealAlpha` of `Games.Rao.Theorem4Sharp`: the bound
`(1 - ε/2)^(α ε n)` falls below any `δ > 0` for large `n`, and is antitone in `n`.
-/

namespace Games.Rao

noncomputable section

open Filter

/-- For `0 < ε ≤ 1` and `δ > 0` there is `n` with
`(1 - ε/2)^⌊raoTheorem4SharpAlpha · ε · n⌋ ≤ δ`. -/
theorem exists_raoTheorem4Sharp_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) ≤ δ := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith
  have hpow_tendsto :
      Tendsto (fun m : ℕ => b ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hevent : ∀ᶠ m : ℕ in atTop, b ^ m ≤ δ :=
    hpow_tendsto.eventually (eventually_le_nhds hδ0)
  rcases eventually_atTop.mp hevent with ⟨m, hm⟩
  let C : ℝ := (m : ℝ) / (raoTheorem4SharpAlpha * ε)
  rcases exists_nat_ge C with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hcoef_pos : 0 < raoTheorem4SharpAlpha * ε :=
    mul_pos raoTheorem4SharpAlpha_pos hε0
  have hm_le_arg : (m : ℝ) ≤ raoTheorem4SharpAlpha * ε * (n : ℝ) := by
    dsimp [C] at hn
    rw [div_le_iff₀ hcoef_pos] at hn
    nlinarith
  have harg_nonneg : 0 ≤ raoTheorem4SharpAlpha * ε * (n : ℝ) := by
    positivity
  have hm_floor : m ≤ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) := by
    rw [Nat.le_floor_iff harg_nonneg]
    exact hm_le_arg
  simpa [b] using hm (Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ))) hm_floor

/-- For `0 < ε ≤ 1` and `δ > 0` there is `n` with
`(1 - ε/2)^(raoTheorem4SharpRealAlpha · ε · n) ≤ δ` (real exponent). -/
theorem exists_raoTheorem4Sharp_real_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤ δ := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith
  have hb1le : b ≤ 1 := le_of_lt hb1
  have hpow_tendsto :
      Tendsto (fun m : ℕ => b ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hevent : ∀ᶠ m : ℕ in atTop, b ^ m ≤ δ :=
    hpow_tendsto.eventually (eventually_le_nhds hδ0)
  rcases eventually_atTop.mp hevent with ⟨m, hm⟩
  let C : ℝ := (m : ℝ) / (raoTheorem4SharpRealAlpha * ε)
  rcases exists_nat_ge C with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hcoef_pos : 0 < raoTheorem4SharpRealAlpha * ε :=
    mul_pos raoTheorem4SharpRealAlpha_pos hε0
  have hm_le_arg : (m : ℝ) ≤ raoTheorem4SharpRealAlpha * ε * (n : ℝ) := by
    dsimp [C] at hn
    rw [div_le_iff₀ hcoef_pos] at hn
    nlinarith
  have hpow :
      b ^ (raoTheorem4SharpRealAlpha * ε * (n : ℝ)) ≤ b ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hb0 hb1le (by positivity) hm_le_arg
  have hmδ : b ^ (m : ℝ) ≤ δ := by
    rw [Real.rpow_natCast]
    exact hm m le_rfl
  exact hpow.trans hmδ

/-- The bound `(1 - ε/2)^⌊raoTheorem4SharpAlpha · ε · n⌋` is antitone in `n` for
`0 ≤ ε ≤ 1`. -/
theorem raoTheorem4Sharp_pow_antitone_nat {ε : ℝ} {N n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hNn : N ≤ n) :
    (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (n : ℝ)) ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4SharpAlpha * ε * (N : ℝ)) := by
  have hbase0 : 0 ≤ 1 - ε / 2 := by
    nlinarith
  have hbase1 : 1 - ε / 2 ≤ 1 := by
    nlinarith
  have harg :
      raoTheorem4SharpAlpha * ε * (N : ℝ) ≤
        raoTheorem4SharpAlpha * ε * (n : ℝ) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNn : (N : ℝ) ≤ (n : ℝ))
      (mul_nonneg (le_of_lt raoTheorem4SharpAlpha_pos) hε0)
  exact pow_le_pow_of_le_one hbase0 hbase1 (Nat.floor_mono harg)

end

end Games.Rao
