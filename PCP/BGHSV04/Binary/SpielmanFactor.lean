import PCP.BGHSV04.Binary.ECC

/-!
# The Spielman robustness factor is bounded below uniformly in the block size

`spielmanRobustFactor a = min 1 (E.distance * b / (2 * (a + b)))` with `b = E.blockLength a`
multiplies every proof-side case of the §8.3 robustness thresholds, and the message length
`a = bundleBits` (the bit width of a §8.2 bundle symbol) grows with the circuit size.  An
asymptotic parameter selection for Theorem 3.1 therefore needs this factor not to degrade as
`a → ∞`.

It does not, because the code family has constant rate: `E.rate ≥ 1` gives
`a ≤ E.rate * a ≤ E.blockLength a`, so the block-length ratio `b / (a + b)` is at least `1/2`.
Hence `spielmanRobustFactor a ≥ min 1 (E.distance / 4)` for `0 < a`, a fixed positive real
independent of `a` (`spielmanRobustFactorLowerBound_le`).

`spielmanECCFamily` is obtained by `Classical.choice` from `Codes.Spielman.exists_binaryECCFamily`,
so `E.distance` is not a numeral and the bound is stated with `E.distance` left symbolic.  Since
the universal constant `c` of Theorem 3.1 is existentially quantified, a parameter selection can
choose it above `1 / spielmanRobustFactorLowerBound`.
-/

namespace PCP.BGHSV04
section

open Codes.Spielman

noncomputable section

/-- The uniform lower bound for `spielmanRobustFactor`: a positive real depending only on the
Spielman family, not on the block size. -/
noncomputable def spielmanRobustFactorLowerBound : ℝ :=
  min 1 (spielmanECCFamily.distance / 4)

theorem spielmanRobustFactorLowerBound_pos : 0 < spielmanRobustFactorLowerBound := by
  have hd : 0 < spielmanECCFamily.distance := spielmanECCFamily.distance_pos
  unfold spielmanRobustFactorLowerBound
  exact lt_min (by norm_num) (by linarith)

theorem spielmanRobustFactorLowerBound_le_one : spielmanRobustFactorLowerBound ≤ 1 :=
  min_le_left _ _

/-- The message length never exceeds the block length: the family has rate at least one block
symbol per message symbol (`rate_pos` plus `rate_mul_le_blockLength`). -/
theorem le_eccBlockLength (a : ℕ) : a ≤ eccBlockLength a := by
  have hrate : 1 ≤ spielmanECCFamily.rate := spielmanECCFamily.rate_pos
  have h1 : 1 * a ≤ spielmanECCFamily.rate * a := Nat.mul_le_mul_right a hrate
  exact le_trans (by simpa using h1) (spielmanECCFamily.rate_mul_le_blockLength a)

/-- **The Spielman robustness factor does not degrade with the block size**: for `0 < a`,
`spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a`.

The hypothesis `0 < a` is necessary: `spielmanBlockLength D 0 = 0` by definition, so
`spielmanRobustFactor 0 = 0`. Every use in §8.3 has `hA : 0 < bundleBits`. -/
theorem spielmanRobustFactorLowerBound_le {a : ℕ} (ha : 0 < a) :
    spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a := by
  have hd : 0 < spielmanECCFamily.distance := spielmanECCFamily.distance_pos
  have hab : (a : ℝ) ≤ (eccBlockLength a : ℝ) := by exact_mod_cast le_eccBlockLength a
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < (eccBlockLength a : ℝ) := lt_of_lt_of_le ha0 hab
  refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
  have hcast : ((a + eccBlockLength a : ℕ) : ℝ) = (a : ℝ) + (eccBlockLength a : ℝ) := by
    push_cast
    ring
  have hden : (0 : ℝ) < 2 * ((a + eccBlockLength a : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  rw [le_div_iff₀ hden, hcast]
  nlinarith

end

end
end PCP.BGHSV04
