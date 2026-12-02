import PCP.BGHSV04.General.Parameters.EnlargedField
import PCP.BGHSV04.General.Window.Degrees

/-!
# The enlarged field satisfies the window verifier's field-size hypothesis

`exists_generalWindowVerifier_atDegrees` discharges all thirteen of its degree side conditions from
the single hypothesis

`hFsize : ((generalWindowRootNumerator m h : ℕ) : ℝ) ≤ ε · |F|`,  `generalWindowRootNumerator m h =
(118·m·(m+1) + 1)·2^h`.

`blockMainConstructField_generalWindow_rootZero_infeasible` shows the §6.2 field fails it.  This
file shows that `blockWindowMainConstructField m n ε` satisfies it for every `ε > 0`
(`blockWindowMainConstructField_hFsize`).

Two remarks on the constants.  The infeasibility proof measures against `116m² + 1`, the numerator
of the `b = 1` case of the constraint condition; `hFsize` itself asks for `118·m·(m+1) + 1`, which
is larger.  The same exponent covers both, because `blockWindowFieldExponent` is chosen against
`16384·m²/ε` and `118·m·(m+1) + 1 ≤ 237m²` for `m ≥ 1`, a factor `237/16384 ≈ 1/69` of slack.
Second, the condition is exactly the one that fails over the §6.2 field: the `ε` here is the same
`ε` the window verifier uses.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The coefficient bound behind `blockWindowMainConstructField_hFsize`:
`118·m·(m+1) + 1 ≤ 16384·m²` for `m ≥ 1`. -/
theorem generalWindowRootNumerator_coeff_le {m : ℝ} (hm : 1 ≤ m) :
    118 * m * (m + 1) + 1 ≤ 16384 * m ^ 2 := by
  nlinarith [hm, sq_nonneg (m - 1)]

/-- `ε · 2^{blockWindowFieldExponent m ε}` dominates the `hFsize` coefficient
`118·m·(m+1) + 1`. -/
theorem generalWindowRootNumerator_coeff_le_pow {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) :
    (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) ≤
      ε * ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow := pow_blockWindowFieldExponent_ge hm ε
  have hcoeff := generalWindowRootNumerator_coeff_le hmR
  have hscale : ε * (16384 * ((m : ℝ) ^ 2 / ε)) = 16384 * (m : ℝ) ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hpow hε0.le]

/-- **The enlarged field satisfies the general-`m` window verifier's field-size hypothesis.**

The positive counterpart of `blockMainConstructField_generalWindow_rootZero_infeasible`: over
`blockWindowMainConstructField m n ε` the hypothesis `hFsize` of
`exists_generalWindowVerifier_atDegrees` holds for *every* `ε > 0`, whereas over
`blockMainConstructField m n` it fails for every `ε ≤ 29m/8192`. -/
theorem blockWindowMainConstructField_hFsize {m : ℕ} (hm : 0 < m) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ((generalWindowRootNumerator m (blockHeight m n) : ℕ) : ℝ) ≤
      ε * (Fintype.card (blockWindowMainConstructField m n ε) : ℝ) := by
  have hcard : (Fintype.card (blockWindowMainConstructField m n ε) : ℝ) =
      ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) * (2 : ℝ) ^ blockHeight m n := by
    rw [blockWindowMainConstructField_card, pow_add]
    push_cast
    ring
  have hnum : ((generalWindowRootNumerator m (blockHeight m n) : ℕ) : ℝ) =
      (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) * (2 : ℝ) ^ blockHeight m n := by
    unfold generalWindowRootNumerator
    push_cast
    ring
  have hcoeff := generalWindowRootNumerator_coeff_le_pow hm hε0
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ blockHeight m n := by positivity
  rw [hnum, hcard]
  calc (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) * (2 : ℝ) ^ blockHeight m n
      ≤ (ε * ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ)) * (2 : ℝ) ^ blockHeight m n :=
        mul_le_mul_of_nonneg_right hcoeff hP0.le
    _ = ε * (((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) * (2 : ℝ) ^ blockHeight m n) := by ring

end

end
end PCP.BGHSV04
