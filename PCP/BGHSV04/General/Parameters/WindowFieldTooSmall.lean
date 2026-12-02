import PCP.BGHSV04.General.Window.Constant

/-!
# The §6.2 field is too small for the general-`m` window verifier

`exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep`
(`PCP.BGHSV04.General.Window.PCPP`) has two degree side conditions that pull against each other
over the §6.2 field `blockMainConstructField m n`:

* `hconstraint` forces the constraint degree `dP` up.  With `|ConstantGateType| = 72` and
  `|Fin 4 → ZMod 2| = 16` its `b = 1` case reads
  `((72 - 1) + 3·(16 - 1)) · (m · 2^h) = 116 · m · 2^h ≤ dP`, where `h = blockHeight m n`;
* `hrootZero` forces it down: `(m·dP + 2^h)/|F| ≤ ε`, the Schwartz–Zippel error bound of the
  Zero-Propagation test.

Together they need `|F| ≥ (116 m² + 1) · 2^h / ε`, i.e. field exponent
`blockFieldExponent m ≥ log₂(116 m²/ε)`.  `PCP.BGHSV04.General.Parameters.Field` fixes
`blockFieldExponent m = 14 + ⌈log₂ m⌉ < log₂(32768 m)`, which is short by a factor
`≈ 116 m/(32768 ε)`: one factor of `m`, and the whole `1/ε` dependence.

`blockMainConstruct_rootBound` is correct, but for a different numerator.  It proves
`117·(m·2^h)/|F| ≤ 1/100`, i.e. one factor `m` and `ε` fixed at `1/100`.  The window verifier's
`hrootZero` numerator is `(n + 1)·dP = m · dP`, so the `m` from `hconstraint` and the `m` from the
ambient dimension multiply; and `ε` cannot be fixed at `1/100`, because `hundredth_lowDegree_not_le`
(`PCP.BGHSV04.General.Parameters.Alpha`) shows `ε = 1/100` is inadmissible when the BSVW
(Ben-Sasson–Sudan–Vadhan–Wigderson) constant `α` is small, and nothing bounds `α` below.

`blockMainConstructField_generalWindow_rootZero_infeasible` below makes this precise: over
`blockMainConstructField m n`, no admissible `dP` satisfies `hrootZero` once `ε ≤ 29m/8192`.
At `ε = 1/100` that already rules out every `m ≥ 3`, and at `ε = bsvwEpsilon α` it rules out every
`m ≥ 1` once `α < 29/(8192 · 2^28)`.

Two other constants of the `m = 1` construction fall short in the same way:
`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement` (short by `2.45·10⁹`) and the
window's own `hcAlg` (short by `48/γ`, treated in `PCP.BGHSV04.General.Window.Constant`).  §2
defines the larger exponent `blockWindowFieldExponent m ε = 14 + 2⌈log₂ m⌉ + ⌈log₂⌈1/ε⌉⌉`, which
`blockWindowFieldExponent_rootZero_le` shows does satisfy the condition, with a factor `117/16384`
to spare.  The field of that exponent is `blockWindowMainConstructField`
(`PCP.BGHSV04.General.Parameters.EnlargedField`), over which the field-level numerics of
`PCP.BGHSV04.General.Parameters.SamplingNumerics` and
`PCP.BGHSV04.General.Parameters.WindowNumerics` are restated.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-! ### 1. The obstruction -/

/-- `2^{blockFieldExponent m} < 32768·m`: the §6.2 field has at most one factor `m` of margin
above its `m = 1` value `2^14`. -/
theorem pow_blockFieldExponent_lt {m : ℕ} (hm : 0 < m) :
    2 ^ blockFieldExponent m < 32768 * m := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm1' : m = 1 := by omega
    subst hm1'
    unfold blockFieldExponent
    norm_num
  · have hclog : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm2
    have hsplit : (2 : ℕ) ^ blockFieldExponent m = 32768 * 2 ^ (Nat.clog 2 m - 1) := by
      unfold blockFieldExponent
      have hexp : 14 + Nat.clog 2 m = 15 + (Nat.clog 2 m - 1) := by omega
      rw [hexp, pow_add]
      norm_num
    omega

/-- The `b = 1` case of the window verifier's `hconstraint`, evaluated: `116 · m · 2^h ≤ dP`. -/
theorem generalWindow_constraintDegree_forced {m h dP : ℕ}
    (hconstraint :
      ((Fintype.card ConstantGateType - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        (m * Fintype.card (Fin h → ZMod 2)) ≤ dP) :
    116 * (m * 2 ^ h) ≤ dP := by
  have h4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by simp
  rw [h4, hcard, constantGateType_card_eq] at hconstraint
  simpa using hconstraint

/-- The residual arithmetic of the obstruction: `(116 m² + 1)/E > 29m/8192` for `E < 32768 m`. -/
theorem generalWindow_rootZero_gap {m E : ℝ} (hm : 1 ≤ m) (hE0 : 0 < E) (hE : E < 32768 * m) :
    29 * m / 8192 < (116 * m ^ 2 + 1) / E := by
  rw [lt_div_iff₀ hE0]
  have hmpos : (0 : ℝ) < m := by linarith
  nlinarith [mul_pos hmpos hmpos]

/-- **The §6.2 field cannot meet the window verifier's Zero-Propagation root condition.**

For every constraint degree `dP` that `hconstraint` admits, the `hrootZero` ratio
`(m·dP + 2^h)/|F|` over `blockMainConstructField m n` strictly exceeds `29m/8192`.  So `hrootZero`
— which asks for that ratio to be at most `ε` — is unsatisfiable in the whole regime
`ε ≤ 29m/8192`: at `ε = 1/100` for every `m ≥ 3`, and at `ε = bsvwEpsilon α` for every `m` once
`α < 29/(8192·2^28)`. -/
theorem blockMainConstructField_generalWindow_rootZero_infeasible
    {m n dP : ℕ} (hm : 0 < m) {ε : ℝ}
    (hdP : 116 * (m * 2 ^ blockHeight m n) ≤ dP)
    (hε : ε ≤ 29 * (m : ℝ) / 8192) :
    ε < ((m * dP + Fintype.card (Fin (blockHeight m n) → ZMod 2) : ℕ) : ℝ) /
      (Fintype.card (blockMainConstructField m n) : ℝ) := by
  have hcard : Fintype.card (Fin (blockHeight m n) → ZMod 2) = 2 ^ blockHeight m n := by simp
  rw [hcard]
  have hnat : (116 * m ^ 2 + 1) * 2 ^ blockHeight m n ≤ m * dP + 2 ^ blockHeight m n := by
    have hstep : m * (116 * (m * 2 ^ blockHeight m n)) ≤ m * dP := Nat.mul_le_mul_left m hdP
    have hrw : m * (116 * (m * 2 ^ blockHeight m n)) = 116 * m ^ 2 * 2 ^ blockHeight m n := by
      ring
    have hexp : (116 * m ^ 2 + 1) * 2 ^ blockHeight m n =
        116 * m ^ 2 * 2 ^ blockHeight m n + 2 ^ blockHeight m n := by ring
    omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ blockHeight m n := by positivity
  have hE0 : (0 : ℝ) < (2 : ℝ) ^ blockFieldExponent m := by positivity
  have hE : (2 : ℝ) ^ blockFieldExponent m < 32768 * (m : ℝ) := by
    have hnatE : (2 : ℕ) ^ blockFieldExponent m < 32768 * m := pow_blockFieldExponent_lt hm
    exact_mod_cast hnatE
  have hFR : (Fintype.card (blockMainConstructField m n) : ℝ) =
      (2 : ℝ) ^ blockHeight m n * (2 : ℝ) ^ blockFieldExponent m := by
    rw [blockMainConstructField_card, pow_add]
    push_cast
    ring
  have hnumR : (116 * (m : ℝ) ^ 2 + 1) * (2 : ℝ) ^ blockHeight m n ≤
      ((m * dP + 2 ^ blockHeight m n : ℕ) : ℝ) := by
    have hcast : (((116 * m ^ 2 + 1) * 2 ^ blockHeight m n : ℕ) : ℝ) ≤
        ((m * dP + 2 ^ blockHeight m n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hlow : (116 * (m : ℝ) ^ 2 + 1) / (2 : ℝ) ^ blockFieldExponent m ≤
      ((m * dP + 2 ^ blockHeight m n : ℕ) : ℝ) /
        (Fintype.card (blockMainConstructField m n) : ℝ) := by
    rw [hFR, div_le_div_iff₀ hE0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hnumR hE0.le]
  have hgap := generalWindow_rootZero_gap (m := (m : ℝ))
    (E := (2 : ℝ) ^ blockFieldExponent m) hmR hE0 hE
  linarith

/-! ### 2. The larger field exponent -/

/-- **The field exponent the general-`m` window verifier needs:**
`14 + 2⌈log₂ m⌉ + ⌈log₂⌈1/ε⌉⌉`.

One `⌈log₂ m⌉` pays for the constraint degree's factor `m`, a second for the ambient dimension's,
and `⌈log₂(1/ε)⌉` for the Schwartz–Zippel error bound, which cannot be fixed at `1/100` because `ε`
is derived from the BSVW constant `α`. -/
def blockWindowFieldExponent (m : ℕ) (ε : ℝ) : ℕ :=
  14 + 2 * Nat.clog 2 m + Nat.clog 2 ⌈1 / ε⌉₊

theorem blockFieldExponent_le_blockWindowFieldExponent (m : ℕ) (ε : ℝ) :
    blockFieldExponent m ≤ blockWindowFieldExponent m ε := by
  unfold blockFieldExponent blockWindowFieldExponent
  omega

/-- `16384 · m²/ε ≤ 2^{blockWindowFieldExponent m ε}` for `m > 0`. -/
theorem pow_blockWindowFieldExponent_ge {m : ℕ} (hm : 0 < m) (ε : ℝ) :
    16384 * ((m : ℝ) ^ 2 / ε) ≤ ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) := by
  have hmsq : m ^ 2 ≤ (2 ^ Nat.clog 2 m) ^ 2 := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) m
    exact Nat.pow_le_pow_left this 2
  have hinv : ⌈1 / ε⌉₊ ≤ 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ := Nat.le_pow_clog (by norm_num) _
  have hsplit : (2 : ℕ) ^ blockWindowFieldExponent m ε =
      16384 * ((2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊) := by
    unfold blockWindowFieldExponent
    rw [pow_add, pow_add, ← pow_mul]
    ring
  have hnat : m ^ 2 * ⌈1 / ε⌉₊ ≤ (2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ :=
    Nat.mul_le_mul hmsq hinv
  have hnatR : ((m ^ 2 * ⌈1 / ε⌉₊ : ℕ) : ℝ) ≤
      (((2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hceil : (1 : ℝ) / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : (m : ℝ) ^ 2 / ε = (m : ℝ) ^ 2 * (1 / ε) := by ring
  have hstep : (m : ℝ) ^ 2 * (1 / ε) ≤ (m : ℝ) ^ 2 * (⌈1 / ε⌉₊ : ℝ) := by
    have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hceil hm2
  rw [hsplit]
  push_cast at hnatR ⊢
  rw [hdiv]
  nlinarith [hstep, hnatR]

/-- **The larger exponent satisfies the window verifier's root condition**, with a factor
`117/16384` to spare: `(116 m² + 1)/2^{blockWindowFieldExponent m ε} ≤ ε`. -/
theorem blockWindowFieldExponent_rootZero_le {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) :
    (116 * (m : ℝ) ^ 2 + 1) / ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) ≤ ε := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow := pow_blockWindowFieldExponent_ge hm ε
  have hEpos : (0 : ℝ) < ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hEpos]
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hscale : 16384 * ((m : ℝ) ^ 2 / ε) * ε = 16384 * (m : ℝ) ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hpow hε0.le, hm2]

end

end
end PCP.BGHSV04
