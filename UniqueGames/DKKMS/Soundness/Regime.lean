import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The parameter regime of the DKKMS soundness lemma

The soundness lemma of Section 5.2 of Dinur, Khot, Kindler, Minzer and Safra (DKKMS), *Towards a
Proof of the 2-to-1 Games Conjecture?* (`ThreeLin.lem_s`), is proved by contradiction against the
soundness of the outer PCP game (`ThreeLin.outer_soundness`), whose bound is `exp(-c·βk/exp q)`.
The players' strategies win with a probability `ε > 0` that depends on `δ` and `ℓ` but not on
`k`, so the contradiction needs a choice of `β` for which, simultaneously,

* `β·k` is a fixed constant `T` large enough that `exp(-cT/exp q) < ε`, so that the outer bound
  is below `ε`; and
* `β` is small enough for the covering property (`2^ℓ β ≤ 1/8`) and for the error terms
  `√β·k^{1/4}` of `ThreeLin.eq1` and of the conditional covering lemma to stay below a prescribed
  `θ`.

The paper takes `β = log log k / k`, i.e. `βk = log log k → ∞`.  A constant `βk = T`, chosen after
`ε` and `c` but before `k`, also works, and avoids the iterated logarithm.  This file proves the
elementary facts behind that choice:

* `exists_target_of_exp_lt`: a `T > 0` with `exp(-cT/exp q) < ε`, and
  `exists_rat_target_of_exp_lt`, the same with `T` rational;
* `exists_regime`: a threshold `k₀` past which `β := T/k` satisfies all of the smallness
  constraints at once (and `β·k = T` exactly);
* `err_le_of_sqrt_le`: the error allowance of the event `E₁` in the shape `exists_regime` gives.

The regime is the paper's `1/k ≪ β ≪ 1/√k`, at the lower end.
-/

noncomputable section

namespace UniqueGames.DKKMS

/-- **The target for `β·k`.**  Given the outer game's constant `c > 0`, the zoom-in dimension `q`
and a success probability `ε > 0`, there is a `T > 0` with `exp(-cT/exp q) < ε`.

`T := (|log ε|·exp q + 1)/c` works: then `cT/exp q = |log ε| + exp(-q) > -log ε`. -/
theorem exists_target_of_exp_lt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (q : ℕ) :
    ∃ T : ℝ, 0 < T ∧ Real.exp (-(c * T) / Real.exp q) < ε := by
  refine ⟨(|Real.log ε| * Real.exp q + 1) / c, by positivity, ?_⟩
  have hq : (0 : ℝ) < Real.exp (q : ℝ) := Real.exp_pos _
  have hcT : c * ((|Real.log ε| * Real.exp (q : ℝ) + 1) / c)
      = |Real.log ε| * Real.exp (q : ℝ) + 1 := by
    field_simp
  rw [hcT]
  have hlt : -(|Real.log ε| * Real.exp (q : ℝ) + 1) / Real.exp (q : ℝ) < Real.log ε := by
    rw [div_lt_iff₀ hq]
    have h1 : -Real.log ε ≤ |Real.log ε| := neg_le_abs _
    nlinarith
  calc Real.exp (-(|Real.log ε| * Real.exp (q : ℝ) + 1) / Real.exp (q : ℝ))
      < Real.exp (Real.log ε) := Real.exp_lt_exp.2 hlt
    _ = ε := Real.exp_log hε

/-- **A rational target for `β·k`.**  There is a rational `T > 0` with `exp(-cT/exp q) < ε`.

`exp(-cT/exp q) < ε` is a strict inequality and `T ↦ exp(-cT/exp q)` is decreasing, so every `T`
above one witness is again a witness; the proof takes `⌈T₀⌉₊` for the witness `T₀` of
`exists_target_of_exp_lt`.

With `T` rational, `β := T / k` with `k : ℕ` is rational, and every weight the DKKMS reduction
builds is a field expression in `β` and cardinalities
(`UniqueGames.DKKMS.TheoremB.RationalWeights`). -/
theorem exists_rat_target_of_exp_lt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (q : ℕ) :
    ∃ T : ℚ, 0 < T ∧ Real.exp (-(c * (T : ℝ)) / Real.exp q) < ε := by
  obtain ⟨T₀, hT₀, hlt⟩ := exists_target_of_exp_lt hc hε q
  refine ⟨(⌈T₀⌉₊ : ℚ), by exact_mod_cast Nat.ceil_pos.2 hT₀, ?_⟩
  have hq : (0 : ℝ) < Real.exp (q : ℝ) := Real.exp_pos _
  have hge : T₀ ≤ (((⌈T₀⌉₊ : ℚ)) : ℝ) := by
    rw [Rat.cast_natCast]; exact Nat.le_ceil _
  refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hlt
  rw [div_le_div_iff_of_pos_right hq]
  nlinarith

/-- The fourth power of the error scale `√β·k^{1/4}` at `β = T/k` is `T²/k`. -/
theorem sqrt_div_mul_rpow_pow_four {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 0 < k) :
    (Real.sqrt (T / k) * (k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = T ^ 2 / k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (k : ℝ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hk0.le]
    norm_num
  have h2 : (Real.sqrt (T / k)) ^ 4 = (T / k) ^ 2 := by
    have : (4 : ℕ) = 2 * 2 := by norm_num
    rw [this, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, h1, h2]
  field_simp

/-- **The error allowance of the event `E₁`** (item 1 of the soundness proof).
`18·√β·k^{1/4}·2^ℓ ≤ δ²/8` follows from `√β·k^{1/4} ≤ δ²/(8·18·2^ℓ)`, which is the shape
`exists_regime` gives. -/
theorem err_le_of_sqrt_le {δ x y : ℝ} {ell : ℕ}
    (h : x * y ≤ δ ^ 2 / (8 * 18 * 2 ^ ell)) :
    18 * x * y * 2 ^ ell ≤ δ ^ 2 / 8 := by
  have h2 : (0 : ℝ) < 2 ^ ell := by positivity
  have hrw : 18 * x * y * 2 ^ ell = 18 * (x * y) * 2 ^ ell := by ring
  rw [hrw]
  calc 18 * (x * y) * 2 ^ ell
      ≤ 18 * (δ ^ 2 / (8 * 18 * 2 ^ ell)) * 2 ^ ell := by nlinarith
    _ = δ ^ 2 / 8 := by field_simp

/-- **The regime `β = T/k`.**  Past a threshold depending on `T`, `θ` and `ℓ`, the choice
`β := T/k` is a probability, is small enough for the covering property (`2^ℓ β ≤ 1/8`), keeps the
error scale `√β·k^{1/4}` below `θ`, leaves room for `ℓ ≤ k`, and satisfies `β·k = T` exactly. -/
theorem exists_regime (T θ : ℝ) (hT : 0 < T) (hθ : 0 < θ) (ell : ℕ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      0 < T / k ∧ T / k ≤ 1 ∧ (2 : ℝ) ^ ell * (T / k) ≤ 1 / 8 ∧
        Real.sqrt (T / k) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ ∧ ell ≤ k ∧ (T / k) * k = T := by
  classical
  refine ⟨max (max (ell + 1) ⌈T⌉₊) (max ⌈8 * 2 ^ ell * T⌉₊ ⌈T ^ 2 / θ ^ 4⌉₊), ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.succ_pos ell) (le_trans (le_max_left _ _) (le_max_left _ _))
  intro k hk
  have hell1 : ell + 1 ≤ k :=
    le_trans (le_max_left (ell + 1) ⌈T⌉₊) (le_trans (le_max_left _ _) hk)
  have hkell : ell ≤ k := by omega
  have hkpos : 0 < k := by omega
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hkT : T ≤ (k : ℝ) := by
    have h1 : (⌈T⌉₊ : ℕ) ≤ k :=
      le_trans (le_max_right (ell + 1) ⌈T⌉₊) (le_trans (le_max_left _ _) hk)
    calc T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      _ ≤ (k : ℝ) := by exact_mod_cast h1
  have hkcov : 8 * 2 ^ ell * T ≤ (k : ℝ) := by
    have h1 : (⌈8 * 2 ^ ell * T⌉₊ : ℕ) ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    calc 8 * 2 ^ ell * T ≤ (⌈8 * 2 ^ ell * T⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast h1
  have hkerr : T ^ 2 / θ ^ 4 ≤ (k : ℝ) := by
    have h1 : (⌈T ^ 2 / θ ^ 4⌉₊ : ℕ) ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
    calc T ^ 2 / θ ^ 4 ≤ (⌈T ^ 2 / θ ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast h1
  refine ⟨by positivity, ?_, ?_, ?_, hkell, by field_simp⟩
  · rw [div_le_one hk0]; exact hkT
  · rw [mul_div_assoc', div_le_iff₀ hk0]
    linarith
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hθ.le ?_
    rw [sqrt_div_mul_rpow_pow_four hT.le hkpos, div_le_iff₀ hk0]
    have h4 : (0 : ℝ) < θ ^ 4 := by positivity
    calc T ^ 2 = T ^ 2 / θ ^ 4 * θ ^ 4 := by field_simp
      _ ≤ (k : ℝ) * θ ^ 4 := by nlinarith
      _ = θ ^ 4 * (k : ℝ) := by ring

end UniqueGames.DKKMS
