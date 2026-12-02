import PCP.BGHSV04.General.TiledDummyFree.Field
import PCP.BGHSV04.Claim85.SeedThreshold

/-!
# The two size conditions of the tiled Main Construct at the enlarged field exponent

The parameter selection `exists_generalBaseTiledMainConstructExpectedRobust_selection` (Theorem 3.1
of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*) uses the field exponent `baseTiledFieldExponent m ε γ`, which is larger
than `blockWindowFieldExponent m ε` by a `γ`-dependent amount. Most of its numeric conditions are
already stated at an arbitrary field exponent `e`: Claim 8.1's `hdim`/`hlambdaBound`/`hcardY`,
Claim 8.5's `hparam`/`hproof_param`, the bundle width, the basis, `hGateCard` and `hFsize`
(`blockExpField_hFsize`). Two use the size hypothesis of Theorem 3.1 and are stated at
`blockWindowFieldExponent m ε` only:

* `blockWindowSize_of_hypothesis` (Claim 8.5's `blockExpSizeConstant m e ≤ u³·2^{blockHeight m n}`);
* `blockExpBsvw_seedFits_of_constant` (the seed set of the Alon–Goldreich–Håstad–Peralta
  small-bias family fits: `4·(N/λ + 1)² < |F|^m`).

This file proves both at `baseTiledFieldExponent m ε γ` (`baseTiledSize_of_hypothesis` and
`baseTiledSeedFits`), from the size hypothesis `n^{1/m} ≥ m^{c·m}/(γδ)⁴` of Theorem 3.1 as stated;
no fifth power of `1/(γδ)` is needed:

* the extra factor `2^{extra·(m-1)}` in the size constant is paid by the factor `1/(γδ)` that the
  fourth power leaves after `u³ ≈ (γδ)³` is used, with `δ < 1/2` covering the ceiling loss
  `⌈1/γ⌉ ≤ 2/γ`;
* the extra `⌈log₂⌈1/γ⌉⌉ ≤ Lc` in the seed bound is paid by splitting off the self-referential
  `⌈log₂ N⌉` at `1/32` (`thirtyTwo_mul_clog_le_self`) rather than at `1/8`
  (`eight_mul_clog_le_self`): the coefficient of `Lc` in the first case of the bias bound is then
  `96 + 17 = 113 ≤ 60·m`, whereas the `1/8` split compares `96 + 17` with `24·m`, which fails at
  `m = 2`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. Claim 8.5's size condition at the enlarged exponent -/

/-- `baseTiledExtraExponent m ε γ · m ≤ baseTiledDensityExponent ε γ + m`: the extra exponent
costs at most `baseTiledDensityExponent ε γ + m` in the `m`-fold size constant. -/
theorem extraExponent_mul_le (m : ℕ) (ε γ : ℝ) :
    baseTiledExtraExponent m ε γ * m ≤ baseTiledDensityExponent ε γ + m := by
  have h : baseTiledDensityExponent ε γ / m * m ≤ baseTiledDensityExponent ε γ :=
    Nat.div_mul_le_self _ _
  have hrw : baseTiledExtraExponent m ε γ * m = baseTiledDensityExponent ε γ / m * m + m := by
    unfold baseTiledExtraExponent
    ring
  omega

/-- Claim 8.5's size constant at the enlarged exponent is at most
`2^{(19 + blockWindowFieldExponent m ε)·m}·2^{baseTiledDensityExponent ε γ}`: a `γ`-free part times
a power of two depending only on `ε` and `γ`. -/
theorem blockExpSizeConstant_baseTiled_le {m : ℕ} (hm : 2 ≤ m) (ε γ : ℝ) :
    blockExpSizeConstant m (baseTiledFieldExponent m ε γ) ≤
      2 ^ ((19 + blockWindowFieldExponent m ε) * m) * 2 ^ baseTiledDensityExponent ε γ := by
  have hbase := blockExpSizeConstant_le_two_pow (m := m)
    (e := baseTiledFieldExponent m ε γ) hm
  have hexp : (18 + baseTiledFieldExponent m ε γ) * m ≤
      (19 + blockWindowFieldExponent m ε) * m + baseTiledDensityExponent ε γ := by
    have hextra := extraExponent_mul_le m ε γ
    have hsplit : (18 + baseTiledFieldExponent m ε γ) * m =
        (18 + blockWindowFieldExponent m ε) * m + baseTiledExtraExponent m ε γ * m := by
      unfold baseTiledFieldExponent
      ring
    have hshape : (19 + blockWindowFieldExponent m ε) * m =
        (18 + blockWindowFieldExponent m ε) * m + m := by ring
    omega
  refine le_trans hbase ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hexp

/-- `sizeExponent_le` with an arbitrary leading constant `b`. -/
theorem sizeExponent_le_of_const {L lam a b m c : ℕ} (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hc : b + 4 + lam + a ≤ c) :
    (b + 4 * L + lam) * m + a ≤ c * (L * m) := by
  have hLm : 2 ≤ L * m := by nlinarith
  have hmLm : m ≤ L * m := Nat.le_mul_of_pos_left m (by omega)
  have h1 : b * m ≤ b * (L * m) := Nat.mul_le_mul_left b hmLm
  have h2 : lam * m ≤ lam * (L * m) := Nat.mul_le_mul_left lam hmLm
  have h3 : a ≤ a * (L * m) := Nat.le_mul_of_pos_right a (by omega)
  have h5 : (b + 4 + lam + a) * (L * m) ≤ c * (L * m) := Nat.mul_le_mul_right _ hc
  calc (b + 4 * L + lam) * m + a
      = b * m + 4 * (L * m) + lam * m + a := by ring
    _ ≤ b * (L * m) + 4 * (L * m) + lam * (L * m) + a * (L * m) := by linarith
    _ = (b + 4 + lam + a) * (L * m) := by ring
    _ ≤ c * (L * m) := h5

/-- `A·2^{(19 + blockWindowFieldExponent m ε)·m} ≤ m^{c·m}` for every `m ≥ 2`, given `A ≤ 2^a` and
`37 + ⌈log₂⌈1/ε⌉⌉ + a ≤ c`.

This is `blockExpSizeConstant_windowExponent_mul_le_pow` with `19 + blockWindowFieldExponent m ε`
in place of `18 + …`; the extra `+1` absorbs the factor `2^m` of `2^{extra·m}`. -/
theorem twoPow_windowExponent_mul_le_pow {c m A a : ℕ} {ε : ℝ} (hm : 2 ≤ m)
    (hAle : A ≤ 2 ^ a) (hc : 37 + Nat.clog 2 ⌈1 / ε⌉₊ + a ≤ c) :
    A * 2 ^ ((19 + blockWindowFieldExponent m ε) * m) ≤ m ^ (c * m) := by
  set L : ℕ := Nat.log 2 m with hLdef
  set lam : ℕ := Nat.clog 2 ⌈1 / ε⌉₊ with hlamdef
  have hL : 1 ≤ L := Nat.log_pos (by norm_num) hm
  have hLm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hK : Nat.clog 2 m ≤ 2 * L := clog_le_two_mul_log hm
  have hexp : blockWindowFieldExponent m ε ≤ 14 + 4 * L + lam := by
    unfold blockWindowFieldExponent
    omega
  have hpow : (2 : ℕ) ^ ((19 + blockWindowFieldExponent m ε) * m) ≤
      2 ^ ((33 + 4 * L + lam) * m) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (by omega))
  have hmul : A * 2 ^ ((19 + blockWindowFieldExponent m ε) * m) ≤
      2 ^ ((33 + 4 * L + lam) * m + a) := by
    calc A * 2 ^ ((19 + blockWindowFieldExponent m ε) * m)
        ≤ 2 ^ a * 2 ^ ((33 + 4 * L + lam) * m) := Nat.mul_le_mul hAle hpow
      _ = 2 ^ ((33 + 4 * L + lam) * m + a) := by rw [← pow_add]; ring_nf
  refine hmul.trans ?_
  calc (2 : ℕ) ^ ((33 + 4 * L + lam) * m + a)
      ≤ 2 ^ (c * (L * m)) :=
        Nat.pow_le_pow_right (by norm_num) (sizeExponent_le_of_const hL hm (by omega))
    _ = (2 ^ L) ^ (c * m) := by rw [← pow_mul]; ring_nf
    _ ≤ m ^ (c * m) := Nat.pow_le_pow_left hLm _

/-- `⌈1/γ⌉ ≤ 2/γ` for `0 < γ < 1/2`. -/
theorem ceil_inv_le_two_div {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (⌈1 / γ⌉₊ : ℝ) ≤ 2 / γ := by
  have h1 : (⌈1 / γ⌉₊ : ℝ) < 1 / γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (1 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ hγ0]; linarith
  have h3 : (2 : ℝ) / γ = 1 / γ + 1 / γ := by ring
  linarith

/-- The natural-number part of `baseTiledSize_of_hypothesis`: Claim 8.5's size constant at the
enlarged exponent is at most the `γ`-free part times `2^{baseTiledDensityBits ε}·2⌈1/γ⌉`. -/
theorem blockExpSizeConstant_baseTiled_le_mul {m : ℕ} (hm : 2 ≤ m) (ε : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockExpSizeConstant m (baseTiledFieldExponent m ε γ) ≤
      2 ^ ((19 + blockWindowFieldExponent m ε) * m) *
        (2 ^ baseTiledDensityBits ε * (2 * ⌈1 / γ⌉₊)) := by
  refine le_trans (blockExpSizeConstant_baseTiled_le hm ε γ) ?_
  refine Nat.mul_le_mul_left _ ?_
  have hsplit : (2 : ℕ) ^ baseTiledDensityExponent ε γ =
      2 ^ baseTiledDensityBits ε * 2 ^ Nat.clog 2 ⌈1 / γ⌉₊ := by
    rw [baseTiledDensityExponent, pow_add]
  rw [hsplit]
  refine Nat.mul_le_mul_left _ ?_
  exact two_pow_clog_le_two_mul (Nat.one_le_ceil_iff.2 (by positivity))

/-- **Claim 8.5's size condition over the enlarged field.** If `(γδ)³ ≤ A·u³` and
`n^{1/m} ≥ m^{c·m}/(γδ)⁴`, then `blockExpSizeConstant m (baseTiledFieldExponent m ε γ) ≤
u³·2^{blockHeight m n}`.

This is `blockWindowSize_of_hypothesis` at `e = baseTiledFieldExponent m ε γ`. The extra
`γ`-dependence of the exponent is paid for by the factor `1/(γδ)` the fourth power leaves after
`u³ ≈ (γδ)³` is used, and `δ < 1/2` covers the ceiling loss `⌈1/γ⌉ ≤ 2/γ`. -/
theorem baseTiledSize_of_hypothesis {c n m A : ℕ} {ε u δ γ : ℝ} (hm : 2 ≤ m) (hA : 0 < A)
    (hc : 40 + baseTiledDensityBits ε + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 A ≤ c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (huA : (γ * δ) ^ 3 ≤ (A : ℝ) * u ^ 3)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4) :
    (blockExpSizeConstant m (baseTiledFieldExponent m ε γ) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hP : (0 : ℝ) < ((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) := by positivity
  have hBt : (0 : ℝ) < ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) := by positivity
  have hH : (0 : ℝ) ≤ ((2 ^ blockHeight m n : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the size constant against `4/γ`
  have h1 : (blockExpSizeConstant m (baseTiledFieldExponent m ε γ) : ℝ) ≤
      ((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
        ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) * (4 / γ) := by
    have hnat := blockExpSizeConstant_baseTiled_le_mul hm ε hγ0
    have hcast : (blockExpSizeConstant m (baseTiledFieldExponent m ε γ) : ℝ) ≤
        ((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
          (((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) * (2 * (⌈1 / γ⌉₊ : ℝ))) := by
      have := (Nat.cast_le (α := ℝ)).2 hnat
      push_cast at this ⊢
      linarith
    have hceil := ceil_inv_le_two_div hγ0 hγ1
    have hstep : ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) * (2 * (⌈1 / γ⌉₊ : ℝ)) ≤
        ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) * (4 / γ) := by
      have h4 : (2 : ℝ) * (⌈1 / γ⌉₊ : ℝ) ≤ 4 / γ := by
        have : (4 : ℝ) / γ = 2 * (2 / γ) := by ring
        linarith [this]
      exact mul_le_mul_of_nonneg_left h4 hBt.le
    nlinarith [hcast, hstep, hP]
  -- the natural-number bound
  have h2 : ((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
      (2 * (A : ℝ) * ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ)) ≤
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
    have hAle : 2 * A * 2 ^ baseTiledDensityBits ε ≤
        2 ^ (1 + Nat.clog 2 A + baseTiledDensityBits ε) := by
      have hAc : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by norm_num) A
      calc 2 * A * 2 ^ baseTiledDensityBits ε
          ≤ 2 * 2 ^ Nat.clog 2 A * 2 ^ baseTiledDensityBits ε := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hAc)
        _ = 2 ^ (1 + Nat.clog 2 A + baseTiledDensityBits ε) := by
            rw [pow_add, pow_add]; ring
    have hnat := twoPow_windowExponent_mul_le_pow (c := c) (m := m)
      (A := 2 * A * 2 ^ baseTiledDensityBits ε)
      (a := 1 + Nat.clog 2 A + baseTiledDensityBits ε) (ε := ε) hm hAle (by omega)
    have hrpow : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) = (m : ℝ) ^ (c * m) :=
      Real.rpow_natCast (m : ℝ) (c * m)
    rw [hrpow]
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this ⊢
    linarith
  have hbudget := pow_le_sizeBudget_of_fourth (c := c) (n := n) (m := m) (by omega) hγ0 hδ0 hsize
  refine le_trans h1 ?_
  have hrw : ((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
      ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ) * (4 / γ) =
      4 * (((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
        ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ)) / γ := by ring
  rw [hrw, div_le_iff₀ hγ0]
  refine le_of_mul_le_mul_left ?_ hAR
  have s1 : 4 * ((A : ℝ) * (((2 ^ ((19 + blockWindowFieldExponent m ε) * m) : ℕ) : ℝ) *
      ((2 ^ baseTiledDensityBits ε : ℕ) : ℝ))) ≤ 2 * Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
    nlinarith [h2]
  have s2 : 2 * Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) ≤
      2 * ((γ * δ) ^ 4 * ((2 ^ blockHeight m n : ℕ) : ℝ)) := by linarith
  have s3 : 2 * ((γ * δ) ^ 4 * ((2 ^ blockHeight m n : ℕ) : ℝ)) ≤
      (γ * δ) ^ 3 * (γ * ((2 ^ blockHeight m n : ℕ) : ℝ)) := by
    have hgd : (0 : ℝ) ≤ (γ * δ) ^ 3 := by positivity
    have hγH : (0 : ℝ) ≤ γ * ((2 ^ blockHeight m n : ℕ) : ℝ) := by positivity
    nlinarith [mul_nonneg (mul_nonneg hgd hγH) (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)]
  have s4 : (γ * δ) ^ 3 * (γ * ((2 ^ blockHeight m n : ℕ) : ℝ)) ≤
      ((A : ℝ) * u ^ 3) * (γ * ((2 ^ blockHeight m n : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_right huA (by positivity)
  nlinarith [s1, s2, s3, s4]

/-! ### 2. The small-bias seed set at the enlarged exponent -/

/-- `32·⌈log₂ N⌉ ≤ N` for `N ≥ 513`. This sharpens `eight_mul_clog_le_self`: the `γ`-dependent
part of the enlarged exponent has to be paid out of the size hypothesis's `4·Lc`, and the `3/4`
split that `8·⌈log₂ N⌉ ≤ N` allows leaves nothing at `m = 2`, while the `15/16` split of this one
leaves `7·Lc`. -/
theorem thirtyTwo_mul_clog_le_self {N : ℕ} (hN : 513 ≤ N) : 32 * Nat.clog 2 N ≤ N := by
  by_cases h : Nat.clog 2 N ≤ 9
  · omega
  · have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
      simpa [Nat.pred_eq_sub_one] using h1
    have h32 : 32 * Nat.clog 2 N ≤ 2 ^ (Nat.clog 2 N - 1) := by
      obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 N = j + 10 := ⟨Nat.clog 2 N - 10, by omega⟩
      rw [hj]
      have hjj : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      have hrw : (2 : ℕ) ^ (j + 10 - 1) = 512 * 2 ^ j := by
        rw [show j + 10 - 1 = j + 9 by omega, pow_add]; ring
      rw [hrw]; omega
    omega

/-- The `m`-uniform arithmetic inequality behind `baseTiledSeedBudget_branchA`. -/
theorem baseTiledBranchA_core {c m e₀ lam bits sc : ℕ} (hm : 2 ≤ m)
    (he₀ : e₀ ≤ 14 + 2 * m + lam) (hc : 38 + lam + bits + sc ≤ c) :
    17 * (m * e₀) + 17 * bits + 169 * m + 32 * sc + 1296 ≤ 15 * (c * (m * m)) := by
  have hmm : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h4 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have h1 : 17 * (m * e₀) ≤ 17 * (m * (14 + 2 * m + lam)) :=
    Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left m he₀)
  have hexpand : 17 * (m * (14 + 2 * m + lam)) = 238 * m + 34 * (m * m) + 17 * (m * lam) := by
    ring
  have h2 : 17 * (m * lam) ≤ 9 * (lam * (m * m)) := by
    have hstep := Nat.mul_le_mul_left (9 * lam) hmm
    nlinarith [hstep]
  have h3 : 407 * m ≤ 204 * (m * m) := by nlinarith
  have h5 : 17 * bits + 32 * sc + 1296 ≤ (5 * bits + 8 * sc + 324) * (m * m) := by
    have hstep := Nat.mul_le_mul_left (5 * bits + 8 * sc + 324) h4
    nlinarith [hstep]
  have h6 : (562 + 9 * lam + 5 * bits + 8 * sc) * (m * m) ≤ 15 * (c * (m * m)) := by
    have hstep : (562 + 9 * lam + 5 * bits + 8 * sc) * (m * m) ≤
        (15 * c) * (m * m) := Nat.mul_le_mul_right _ (by omega)
    nlinarith [hstep]
  have hsum : (562 + 9 * lam + 5 * bits + 8 * sc) * (m * m) =
      34 * (m * m) + 204 * (m * m) + 9 * (lam * (m * m)) +
        (5 * bits + 8 * sc + 324) * (m * m) := by ring
  omega

/-- **The first case of the seed bound at the enlarged exponent.** Under the stated relations
between the exponents, `2·(n1 + 34 + (e + 1)·m + (3 + sc + 3·Lc)) + 7 ≤ N`.

The `γ`-dependent part of the field exponent costs an extra `⌈log₂⌈1/γ⌉⌉ ≤ Lc`, which the fourth
power's `4·Lc` still covers once the self-referential `⌈log₂ N⌉` is split off at `1/32` rather than
`1/8`: the coefficient of `Lc` is `96 + 17 = 113 ≤ 60·m`. -/
theorem baseTiledSeedBudget_branchA {c m H e e₀ n1 Lc Lg sc lam bits N : ℕ}
    (hm : 2 ≤ m) (hN : N = m * (H + e)) (h32 : 32 * n1 ≤ N)
    (hH : c * m + 4 * Lc ≤ H + 8)
    (he₀ : e₀ ≤ 14 + 2 * m + lam)
    (hem : m * e ≤ m * e₀ + bits + Lg + m)
    (hγc : Lg ≤ Lc)
    (hc : 38 + lam + bits + sc ≤ c) :
    2 * (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) + 7 ≤ N := by
  have hcore := baseTiledBranchA_core hm he₀ hc
  have hmul : m * (c * m + 4 * Lc) ≤ m * (H + 8) := Nat.mul_le_mul_left m hH
  have hLc2 : 2 * Lc ≤ m * Lc := Nat.mul_le_mul_right Lc hm
  have hLcm : 113 * Lc ≤ 60 * (m * Lc) := by omega
  have e1 : (e + 1) * m = m * e + m := by ring
  have e2 : m * (c * m + 4 * Lc) = c * (m * m) + 4 * (m * Lc) := by ring
  have e3 : m * (H + 8) = m * H + 8 * m := by ring
  have e4 : N = m * H + m * e := by rw [hN]; ring
  omega

set_option maxHeartbeats 2000000 in
/-- **The small-bias seed set fits inside `F^m` over the enlarged field.** Under the size hypothesis
`n^{1/m} ≥ m^{c·m}/(γδ)⁴` (with `m = d + 1`), `4·(N/λ + 1)² < |F^m|`, where `N` is
`blockExpBsvwFieldBits` and `λ` the bias `blockExpBsvwBias`.

This is `blockExpBsvw_seedFits_of_constant` at `e = baseTiledFieldExponent m ε γ`. The
`γ`-dependent enlargement is absorbed by the fourth power of `1/(γδ)`, with no fifth power needed,
because `⌈log₂⌈1/γ⌉⌉ ≤ ⌈log₂⌈1/(γδ)⌉⌉` and the `32·⌈log₂ N⌉ ≤ N` split leaves `7·Lc` where the
`8·⌈log₂ N⌉ ≤ N` split leaves none. -/
theorem baseTiledSeedFits {c n d : ℕ} {ε α γ δ : ℝ}
    (hd : 1 ≤ d) (hε0 : 0 < ε) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hc : 129 + baseTiledDensityBits ε + blockExpSeedConstant ε α ≤ c)
    (hsize : Real.rpow (n : ℝ) (1 / ((d + 1 : ℕ) : ℝ)) ≥
      Real.rpow ((d + 1 : ℕ) : ℝ) ((c * (d + 1) : ℕ) : ℝ) / (γ * δ) ^ 4) :
    4 * (((blockExpBsvwFieldBits (d + 1) n (baseTiledFieldExponent (d + 1) ε γ) : ℕ) : ℝ) /
        blockExpBsvwBias (d + 1) n (baseTiledFieldExponent (d + 1) ε γ) α
          (generalWindowSamplingParam ε (γ / 2) δ) + 1) ^ 2 <
      ((Fintype.card (Fin (d + 1) →
        blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) ε γ)) : ℕ) : ℝ) := by
  classical
  have hcst : 52 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 (generalWindowSamplingScale ε) +
      Nat.clog 2 ⌈1 / α⌉₊ = blockExpSeedConstant ε α := rfl
  set m : ℕ := d + 1 with hmdef
  set e : ℕ := baseTiledFieldExponent m ε γ with hedef
  set H : ℕ := blockHeight m n with hHdef
  set N : ℕ := blockExpBsvwFieldBits m n e with hNdef
  set u : ℝ := generalWindowSamplingParam ε (γ / 2) δ with hudef
  set n1 : ℕ := Nat.clog 2 N with hn1def
  set Lc : ℕ := Nat.clog 2 ⌈1 / (γ * δ)⌉₊ with hLcdef
  set Lg : ℕ := Nat.clog 2 ⌈1 / γ⌉₊ with hLgdef
  set sc : ℕ := Nat.clog 2 (generalWindowSamplingScale ε) with hscdef
  set lam : ℕ := Nat.clog 2 ⌈1 / ε⌉₊ with hlamdef
  set aq : ℕ := Nat.clog 2 ⌈1 / α⌉₊ with haqdef
  set bits : ℕ := baseTiledDensityBits ε with hbitsdef
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have he : 0 < e := baseTiledFieldExponent_pos _ _ _
  have hu0 : 0 < u := generalWindowSamplingParam_pos hε0 (by linarith) hδ0
  have hNm : N = m * (H + e) := rfl
  have hgd : (0 : ℝ) < γ * δ := by positivity
  have hx : (4 : ℝ) < 1 / (γ * δ) := by rw [lt_div_iff₀ hgd]; nlinarith
  have hLc3 : 3 ≤ Lc := three_le_clog_ceil hx
  have hH : c * m + 4 * Lc ≤ H + 8 := blockHeight_ge_of_fourth hm hγ0 hγ1 hδ0 hδ1 hsize
  have hcm : c * m ≤ H := by omega
  have hcbig : 129 ≤ c := by omega
  have hcN : 4 * c ≤ N := by
    have h1 : m * (c * m) ≤ m * H := Nat.mul_le_mul_left m hcm
    have h2 : m * H ≤ N := by rw [hNm]; exact Nat.mul_le_mul_left m (by omega)
    have hmm : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have h3 : 4 * c ≤ m * (c * m) := by
      have hstep : c * 4 ≤ c * (m * m) := Nat.mul_le_mul_left c hmm
      have hr : m * (c * m) = c * (m * m) := by ring
      omega
    omega
  have h32 : 32 * n1 ≤ N := thirtyTwo_mul_clog_le_self (by omega)
  have hclogm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have he₀ : blockWindowFieldExponent m ε ≤ 14 + 2 * m + lam := by
    rw [hlamdef]
    unfold blockWindowFieldExponent
    omega
  have hem : m * e ≤ m * blockWindowFieldExponent m ε + bits + Lg + m := by
    have hextra := extraExponent_mul_le m ε γ
    have hsplit : m * e = m * blockWindowFieldExponent m ε + baseTiledExtraExponent m ε γ * m := by
      rw [hedef]
      unfold baseTiledFieldExponent
      ring
    have hX : baseTiledDensityExponent ε γ = bits + Lg := rfl
    omega
  have hγc : Lg ≤ Lc := by
    refine Nat.clog_mono_right _ (Nat.ceil_mono ?_)
    exact one_div_le_one_div_of_le hgd (by nlinarith)
  -- the bias is the smaller of the Sampling bias and an `α`-dependent bias; bound `N/λ` by both
  have hNle : (N : ℝ) ≤ (2 : ℝ) ^ n1 := by
    have h : N ≤ 2 ^ n1 := Nat.le_pow_clog (by norm_num) _
    exact_mod_cast h
  have hAle : (N : ℝ) / blockExpSamplingBias m e u ≤
      (2 : ℝ) ^ (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) :=
    fieldBits_div_samplingBias_le hu0 hNle (inv_cube_samplingParam_le hε0 hγ0 hγ1 hδ0 hδ1)
  have hBle : (N : ℝ) ^ 2 / α ≤ (2 : ℝ) ^ (2 * n1 + aq) :=
    fieldBits_sq_div_alpha_le hα hNle (one_div_le_two_pow_clog α)
  have hsplit := blockExpBsvwFieldBits_div_bias_le (m := m) (n := n) (e := e) (α := α) (u := u)
    hm0 he hα hu0
  have hratio : (N : ℝ) / blockExpBsvwBias m n e α u + 1 ≤
      (2 : ℝ) ^ (max (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq) + 2) := by
    have hthree := two_pow_add_two_pow_add_one_le
      (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq)
    linarith
  have hbudget :
      2 * (max (n1 + 34 + (e + 1) * m + (3 + sc + 3 * Lc)) (2 * n1 + aq) + 2) + 3 ≤ N := by
    have hA := baseTiledSeedBudget_branchA (c := c) (m := m) (H := H) (e := e)
      (e₀ := blockWindowFieldExponent m ε) (n1 := n1) (Lc := Lc) (Lg := Lg) (sc := sc)
      (lam := lam) (bits := bits) (N := N) hm hNm h32 hH he₀ hem hγc (by omega)
    have hB := seedBudget_branchB (c := c) (N := N) (n1 := n1) (aq := aq) (by omega) hcN
      (by omega)
    omega
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / blockExpBsvwBias m n e α u := by
    have := blockExpBsvwBias_pos (m := m) (n := n) (e := e) (α := α) (u := u) hm0 he hα hu0
    positivity
  rw [blockExpField_card_pi he]
  exact aghp_carrier_lt hnonneg hratio hbudget

end

end
end PCP.BGHSV04
