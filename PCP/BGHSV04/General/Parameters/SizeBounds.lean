import PCP.BGHSV04.General.Parameters.AlphaAtExponent
import PCP.BGHSV04.MainConstruct.Assembly

/-!
# Theorem 3.1's size hypothesis, discretized for the general-`m` window construction

`exists_generalMainConstructExpectedRobust` receives Theorem 3.1's size hypothesis in the paper's
`Real.rpow` form

`n^{1/m} ≥ m^{c·m} / (γδ)³`,

while the numeric side conditions of the window construction are stated against the block height:
`blockExpSizeConstant m e ≤ u³·2^{blockHeight m n}` (Claim 8.5,
`PCP.BGHSV04.General.Parameters.SamplingCondition`) and
`blockBsvwHeightThreshold m α ≤ blockHeight m n + e` (Claim 8.1,
`PCP.BGHSV04.General.Parameters.Alpha` §3).  This file derives the second form from the first; this
is where the size of the universal constant `c` is determined.

The argument is elementary:

* `n ≤ 2^{m·blockHeight m n}`, since the padded routing network has at least `5(3n+19)` nodes
  (`pow_blockHeight_pow_lt` is the matching upper bound), so
* `n^{1/m} ≤ 2^{blockHeight m n}` (`rpow_le_two_pow_blockHeight`), hence
* `m^{c·m} ≤ (γδ)³·2^{blockHeight m n}` (`pow_le_sizeBudget_of_hypothesis`), and since
  `m^{c·m} ≥ 2^{c·m}` and `(γδ)³ ≤ 1`,
* `c·m ≤ blockHeight m n` (`blockHeight_ge_of_hypothesis`), the form in which Claim 8.1's height
  threshold is used (`blockBsvwHeight_of_hypothesis`, for every `c ≥ 2 + ⌈log₂⌈1/α⌉⌉`).

For Claim 8.5, `blockExpSizeConstant_le_pow` gives `blockExpSizeConstant m e ≤ m^{c·m}` as soon as
`18 + e ≤ c`, because `8868372480·2^m·2^{e(m-1)} ≤ 2^{(18+e)·m} ≤ m^{(18+e)·m}` for `m ≥ 2`.  The
window exponent `e = blockWindowFieldExponent m ε` grows with `m`, so §3b proves an `m`-uniform
version (`blockExpSizeConstant_windowExponent_mul_le_pow`, `blockWindowSize_of_hypothesis`) that
needs only `c ≥ 36 + ⌈log₂⌈1/ε⌉⌉ + ⌈log₂ A⌉`.  All conditions are therefore lower bounds on `c` in
terms of `ε`, `α` and a fixed scale `A`, which is what the outermost `∃ c` of Theorem 3.1 allows.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The block height dominates `n^{1/m}` -/

/-- `n ≤ 2^{m·blockHeight m n}`: the padded routing network has at least `n` nodes, since
`n ≤ 5(3n+19) ≤ 2^{uniformRouteDimension n}` and the block padding only rounds the exponent up. -/
theorem le_two_pow_mul_blockHeight {m : ℕ} (hm : 0 < m) (n : ℕ) :
    n ≤ 2 ^ (m * blockHeight m n) := by
  have hclog : 5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n := Nat.le_pow_clog (by norm_num) _
  have hexp : uniformRouteDimension n ≤ m * blockHeight m n :=
    uniformRouteDimension_le_blockedRouteDimension hm n
  have hmono : (2 : ℕ) ^ uniformRouteDimension n ≤ 2 ^ (m * blockHeight m n) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  omega

/-- **`n^{1/m} ≤ 2^{blockHeight m n}`.**  This converts Theorem 3.1's `Real.rpow` size hypothesis
into the block-height form the construction uses. -/
theorem rpow_le_two_pow_blockHeight {m n : ℕ} (hm : 0 < m) :
    Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤ ((2 ^ blockHeight m n : ℕ) : ℝ) := by
  have hmne : (m : ℕ) ≠ 0 := by omega
  have hnat : (n : ℝ) ≤ (((2 : ℕ) ^ blockHeight m n : ℕ) : ℝ) ^ m := by
    have hnn : n ≤ (2 ^ blockHeight m n) ^ m := by
      rw [← pow_mul, Nat.mul_comm]
      exact le_two_pow_mul_blockHeight hm n
    exact_mod_cast hnn
  have hbase : (0 : ℝ) ≤ (((2 : ℕ) ^ blockHeight m n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hstep : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤
      Real.rpow ((((2 : ℕ) ^ blockHeight m n : ℕ) : ℝ) ^ m) (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) hnat (by positivity)
  have hinv : Real.rpow ((((2 : ℕ) ^ blockHeight m n : ℕ) : ℝ) ^ m) (1 / (m : ℝ)) =
      (((2 : ℕ) ^ blockHeight m n : ℕ) : ℝ) := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast hbase hmne
  rw [hinv] at hstep
  exact hstep

/-! ### 2. The size hypothesis against the block height -/

/-- `2^{c·m} ≤ m^{c·m}` for `2 ≤ m`, in the `Real.rpow` shape the size hypothesis uses. -/
theorem two_pow_le_rpow_mul {c m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ (c * m) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) = (m : ℝ) ^ (c * m) :=
    Real.rpow_natCast (m : ℝ) (c * m)
  rw [hcast]
  exact pow_le_pow_left₀ (by norm_num) hm2 (c * m)

/-- **The size hypothesis against the block height:** `n^{1/m} ≥ m^{c·m}/(γδ)³` with
`γ, δ > 0` implies `m^{c·m} ≤ (γδ)³·2^{blockHeight m n}`. -/
theorem pow_le_sizeBudget_of_hypothesis {c n m : ℕ} (hm : 0 < m) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) ≤ (γ * δ) ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
  have hcube : (0 : ℝ) < (γ * δ) ^ 3 := by positivity
  have hchain : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 ≤
      ((2 ^ blockHeight m n : ℕ) : ℝ) := le_trans hsize (rpow_le_two_pow_blockHeight (n := n) hm)
  rw [div_le_iff₀ hcube] at hchain
  linarith

/-- **`c·m ≤ blockHeight m n`.**  Theorem 3.1's size hypothesis with `0 < γ, δ < 1/2` gives this
lower bound on the block height, because `(γδ)³ ≤ 1` and `m^{c·m} ≥ 2^{c·m}`; it is what discharges
Claim 8.1's `α`-dependent height threshold. -/
theorem blockHeight_ge_of_hypothesis {c n m : ℕ} (hm : 2 ≤ m) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    c * m ≤ blockHeight m n := by
  have hbudget := pow_le_sizeBudget_of_hypothesis (c := c) (n := n) (by omega) hγ0 hδ0 hsize
  have htwo := two_pow_le_rpow_mul (c := c) (m := m) hm
  have hcube : (γ * δ) ^ 3 ≤ 1 :=
    pow_le_one₀ (mul_pos hγ0 hδ0).le (by nlinarith)
  have hHpos : (0 : ℝ) ≤ ((2 ^ blockHeight m n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : (2 : ℝ) ^ (c * m) ≤ ((2 ^ blockHeight m n : ℕ) : ℝ) := by nlinarith
  have hnat : (2 : ℕ) ^ (c * m) ≤ 2 ^ blockHeight m n := by exact_mod_cast hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hnat

/-! ### 3. Claim 8.5's size constant fits inside `m^{c·m}` -/

/-- `blockExpSizeConstant m e ≤ 2^{(18+e)·m}` for `2 ≤ m`: `8868372480 < 2^{34} ≤ 2^{17m}` and
`2^m·2^{e(m-1)} ≤ 2^{m + e·m}`. -/
theorem blockExpSizeConstant_le_two_pow {m e : ℕ} (hm : 2 ≤ m) :
    blockExpSizeConstant m e ≤ 2 ^ ((18 + e) * m) := by
  have hsplit : blockExpSizeConstant m e = 8868372480 * 2 ^ m * 2 ^ (e * (m - 1)) := by
    unfold blockExpSizeConstant
    rw [← pow_mul]
  have hconst : (8868372480 : ℕ) ≤ 2 ^ (17 * m) := by
    have h34 : (8868372480 : ℕ) ≤ 2 ^ 34 := by norm_num
    exact h34.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hprod : 2 ^ m * 2 ^ (e * (m - 1)) ≤ 2 ^ (m + e * m) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by
      have : e * (m - 1) ≤ e * m := Nat.mul_le_mul_left _ (by omega)
      omega)
  calc blockExpSizeConstant m e = 8868372480 * (2 ^ m * 2 ^ (e * (m - 1))) := by
        rw [hsplit]; ring
    _ ≤ 2 ^ (17 * m) * 2 ^ (m + e * m) := Nat.mul_le_mul hconst hprod
    _ = 2 ^ (17 * m + (m + e * m)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((18 + e) * m) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **Claim 8.5's size constant is inside `m^{c·m}` once `18 + e ≤ c`.** -/
theorem blockExpSizeConstant_le_pow {c m e : ℕ} (hm : 2 ≤ m) (hc : 18 + e ≤ c) :
    (blockExpSizeConstant m e : ℝ) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
  have hnat : blockExpSizeConstant m e ≤ 2 ^ (c * m) := by
    refine (blockExpSizeConstant_le_two_pow hm).trans ?_
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc)
  have hcast : (blockExpSizeConstant m e : ℝ) ≤ (2 : ℝ) ^ (c * m) := by exact_mod_cast hnat
  exact hcast.trans (two_pow_le_rpow_mul hm)

/-- **Claim 8.5's size hypothesis for the general-`m` window construction, at `u = γ·δ`:**
`blockExpSizeConstant m e ≤ (γδ)³·2^{blockHeight m n}`, derived from Theorem 3.1's
`n^{1/m} ≥ m^{c·m}/(γδ)³` for every `c ≥ 18 + e`.  This is the form of `hsize` taken by
`exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow`. -/
theorem blockExpSize_of_hypothesis {c n m e : ℕ} (hm : 2 ≤ m) (hc : 18 + e ≤ c) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    (blockExpSizeConstant m e : ℝ) ≤ (γ * δ) ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) :=
  le_trans (blockExpSizeConstant_le_pow hm hc)
    (pow_le_sizeBudget_of_hypothesis (by omega) hγ0 hδ0 hsize)

/-! ### 3b. The window field exponent is itself `m`-dependent

`blockWindowFieldExponent m ε = 14 + 2⌈log₂ m⌉ + ⌈log₂⌈1/ε⌉⌉` grows with `m`, so the hypothesis
`18 + e ≤ c` of `blockExpSizeConstant_le_pow` cannot be met by Theorem 3.1's outermost `c`.  The
fix is to keep `m^{c·m} = 2^{c·m·log₂ m}` rather than discarding the `log₂ m`: the exponent to beat
is `O((1 + ⌈log₂ m⌉)·m)`, and `⌈log₂ m⌉ ≤ 2·⌊log₂ m⌋` for `m ≥ 2`, so a bound on `c` in terms of
`ε` alone suffices. -/

/-- `⌈log₂ m⌉ ≤ 2·⌊log₂ m⌋` for `m ≥ 2`. -/
theorem clog_le_two_mul_log {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 m ≤ 2 * Nat.log 2 m := by
  have hlog : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) hm
  have hclog : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) m).le
  omega

/-- The exponent inequality `(32 + 4L + λ)·m + a ≤ c·(L·m)` for `L ≥ 1`, `m ≥ 2` and
`c ≥ 36 + λ + a`, used in `blockExpSizeConstant_windowExponent_mul_le_pow`. -/
theorem sizeExponent_le {L lam a m c : ℕ} (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hc : 36 + lam + a ≤ c) :
    (32 + 4 * L + lam) * m + a ≤ c * (L * m) := by
  have hLm : 2 ≤ L * m := by nlinarith
  have h1 : 32 * m ≤ 32 * (L * m) := by nlinarith
  have h2 : lam * m ≤ lam * (L * m) := by nlinarith
  have h3 : a ≤ a * (L * m) := by nlinarith
  have h5 : (36 + lam + a) * (L * m) ≤ c * (L * m) := Nat.mul_le_mul_right _ hc
  calc (32 + 4 * L + lam) * m + a
      = 32 * m + 4 * (L * m) + lam * m + a := by ring
    _ ≤ 32 * (L * m) + 4 * (L * m) + lam * (L * m) + a * (L * m) := by linarith
    _ = (36 + lam + a) * (L * m) := by ring
    _ ≤ c * (L * m) := h5

/-- **Claim 8.5's size constant at the window field exponent, uniformly in `m`.**

`A · blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤ m^{c·m}` for `m ≥ 2` and every
`c ≥ 36 + ⌈log₂⌈1/ε⌉⌉ + ⌈log₂ A⌉`.  The bound on `c` mentions only `ε` and the scale `A`, not the
ambient dimension, so it can be met by Theorem 3.1's outermost `c`. -/
theorem blockExpSizeConstant_windowExponent_mul_le_pow {c m A : ℕ} {ε : ℝ} (hm : 2 ≤ m)
    (hc : 36 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 A ≤ c) :
    A * blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤ m ^ (c * m) := by
  set L : ℕ := Nat.log 2 m with hLdef
  set lam : ℕ := Nat.clog 2 ⌈1 / ε⌉₊ with hlamdef
  set a : ℕ := Nat.clog 2 A with hadef
  have hL : 1 ≤ L := Nat.log_pos (by norm_num) hm
  have hLm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hK : Nat.clog 2 m ≤ 2 * L := clog_le_two_mul_log hm
  have hA : A ≤ 2 ^ a := Nat.le_pow_clog (by norm_num) A
  have hexp : blockWindowFieldExponent m ε ≤ 14 + 4 * L + lam := by
    unfold blockWindowFieldExponent
    omega
  have hsize : blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤
      2 ^ ((32 + 4 * L + lam) * m) := by
    have hstep : blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤
        2 ^ ((18 + blockWindowFieldExponent m ε) * m) := blockExpSizeConstant_le_two_pow hm
    exact hstep.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right m (by omega)))
  have hmul : A * blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤
      2 ^ ((32 + 4 * L + lam) * m + a) := by
    calc A * blockExpSizeConstant m (blockWindowFieldExponent m ε)
        ≤ 2 ^ a * 2 ^ ((32 + 4 * L + lam) * m) := Nat.mul_le_mul hA hsize
      _ = 2 ^ ((32 + 4 * L + lam) * m + a) := by rw [← pow_add]; ring_nf
  refine hmul.trans ?_
  calc (2 : ℕ) ^ ((32 + 4 * L + lam) * m + a)
      ≤ 2 ^ (c * (L * m)) := Nat.pow_le_pow_right (by norm_num) (sizeExponent_le hL hm hc)
    _ = (2 ^ L) ^ (c * m) := by rw [← pow_mul]; ring_nf
    _ ≤ m ^ (c * m) := Nat.pow_le_pow_left hLm _

/-- **Claim 8.5's size hypothesis over the window field, at a rescaled sampling parameter.**

If `(γδ)³ ≤ A·u³` and `c ≥ 36 + ⌈log₂⌈1/ε⌉⌉ + ⌈log₂ A⌉`, Theorem 3.1's size hypothesis gives
`blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤ u³·2^{blockHeight m n}`.  The window
construction runs at `samplingDelta = u/2` with `u ≤ γ·δ` and `u` also bounded by an
`ε`-dependent constant (`hsdε`), so `(γδ)³` has to be replaced by `u³`; the fixed scale `A` is the
loss, and `c` absorbs it through `⌈log₂ A⌉`. -/
theorem blockWindowSize_of_hypothesis {c n m A : ℕ} {ε u δ γ : ℝ} (hm : 2 ≤ m) (hA : 0 < A)
    (hc : 36 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 A ≤ c)
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (huA : (γ * δ) ^ 3 ≤ (A : ℝ) * u ^ 3)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    (blockExpSizeConstant m (blockWindowFieldExponent m ε) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hHpos : (0 : ℝ) ≤ ((2 ^ blockHeight m n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnat : (A : ℝ) * (blockExpSizeConstant m (blockWindowFieldExponent m ε) : ℝ) ≤
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) := by
    have hn2 : A * blockExpSizeConstant m (blockWindowFieldExponent m ε) ≤ m ^ (c * m) :=
      blockExpSizeConstant_windowExponent_mul_le_pow hm hc
    have hrpow : Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) = (m : ℝ) ^ (c * m) :=
      Real.rpow_natCast (m : ℝ) (c * m)
    rw [hrpow]
    exact_mod_cast hn2
  have hbudget := pow_le_sizeBudget_of_hypothesis (c := c) (n := n) (by omega) hγ0 hδ0 hsize
  have hcombine : (A : ℝ) * (blockExpSizeConstant m (blockWindowFieldExponent m ε) : ℝ) ≤
      (γ * δ) ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) := le_trans hnat hbudget
  have hscale : (γ * δ) ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) ≤
      (A : ℝ) * (u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right huA hHpos]
  have hfinal : (A : ℝ) * (blockExpSizeConstant m (blockWindowFieldExponent m ε) : ℝ) ≤
      (A : ℝ) * (u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) := le_trans hcombine hscale
  exact le_of_mul_le_mul_left hfinal hAR

/-! ### 4. Claim 8.1's height threshold -/

/-- `⌈m/α⌉ ≤ m·⌈1/α⌉`: the ambient dimension factors out of the ceiling. -/
theorem ceil_div_le_mul_ceil_inv (m : ℕ) (α : ℝ) :
    ⌈(m : ℝ) / α⌉₊ ≤ m * ⌈1 / α⌉₊ := by
  refine Nat.ceil_le.2 ?_
  have hstep : (m : ℝ) * (1 / α) ≤ (m : ℝ) * (⌈1 / α⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m)
  push_cast
  calc (m : ℝ) / α = (m : ℝ) * (1 / α) := by ring
    _ ≤ (m : ℝ) * (⌈1 / α⌉₊ : ℝ) := hstep

/-- `⌈log₂ (a·b)⌉ ≤ ⌈log₂ a⌉ + ⌈log₂ b⌉`. -/
theorem clog_mul_le {a b : ℕ} :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)

/-- **`blockBsvwHeightThreshold m α ≤ c·m` for every `c ≥ 2 + ⌈log₂⌈1/α⌉⌉`.**

The point is that the bound on `c` depends only on `α`, **not** on the ambient dimension `m`: the
threshold is `2·⌈log₂⌈m/α⌉⌉ ≤ 2·(⌈log₂ m⌉ + ⌈log₂⌈1/α⌉⌉) ≤ 2m + 2·⌈log₂⌈1/α⌉⌉`, and `m ≥ 2` turns
the second summand into one more factor of `m`.  This is what makes Claim 8.1's `α`-dependent size
condition dischargeable from Theorem 3.1's `∃ c`, whose `c` is chosen before `m`. -/
theorem blockBsvwHeightThreshold_le_mul {m c : ℕ} {α : ℝ} (hm : 2 ≤ m)
    (hc : 2 + Nat.clog 2 ⌈1 / α⌉₊ ≤ c) :
    blockBsvwHeightThreshold m α ≤ c * m := by
  set K : ℕ := Nat.clog 2 ⌈1 / α⌉₊ with hK
  have hmono : Nat.clog 2 ⌈(m : ℝ) / α⌉₊ ≤ Nat.clog 2 (m * ⌈1 / α⌉₊) :=
    Nat.clog_mono_right _ (ceil_div_le_mul_ceil_inv m α)
  have hsub : Nat.clog 2 (m * ⌈1 / α⌉₊) ≤ Nat.clog 2 m + K := clog_mul_le
  have hclogm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : 2 * (m + K) ≤ (2 + K) * m := by nlinarith
  have h1 : (2 + K) * m ≤ c * m := Nat.mul_le_mul_right m hc
  calc blockBsvwHeightThreshold m α = 2 * Nat.clog 2 ⌈(m : ℝ) / α⌉₊ := rfl
    _ ≤ 2 * (m + K) := by omega
    _ ≤ (2 + K) * m := h2
    _ ≤ c * m := h1

/-- **Claim 8.1's ambient-dimension size condition, discharged from Theorem 3.1's own hypothesis.**

The two conditions `PCP.BGHSV04.General.Parameters.Alpha` §3 keeps separate are reconciled here: the
`α`-dependent one follows from the `(γδ)`-dependent one once the universal constant `c` is taken
larger than `2 + ⌈log₂⌈1/α⌉⌉`.  That bound involves only `α`, so it is legitimate for the `c` of
Theorem 3.1, which is quantified outermost. -/
theorem blockBsvwHeight_of_hypothesis {c n m e : ℕ} {α : ℝ} (hm : 2 ≤ m)
    (hc : 2 + Nat.clog 2 ⌈1 / α⌉₊ ≤ c) {δ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3) :
    blockBsvwHeightThreshold m α ≤ blockHeight m n + e := by
  have hheight := blockHeight_ge_of_hypothesis (c := c) (n := n) hm hγ0 hγ1 hδ0 hδ1 hsize
  have hthr := blockBsvwHeightThreshold_le_mul hm hc
  omega

end

end
end PCP.BGHSV04
