import PCP.BGHSV04.General.Window.QueryClause
import PCP.BGHSV04.General.DummyFree.RepBound
import PCP.BGHSV04.General.DummyFree.BalancedUniform
import PCP.BGHSV04.General.Parameters.SizeBounds
import PCP.BGHSV04.General.Parameters.WindowChoices
import PCP.BGHSV04.Claim85.SeedThreshold
import PCP.BGHSV04.General.Window.BundleWidth
import PCP.BGHSV04.General.Parameters.EnlargedSize
import PCP.BGHSV04.Transform.BoundedWalkLength

/-!
# The parameter selection of the general-`m` Main Construct

This file proves `exists_generalMainConstructExpectedRobust_selection`, the verifier of Theorem 3.1
(Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) at general ambient
dimension `m ≥ 2` before error reduction, which `exists_generalMainConstructExpectedRobust`
restates.  It instantiates
`exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL`, the verifier whose
local view has no dummy positions, and proves the numeric side conditions: the width, `rep` and
the walk length of Lemma 2.11 are bounded by powers of the base `generalMainConstructQueryBase`
(§§1–4), and the seed space of the Alon–Goldreich–Håstad–Peralta (AGHP) small-bias sample space
fits in `F^m` under the fourth-power size hypothesis (§5).

The verifier without dummy positions is used throughout:
`PCP.BGHSV04.General.Window.QuadraticDelta` shows that the verifier with the dummy-padded
weighting of §8.3 cannot reach `δ ≤ γ/c`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The query count without the outer weighting -/

/-- The analogue of `generalWindowPackagedQueryCount_eq_balancedBinary` without the outer
`(inputRepeat, proofRepeat)` weighting: the balanced binary query count is
`generalWindowPackagedQueryCount` at width `L · (bundleBits + eccBlockLength bundleBits)`.  The
weighted identity has the extra factor `inputRepeat + proofRepeat`
(`binaryQueryCount_weighted_eq`). -/
theorem generalWindowPackagedQueryCount_eq_baseBalancedBinary
    (m n rep fieldExp L bundleBits : ℕ) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    binaryQueryCount bundleBits
        (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountRep rep F
            (Fintype.card (Fin (blockHeight m n) → ZMod 2))) L) =
      generalWindowPackagedQueryCount m n rep fieldExp
        (L * (bundleBits + eccBlockLength bundleBits)) := by
  rw [card_binaryNameBlock,
    generalWindowPackagedQueryCount_eq_carrier m n rep fieldExp _ F hF]
  simp only [binaryQueryCount, balancedQueryCount]
  ring

/-! ### 2. The repetition bound at the halved soundness error

`generalWindowBaseBalancedThreshold_ge_of_halved` uses the unbalanced threshold at `γ/2`, so the
width bound is `384·|F|/(γ/2)` and the resulting bound on `rep` has `⌈2/γ⌉` rather than `⌈1/γ⌉`.
This doubles the absolute constant of `rep_le_blockExp_queryBound`, which
`eight_add_rep_le_pow_base_of_const` accommodates at the same exponent because `4^9 = 262144`. -/

/-- `⌈2/γ⌉ ≤ 2·⌈1/γ⌉`. -/
theorem ceil_two_div_le {γ : ℝ} (hγ0 : 0 < γ) : ⌈1 / (γ / 2)⌉₊ ≤ 2 * ⌈1 / γ⌉₊ := by
  refine Nat.ceil_le.2 ?_
  have hceil : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hrw : 1 / (γ / 2) = 2 * (1 / γ) := by field_simp
  push_cast
  rw [hrw]
  linarith

/-- **`8 + rep` as a power of the base, at an arbitrary absolute constant.**

`eight_add_rep_le_pow_base` with the constant `84480` replaced by any `A` with `A + 8 ≤ 4^9`: if
`2^e ≤ B^k` and `rep ≤ A·2^{em}·2^m·⌈1/γ⌉`, then `8 + rep ≤ B^{10 + m + km}`.  The selection below
uses `A = 168960`. -/
theorem eight_add_rep_le_pow_base_of_const {rep e m n k A : ℕ} {γ δ : ℝ} (hm : 2 ≤ m) (hγ0 : 0 < γ)
    (hA : A + 8 ≤ 4 ^ 9)
    (hfield : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hrep : rep ≤ A * (2 ^ (e * m) * 2 ^ m) * ⌈1 / γ⌉₊) :
    8 + rep ≤ generalMainConstructQueryBase m n γ δ ^ (10 + m + k * m) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB4 : 4 ≤ B := four_le_generalMainConstructQueryBase hm n γ δ
  have hem : (2 : ℕ) ^ (e * m) ≤ B ^ (k * m) := pow_mul_le_pow_base hfield
  have h2m : (2 : ℕ) ^ m ≤ B ^ m := Nat.pow_le_pow_left (by omega) m
  have hγB : ⌈1 / γ⌉₊ ≤ B := ceil_inv_le_generalMainConstructQueryBase m n γ δ
  have hγ1 : 1 ≤ ⌈1 / γ⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hconst : A + 8 ≤ B ^ 9 :=
    le_trans hA (Nat.pow_le_pow_left hB4 9)
  have hpos : 1 ≤ 2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have hassoc : A * (2 ^ (e * m) * 2 ^ m) * ⌈1 / γ⌉₊ =
      A * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) := by ring
  have hstep : 8 + rep ≤ (A + 8) * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) := by
    have hexp : (A + 8) * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) =
        A * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) + 8 * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) := by ring
    omega
  refine le_trans hstep ?_
  have hfinal : (A + 8) * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) ≤
      B ^ 9 * (B ^ (k * m) * B ^ m * B) :=
    Nat.mul_le_mul hconst (Nat.mul_le_mul (Nat.mul_le_mul hem h2m) hγB)
  refine le_trans hfinal (le_of_eq ?_)
  have hpow : B ^ 9 * (B ^ (k * m) * B ^ m * B) = B ^ (9 + (k * m + m + 1)) := by ring
  rw [hpow]
  congr 1
  omega

/-! ### 3. The width is a fixed power of the base -/

/-- At `2 ≤ m` and `γ, δ < 1/2` the base is at least `10`: both ceilings are `≥ 3`. -/
theorem ten_le_generalMainConstructQueryBase {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    10 ≤ generalMainConstructQueryBase m n γ δ := by
  have hγ : 2 < ⌈1 / γ⌉₊ := Nat.lt_ceil.2 (by push_cast; rw [lt_div_iff₀ hγ0]; linarith)
  have hδ : 2 < ⌈1 / δ⌉₊ := Nat.lt_ceil.2 (by push_cast; rw [lt_div_iff₀ hδ0]; linarith)
  simp only [generalMainConstructQueryBase]
  omega

/-- `(u + (m - 1)) / m ≤ u` for `m > 0`. -/
theorem add_pred_div_le {u m : ℕ} (hm : 0 < m) : (u + (m - 1)) / m ≤ u := by
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 ?_)
  have h1 : u ≤ u * m := Nat.le_mul_of_pos_right u hm
  have h2 : Nat.succ u * m = u * m + m := by
    simp only [Nat.succ_eq_add_one]
    ring
  omega

/-- The block height is at most the routing-network dimension `uniformRouteDimension n`: dividing
by `m ≥ 1` does not increase it. -/
theorem blockHeight_le_uniformRouteDimension {m : ℕ} (hm : 0 < m) (n : ℕ) :
    blockHeight m n ≤ uniformRouteDimension n :=
  add_pred_div_le hm

/-- **`blockHeight m n ≤ log₂ n + 8`.**  The padded routing network has `5(3n + 19) ≤ 128·n`
nodes. -/
theorem blockHeight_le_log_add_eight {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    blockHeight m n ≤ Nat.log 2 n + 8 := by
  refine le_trans (blockHeight_le_uniformRouteDimension hm n) ?_
  rw [uniformRouteDimension, Nat.clog_le_iff_le_pow (by norm_num)]
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 : (2 : ℕ) ^ (Nat.log 2 n + 8) = 128 * 2 ^ (Nat.log 2 n + 1) := by ring
  omega

/-- **The block height is at most the base `generalMainConstructQueryBase m n γ δ`.** -/
theorem blockHeight_le_generalMainConstructQueryBase {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    blockHeight m n ≤ generalMainConstructQueryBase m n γ δ := by
  have hbh := blockHeight_le_log_add_eight (m := m) (by omega) hn
  have hγ : 2 < ⌈1 / γ⌉₊ := Nat.lt_ceil.2 (by push_cast; rw [lt_div_iff₀ hγ0]; linarith)
  have hδ : 2 < ⌈1 / δ⌉₊ := Nat.lt_ceil.2 (by push_cast; rw [lt_div_iff₀ hδ0]; linarith)
  simp only [generalMainConstructQueryBase]
  omega

/-- **The arity-balancing width is a power of the base.**
`L = ⌈4/(γδ)⌉ ≤ 4·⌈1/γ⌉·⌈1/δ⌉ ≤ B³`. -/
theorem balancedArityWidth_le_pow_base {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ⌈4 / (γ * δ)⌉₊ ≤ generalMainConstructQueryBase m n γ δ ^ 3 := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hγc : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hδc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hstep : ⌈4 / (γ * δ)⌉₊ ≤ 4 * (⌈1 / γ⌉₊ * ⌈1 / δ⌉₊) := by
    refine Nat.ceil_le.2 ?_
    have hrw : 4 / (γ * δ) = 4 * ((1 / γ) * (1 / δ)) := by field_simp
    push_cast
    rw [hrw]
    have hγ0' : (0 : ℝ) < 1 / γ := by positivity
    have hδ0' : (0 : ℝ) < 1 / δ := by positivity
    nlinarith
  have hγB : ⌈1 / γ⌉₊ ≤ B := ceil_inv_le_generalMainConstructQueryBase m n γ δ
  have hδB : ⌈1 / δ⌉₊ ≤ B := ceil_inv_delta_le_generalMainConstructQueryBase m n γ δ
  have hfinal : 4 * (⌈1 / γ⌉₊ * ⌈1 / δ⌉₊) ≤ B * (B * B) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul hγB hδB)
  have hpow : B ^ 3 = B * (B * B) := by ring
  omega

/-- **The §8.2 bundle width is a power of the base.**

`blockExpBundleBits m n e = (blockHeight m n + e)·(5·(m·blockHeight m n)·(2m + 3))`, and each
factor is at most a fixed power of the base once `2^e` is (`e ≤ 2^e`). -/
theorem blockExpBundleBits_le_pow_base {m n e k : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hk : 1 ≤ k)
    {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hfield : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k) :
    blockExpBundleBits m n e ≤ generalMainConstructQueryBase m n γ δ ^ (k + 6) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hbh : blockHeight m n ≤ B :=
    blockHeight_le_generalMainConstructQueryBase hm hn hγ0 hγ1 hδ0 hδ1
  have hmB : m ≤ B := dim_le_generalMainConstructQueryBase m n γ δ
  have heB : e ≤ B ^ k := le_trans Nat.lt_two_pow_self.le hfield
  have hBk : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  have hBpow : B ≤ B ^ k := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ k := Nat.pow_le_pow_right (by omega) hk
  have hBB : B ^ k * 2 ≤ B ^ k * B := Nat.mul_le_mul_left _ (by omega)
  have hsum : blockHeight m n + e ≤ B ^ k * B := by omega
  have h2m : 2 * m + 3 ≤ B * B := by nlinarith [hmB, hB10]
  have hmid : 5 * (m * blockHeight m n) * (2 * m + 3) ≤ B * (B * B) * (B * B) := by
    refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hmB hbh)) h2m
  have hprod : blockExpBundleBits m n e ≤ (B ^ k * B) * (B * (B * B) * (B * B)) :=
    Nat.mul_le_mul hsum hmid
  refine le_trans hprod (le_of_eq ?_)
  have : (B ^ k * B) * (B * (B * B) * (B * B)) = B ^ k * B ^ 6 := by ring
  rw [this, ← pow_add]

/-- **The width of the verifier without dummy positions is a power of the base.**

`width = L·(bundleBits + eccBlockLength bundleBits)` with `L = ⌈4/(γδ)⌉` and
`bundleBits = blockExpBundleBits m n e`; the constant expansion `E` of Spielman's code family
contributes the absolute exponent `kE`. -/
theorem generalWindowBaseWidth_le_pow_base {m n e k kE : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hk : 1 ≤ k)
    {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hE : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤ 4 ^ kE)
    (hfield : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k) :
    ⌈4 / (γ * δ)⌉₊ *
        (blockExpBundleBits m n e + eccBlockLength (blockExpBundleBits m n e)) ≤
      generalMainConstructQueryBase m n γ δ ^ (3 + (kE + (k + 6))) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  set a := blockExpBundleBits m n e with ha
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hL : ⌈4 / (γ * δ)⌉₊ ≤ B ^ 3 := balancedArityWidth_le_pow_base hm hγ0 hγ1 hδ0 hδ1
  have hbits : a ≤ B ^ (k + 6) := blockExpBundleBits_le_pow_base hm hn hk hγ0 hγ1 hδ0 hδ1 hfield
  have hecc : eccBlockLength a ≤ _root_.Codes.Spielman.spielmanECCFamily.expansion * a :=
    _root_.Codes.Spielman.spielmanECCFamily.output_length_le a
  have hEB : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤ B ^ kE :=
    le_pow_generalMainConstructQueryBase hm n γ δ hE
  have hsum : a + eccBlockLength a ≤ (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) * a := by
    nlinarith [hecc]
  have hstep : a + eccBlockLength a ≤ B ^ kE * B ^ (k + 6) :=
    le_trans hsum (Nat.mul_le_mul hEB hbits)
  refine le_trans (Nat.mul_le_mul hL hstep) (le_of_eq ?_)
  rw [← pow_add, ← pow_add]

/-! ### 4. The Lemma 2.11 walk length at the Main Construct's parameters

`goldreichWalkLengthBound_le_pow_base` assumes `⌈1/(1-s)⌉ ≤ B`, which the Main Construct's
`s = 1 - (1 - γ/3)²·δ` does not satisfy: `⌈1/((1-γ/3)²δ)⌉` is `Θ(⌈1/δ⌉)`, and the base is a sum
containing `⌈1/δ⌉`, so only `2⌈1/δ⌉ ≤ B²` is available.  The walk exponent is therefore `9`, not
`5`; it is absolute either way. -/

/-- `⌈1/((1 - γ/3)²·δ)⌉ ≤ B²`: the expected robustness is at least `(25/36)·δ`. -/
theorem ceil_inv_expectedRobustness_le {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ⌈1 / ((1 - γ / 3) ^ 2 * δ)⌉₊ ≤ generalMainConstructQueryBase m n γ δ ^ 2 := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hδB : ⌈1 / δ⌉₊ ≤ B := ceil_inv_delta_le_generalMainConstructQueryBase m n γ δ
  have hδc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (5 / 6 : ℝ) < 1 - γ / 3 := by linarith
  have hsq : (25 / 36 : ℝ) ≤ (1 - γ / 3) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) hpos.le 2
    norm_num at h
    linarith
  have hρ : (25 / 36 : ℝ) * δ ≤ (1 - γ / 3) ^ 2 * δ := mul_le_mul_of_nonneg_right hsq hδ0.le
  have hρ0 : (0 : ℝ) < (1 - γ / 3) ^ 2 * δ := lt_of_lt_of_le (by linarith) hρ
  have hstep : ⌈1 / ((1 - γ / 3) ^ 2 * δ)⌉₊ ≤ 2 * ⌈1 / δ⌉₊ := by
    refine Nat.ceil_le.2 ?_
    have hle : 1 / ((1 - γ / 3) ^ 2 * δ) ≤ 1 / ((25 / 36 : ℝ) * δ) := by
      refine one_div_le_one_div_of_le (by nlinarith) hρ
    have hrw : 1 / ((25 / 36 : ℝ) * δ) = (36 / 25 : ℝ) * (1 / δ) := by field_simp
    push_cast
    nlinarith [hδc, hle, hrw.le, hrw.ge]
  have hfinal : 2 * ⌈1 / δ⌉₊ ≤ B * B := Nat.mul_le_mul (by omega) hδB
  have hpow : B ^ 2 = B * B := by ring
  omega

/-- `⌈3/(γ·(1 - γ/3)²·δ)⌉ ≤ B³`. -/
theorem ceil_inv_slack_le {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ⌈1 / (γ * ((1 - γ / 3) ^ 2 * δ) / 3)⌉₊ ≤ generalMainConstructQueryBase m n γ δ ^ 3 := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hγB : ⌈1 / γ⌉₊ ≤ B := ceil_inv_le_generalMainConstructQueryBase m n γ δ
  have hδB : ⌈1 / δ⌉₊ ≤ B := ceil_inv_delta_le_generalMainConstructQueryBase m n γ δ
  have hγc : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hδc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hγ1' : (1 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ hγ0]; linarith
  have hδ1' : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hstep : ⌈1 / (γ * ((1 - γ / 3) ^ 2 * δ) / 3)⌉₊ ≤ 6 * (⌈1 / γ⌉₊ * ⌈1 / δ⌉₊) := by
    refine Nat.ceil_le.2 ?_
    have hrw : 1 / (γ * ((1 - γ / 3) ^ 2 * δ) / 3) =
        3 / ((1 - γ / 3) ^ 2) * ((1 / γ) * (1 / δ)) := by
      have hne : (1 - γ / 3) ≠ 0 := by intro h; nlinarith
      field_simp
    have hcoef : 3 / ((1 - γ / 3) ^ 2) ≤ (6 : ℝ) := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hprodpos : (0 : ℝ) ≤ (1 / γ) * (1 / δ) := by positivity
    push_cast
    calc 1 / (γ * ((1 - γ / 3) ^ 2 * δ) / 3)
        = 3 / ((1 - γ / 3) ^ 2) * ((1 / γ) * (1 / δ)) := hrw
      _ ≤ 6 * ((1 / γ) * (1 / δ)) := by nlinarith
      _ ≤ 6 * ((⌈1 / γ⌉₊ : ℝ) * (⌈1 / δ⌉₊ : ℝ)) := by nlinarith
  have hfinal : 6 * (⌈1 / γ⌉₊ * ⌈1 / δ⌉₊) ≤ B * (B * B) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul hγB hδB)
  have hpow : B ^ 3 = B * (B * B) := by ring
  omega

/-- `2ab + 2ad² + 1 ≤ B⁹` when `4 ≤ B`, `a ≤ B`, `b ≤ B²` and `d ≤ B³`: the walk-length bound of
`goldreichWalkLengthBound_le` at the ceilings available here. -/
theorem walkShape_le_pow_nine {a b d B : ℕ} (hB : 4 ≤ B) (ha : a ≤ B) (hb : b ≤ B ^ 2)
    (hd : d ≤ B ^ 3) : 2 * a * b + 2 * a * d ^ 2 + 1 ≤ B ^ 9 := by
  have hB1 : 1 ≤ B := by omega
  have h1 : 2 * a * b ≤ 2 * B * B ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb
  have h2 : 2 * a * d ^ 2 ≤ 2 * B * (B ^ 3) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) (Nat.pow_le_pow_left hd 2)
  have hp7 : 2 * B * (B ^ 3) ^ 2 = 2 * B ^ 7 := by ring
  have hp3 : 2 * B * B ^ 2 = 2 * B ^ 3 := by ring
  have hpow : B ^ 9 = B ^ 7 * B ^ 2 := by ring
  have hB2 : (4 : ℕ) ≤ B ^ 2 := by nlinarith [hB]
  have h3 : (4 : ℕ) * B ^ 7 ≤ B ^ 7 * B ^ 2 := by
    calc (4 : ℕ) * B ^ 7 = B ^ 7 * 4 := by ring
      _ ≤ B ^ 7 * B ^ 2 := Nat.mul_le_mul_left _ hB2
  have h4 : (2 : ℕ) * B ^ 3 ≤ B ^ 7 := by
    have : B ^ 3 * 2 ≤ B ^ 3 * B ^ 4 := Nat.mul_le_mul_left _ (by nlinarith [hB])
    have heq : B ^ 3 * B ^ 4 = B ^ 7 := by ring
    omega
  have h5 : (1 : ℕ) ≤ B ^ 7 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The walk length is a power of the base**, with exponent `9` (forced by the Main
Construct's `s`). -/
theorem goldreichWalkLengthBound_le_pow_nine {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3) ≤
      generalMainConstructQueryBase m n γ δ ^ 9 := by
  have hpos : (5 / 6 : ℝ) < 1 - γ / 3 := by linarith
  have hsq : (25 / 36 : ℝ) ≤ (1 - γ / 3) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) hpos.le 2
    norm_num at h
    linarith
  have hρ0 : (0 : ℝ) < (1 - γ / 3) ^ 2 * δ :=
    lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right hsq hδ0.le)
  have hs1 : 1 - (1 - γ / 3) ^ 2 * δ < 1 := by linarith
  have hg : (0 : ℝ) < γ * ((1 - γ / 3) ^ 2 * δ) / 3 := by positivity
  have hsub : (1 : ℝ) - (1 - (1 - γ / 3) ^ 2 * δ) = (1 - γ / 3) ^ 2 * δ := by ring
  refine le_trans (goldreichWalkLengthBound_le hs1 hγ0 hg) ?_
  refine walkShape_le_pow_nine (four_le_generalMainConstructQueryBase hm n γ δ)
    (ceil_inv_le_generalMainConstructQueryBase m n γ δ) ?_
    (ceil_inv_slack_le hm hγ0 hγ1 hδ0 hδ1)
  rw [hsub]
  exact ceil_inv_expectedRobustness_le hm hγ0 hγ1 hδ0 hδ1

/-- **The query bound at the constant `A` of `rep` and the walk exponent `9`.**  If `A + 8 ≤ 4^9`,
`16 + 2k + (kw + 4) ≤ c`, `2^{fieldExp} ≤ B^k`, `rep ≤ A·2^{fieldExp·m}·2^m·⌈1/γ⌉`,
`width ≤ B^{kw}` and `walk ≤ B⁹`, then
`(8 + rep)·2^{fieldExp}·(width·walk) ≤ generalMainConstructQueryConstant c m n γ δ`. -/
theorem generalWindowPackaging_le_queryConstant_base {c m n rep fieldExp width walk k kw A : ℕ}
    {γ δ : ℝ} (hm : 2 ≤ m) (hγ0 : 0 < γ) (hA : A + 8 ≤ 4 ^ 9) (hc : 16 + 2 * k + (kw + 4) ≤ c)
    (hfield : 2 ^ fieldExp ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hrep : rep ≤ A * (2 ^ (fieldExp * m) * 2 ^ m) * ⌈1 / γ⌉₊)
    (hwidth : width ≤ generalMainConstructQueryBase m n γ δ ^ kw)
    (hwalk : walk ≤ generalMainConstructQueryBase m n γ δ ^ 9) :
    (8 + rep) * 2 ^ fieldExp * (width * walk) ≤ generalMainConstructQueryConstant c m n γ δ := by
  refine generalWindowPackaging_le_queryConstant hm
    (eight_add_rep_le_pow_base_of_const hm hγ0 hA hfield hrep) hfield hwidth hwalk ?_
  have hbudget := queryClause_exponent_budget (k := k) (kw := kw + 4) hm hc
  omega

/-- **The random-string type `GeneralTestRandom` is nonempty** as soon as there is at least one
layer.

The witness is a canonical line, the zero edge and identity fibers, a zero-propagation line, and
the zero first-axis base. -/
theorem nonempty_generalTestRandom {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] [Nonempty Y] {l n h : ℕ} (pivot : Y → Fin (n + 1)) (hl : 0 < l) :
    Nonempty (GeneralTestRandom F Y l n h pivot) := by
  classical
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  let algebraic : AlgebraicTestRandom F Y l n h pivot :=
    { lowLine := Classical.choice hline
      edgeFiber := fun _ => 0
      zeroLine := Classical.choice hzero
      identityFiber := fun _ => 0 }
  let zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) := ⟨fun _ => 0, by simp⟩
  exact ⟨(algebraic, zeroBase)⟩

/-- The Main Construct's expected robustness is positive. -/
theorem expectedRobustness_pos {γ δ : ℝ} (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) :
    (0 : ℝ) < (1 - γ / 3) ^ 2 * δ := by
  have hpos : (5 / 6 : ℝ) < 1 - γ / 3 := by linarith
  have hsq : (25 / 36 : ℝ) ≤ (1 - γ / 3) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) hpos.le 2
    norm_num at h
    linarith
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right hsq hδ0.le)

/-- The Main Construct's expected robustness is at most `1`. -/
theorem expectedRobustness_le_one {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ1 : δ < 1 / 2) : (1 - γ / 3) ^ 2 * δ ≤ 1 := by
  have h1 : (1 - γ / 3) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-! ### 5. The AGHP seed threshold, and why the size hypothesis needs a fourth power

`exists_threshold_blockExpBsvwSeedFits` gives a bit-length threshold `N₀` obtained from an
`isLittleO` statement (`exists_threshold_aghpSeedFits`), so it has no explicit bound.  The
parameter selection needs `N₀ ≤ blockExpBsvwFieldBits m n e = m·(blockHeight m n + e)`, and gets
it from the explicit version `blockExpBsvw_seedFits_of_constant`
(module `PCP.BGHSV04.Claim85.SeedThreshold`).

**The third power does not suffice.**  The condition required by
`exists_blockExpBsvw_canonicalLineSampler` is explicit,

`4·(N/λ + 1)² < |F|^m = 2^N`  with  `N = m·(blockHeight m n + e)`,

and at ambient dimension `m = 2`, the smallest allowed, its two sides balance exactly under
`n^{1/m} ≥ m^{c·m}/(γδ)³`.  Writing `L = log₂(1/(γδ))`:

* `2^{blockHeight 2 n} ≥ 2^{2c}/(γδ)³`, so `N ≥ 4c + 6L + 2e`;
* `λ ≤ blockExpSamplingBias 2 e u = u³/(8868372480·(2·2^e)²)` with `u = γδ/2`, so
  `log₂(1/λ) ≥ 33 + 2(e+1) + 3(L+1)` and `log₂(4·(N/λ)²) ≥ 2 + 2·log₂ N + 66 + 4e + 6L + 10`.

The `6L` cancels, and the condition reduces to `4c > 78 + 2e + 2·log₂ N` with `N ≈ 6L`.  For every
fixed `c` this fails once `L > 2^{(4c - 78 - 2e)/2}/6`: at `c = 200`, `e = 20`, `α = 10⁻³`,
`γ = 2/5` it fails from `δ ≈ 2^{-10¹⁰²}` on, and holds below.  So the statement with `∃ c, ∀ γ δ`
is false at the third power.

At the fourth power, `2^{blockHeight 2 n} ≥ 2^{2c}/(γδ)⁴` gives `N ≥ 4c + 8L + 2e`, the balance
becomes `4c + 2L > 78 + 2e + 2·log₂ N`, and the surplus `2L` exceeds `2·log₂(8L)`.  At `m ≥ 3`
even the third power has room (`3m·L ≥ 9L` against `6L`); only `m = 2` is critical, and `2 ≤ m`
is assumed throughout (see the module docstring of `PCP.BGHSV04.MainConstruct.Assembly`).

This is why `exists_generalMainConstructExpectedRobust`, `exists_generalMainConstructCarrier` and
`exists_generalMainConstruct` assume `(γ·δ)^4`.  The fourth-power hypothesis implies the
third-power one (`size_hypothesis_of_fourth`), which is the form the other size conditions use. -/

/-- The size hypothesis at the fourth power implies the one at the third: `γδ < 1`. -/
theorem size_hypothesis_of_fourth {c n m : ℕ} {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsize : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4) :
    Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 := by
  have hgd : 0 < γ * δ := by positivity
  have hgd1 : γ * δ < 1 := by nlinarith
  have h43 : (γ * δ) ^ 4 ≤ (γ * δ) ^ 3 := by nlinarith [pow_pos hgd 3]
  refine le_trans (div_le_div_of_nonneg_left ?_ (by positivity) h43) hsize
  exact Real.rpow_nonneg (Nat.cast_nonneg m) _

/-- **For a universal constant above a threshold independent of `γ` and `δ`, the AGHP seed space
of Lemma B.1 fits inside `F^m`** at the bias `blockExpBsvwBias`, for every instance satisfying
Theorem 3.1's size hypothesis at the fourth power: `4·(N/λ + 1)² < |F^{d+1}|` with
`N = blockExpBsvwFieldBits`.

The threshold is `blockExpSeedConstant ε α`, and the bound is `blockExpBsvw_seedFits_of_constant`,
which has the explicit `2q + 3` in place of the non-explicit `N₀` of
`exists_threshold_aghpSeedFits`; see the section header for the arithmetic and for why the third
power does not suffice. -/
theorem exists_seedThreshold_blockExpBsvw {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) :
    ∃ cseed : ℕ, ∀ (c n d : ℕ) (γ δ : ℝ), 0 < n → 1 ≤ d → cseed ≤ c →
      0 < γ → γ < 1 / 2 → 0 < δ → δ < 1 / 2 →
      Real.rpow (n : ℝ) (1 / ((d + 1 : ℕ) : ℝ)) ≥
          Real.rpow ((d + 1 : ℕ) : ℝ) ((c * (d + 1) : ℕ) : ℝ) / (γ * δ) ^ 4 →
      4 * (((blockExpBsvwFieldBits (d + 1) n (blockWindowFieldExponent (d + 1) ε) : ℕ) : ℝ) /
          blockExpBsvwBias (d + 1) n (blockWindowFieldExponent (d + 1) ε) α
            (generalWindowSamplingParam ε (γ / 2) δ) + 1) ^ 2 <
        ((Fintype.card (Fin (d + 1) →
          blockExpField (d + 1) n (blockWindowFieldExponent (d + 1) ε)) : ℕ) : ℝ) := by
  refine ⟨blockExpSeedConstant ε α, ?_⟩
  intro c n d γ δ _hn hd hcseed hγ0 hγ1 hδ0 hδ1 hsize
  exact blockExpBsvw_seedFits_of_constant hd hε0 hα hγ0 hγ1 hδ0 hδ1 hcseed hsize

/-! ### 6. The selection -/

set_option maxHeartbeats 4000000 in
/-- **The parameter selection of `exists_generalMainConstructExpectedRobust`.**

There is `c > 0` such that, for `n > 0`, `m ≥ 2`, `0 < δ, γ < 1/2`, `n^{1/m} ≥ m^{cm}/(γδ)⁴` and
`δ ≤ γ/c`, Circuit Value has a PCPP verifier with base soundness `s < 1`, nonempty local accepting
sets, expected robustness `(1 - γ/3)²·δ` and query count
`generalWindowPackagedQueryCount m n rep fieldExp width`, where
`(8 + rep)·2^{fieldExp}·(width·t) ≤ generalMainConstructQueryConstant c m n γ δ` for the walk
length `t = goldreichWalkLengthBound s γ (γ·(1 - γ/3)²·δ/3)`.

The verifier is `exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL` at

* `ε = bsvwEpsilon α`, `F = blockWindowMainConstructField m n ε`,
  `fieldExp = blockWindowFieldExponent m ε`;
* `samplingDelta = generalWindowSamplingParam ε (γ/2) δ / 2`, at the halved `γ` because
  `generalWindowBaseBalancedThreshold_ge_of_halved` pays the `1/L` loss of arity balancing out of
  the slack from halving `γ`;
* `bundleBits = blockExpBundleBits m n fieldExp`, `L = ⌈4/(γδ)⌉`,
  `width = L·(bundleBits + eccBlockLength bundleBits)`;
* `rep` from `exists_rep_blockWindowMainConstructField_generalWindowBase_atConstant_bounded`;
* `s = 1 - (1 - γ/3)²·δ`.

The universal constant is a sum of five requirements, none depending on `m` (`c` is chosen before
`m`). -/
theorem exists_generalMainConstructExpectedRobust_selection :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen rep fieldExp width : ℕ) (Rand : Type) (_ : Fintype Rand)
              (_ : Nonempty Rand) (s : ℝ),
            0 < width ∧ 0 ≤ s ∧ s < 1 ∧
            (8 + rep) * 2 ^ fieldExp *
                (width * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
              generalMainConstructQueryConstant c m n γ δ ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalWindowPackagedQueryCount m n rep fieldExp width) Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {w : Fin (generalWindowPackagedQueryCount m n rep fieldExp width) →
                    Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL
  have hε0 : 0 < bsvwEpsilon α := bsvwEpsilon_pos hα
  have hε100 : bsvwEpsilon α ≤ 1 / 100 := bsvwEpsilon_le_hundredth α
  have hεα : bsvwEpsilon α / 2 ^ 28 ≤ α := by
    have h := bsvwEpsilon_le_alpha_scaled α
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 28)]
    linarith
  obtain ⟨cseed, hseed⟩ := exists_seedThreshold_blockExpBsvw hα hε0
  refine ⟨(16 + 2 * (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1)) +
        ((3 + ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) +
          (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1) + 6))) + 4)) +
      4 * generalWindowBaseMainConstructConstant (bsvwEpsilon α) +
      (36 + Nat.clog 2 ⌈1 / bsvwEpsilon α⌉₊ +
        Nat.clog 2 (8 * generalWindowSamplingScale (bsvwEpsilon α))) +
      (2 + Nat.clog 2 ⌈1 / α⌉₊) + cseed + 1, by omega, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize4 hδγ
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hsize := size_hypothesis_of_fourth hγ0 hγ1 hδ0 hδ1 hsize4
  have hγh0 : (0 : ℝ) < γ / 2 := by linarith
  have hγh1 : γ / 2 < 1 / 2 := by linarith
  have he : 0 < blockWindowFieldExponent (d + 1) (bsvwEpsilon α) :=
    blockWindowFieldExponent_pos _ _
  have hu0 : 0 < generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ :=
    generalWindowSamplingParam_pos hε0 hγh0 hδ0
  have hu : generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ≤ γ / 2 * δ :=
    generalWindowSamplingParam_le_mul _ _ _
  have hu1 : generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ≤ 1 := by nlinarith
  -- the size condition of Claim 8.5
  have huA : (γ * δ) ^ 3 ≤
      ((8 * generalWindowSamplingScale (bsvwEpsilon α) : ℕ) : ℝ) *
        generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ^ 3 := by
    have hscale := generalWindowSamplingParam_scale (ε := bsvwEpsilon α) hε0 hγh0 hγh1 hδ0 hδ1
    have hsplit : (γ * δ) ^ 3 = 8 * (γ / 2 * δ) ^ 3 := by ring
    push_cast
    nlinarith [hscale]
  have hsizeB : (blockExpSizeConstant (d + 1)
        (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) : ℝ) ≤
      generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ^ 3 *
        ((2 ^ blockHeight (d + 1) n : ℕ) : ℝ) :=
    blockWindowSize_of_hypothesis hm (Nat.mul_pos (by norm_num)
      (generalWindowSamplingScale_pos _)) (by omega) hγ0 hδ0 huA hsize
  have hheight : blockBsvwHeightThreshold (d + 1) α ≤
      blockHeight (d + 1) n + blockWindowFieldExponent (d + 1) (bsvwEpsilon α) :=
    blockBsvwHeight_of_hypothesis hm (by omega) hγ0 hγ1 hδ0 hδ1 hsize
  -- the AGHP small-bias family
  have hfits := hseed _ n d γ δ hn hd1 (by omega) hγ0 hγ1 hδ0 hδ1 hsize4
  obtain ⟨Y, hYfin, hYne, direction, pivot, hdirY, _hpivot, hsmall, hcardY0⟩ :=
    exists_blockExpBsvw_canonicalLineSampler (k := d) (n := n)
      (e := blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) (α := α)
      (u := generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ) he hα hu0 hfits
  have hcardY := blockExpBsvw_cardY_le hcardY0 hfits
  -- the repetition count, at the halved soundness error
  have hbb : 0 < blockExpBundleBits (d + 1) n
      (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) :=
    blockExpBundleBits_pos (Nat.succ_pos d) he n
  have hKpos : 0 < generalWindowBaseMainConstructConstant (bsvwEpsilon α) :=
    generalWindowBaseMainConstructConstant_pos hε0
  have hδγ' : δ ≤ γ / 2 / (2 * (generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℝ)) := by
    have hKR : (0 : ℝ) < (generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℝ) := by
      exact_mod_cast hKpos
    refine le_trans hδγ ?_
    rw [div_div, div_le_div_iff_of_pos_left hγ0 (by positivity) (by positivity)]
    have hcast : (4 : ℝ) * (generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℝ) ≤
        ((4 * generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℕ) : ℝ) := by
      push_cast; linarith
    have hle : ((4 * generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℕ) : ℝ) ≤
        ((16 + 2 * (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1)) +
            ((3 + ((1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) +
              (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1) + 6))) + 4)) +
          4 * generalWindowBaseMainConstructConstant (bsvwEpsilon α) +
          (36 + Nat.clog 2 ⌈1 / bsvwEpsilon α⌉₊ +
            Nat.clog 2 (8 * generalWindowSamplingScale (bsvwEpsilon α))) +
          (2 + Nat.clog 2 ⌈1 / α⌉₊) + cseed + 1 : ℕ) := by
      exact_mod_cast Nat.le_of_lt (by omega)
    linarith
  obtain ⟨rep, hrep, hwidthbd, hthr⟩ :=
    exists_rep_blockWindowMainConstructField_generalWindowBase_atConstant_bounded
      (d := d) (N := n) (bundleBits := blockExpBundleBits (d + 1) n
        (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))
      (ε := bsvwEpsilon α) (u := generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ)
      (δ := δ) (γ := γ / 2)
      hn hbb hsizeB hγh0 hγh1 hδ0 (by linarith) hε0 hε100 hu0 hu
      (generalWindowSamplingParam_hsdeps _ _ _) hδγ'
  -- the balanced threshold at the arity width `L = ⌈4/(γδ)⌉`
  have hL : 0 < ⌈4 / (γ * δ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hthrBal : (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep
        (generalSamplingSlotUpper n d
          (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α))
          (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2))
        (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
        (blockExpBundleBits (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α))) n d
        ⌈4 / (γ * δ)⌉₊ (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) (bsvwEpsilon α)
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2) δ := by
    rw [card_binaryNameBlock]
    exact generalWindowBaseBalancedThreshold_ge_of_halved _ _ _ _ _ _ _ _ hγ0 hγ1 hδ0 le_rfl hthr
  -- the verifier
  obtain ⟨V, hVsound, hVlocal⟩ :=
    hVall ⌈4 / (γ * δ)⌉₊ hL rep hrep
      (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) Y n
      (blockHeight (d + 1) n + blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) d
      (blockExpBundleBits (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))
      (blockExpBsvwBias (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) α
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ))
      (bsvwEpsilon α) (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2) δ
      ((1 - γ / 3) ^ 2 * δ) (blockExpFieldBasis he (d + 1) n)
      (four_le_blockExp_fieldBits
        (le_trans (by norm_num) (fourteen_le_blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))
        (d + 1) n)
      (blockHeight_le_blockExp_fieldBits (d + 1) n _)
      (constantGateType_card_le_blockWindowMainConstructField_card (d + 1) n (bsvwEpsilon α))
      direction hdirY
      (le_of_eq (blockWindow_generalWindow_hcardEq (d + 1) n (bsvwEpsilon α)))
      (blockWindow_generalWindow_hcardEq (d + 1) n (bsvwEpsilon α)) hn
      (by
        have h := blockExpBsvw_dimension_of_height (m := d + 1) (n := n) he hα hheight
        push_cast at h
        exact h)
      (blockExpBsvwBias_nonneg (Nat.succ_pos d) he hα hu0) hsmall
      (by
        have h := blockExpBsvwBias_le_claim81 (m := d + 1) (n := n) he α
          (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ)
        push_cast at h
        exact h)
      hcardY hε0 hε100 hεα
      (blockWindowMainConstructField_hFsize (Nat.succ_pos d) n hε0)
      (two_le_two_pow_of_pos hbb) hbb (by positivity)
      (generalWindowSamplingParam_le_one hγh0 hγh1 hδ1)
      (generalWindowSamplingParam_lt_delta hγh1 hδ0) (by linarith)
      (blockExpField_samplingParam_atBsvw (Nat.succ_pos d) he hn hu0 hsizeB)
      (blockExpField_proofParam_atBsvw (Nat.succ_pos d) he hu0 hu1 hsizeB)
      (generalWindowSamplingParam_htau hε0 hγh0 hγh1 hδ0) hthrBal
  -- the `n`-free bound on `rep`
  have hline := blockExpField_lineDensity_of_size (d := d) (N := n)
    (e := blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) he hn hsizeB
  have hμ1 : 1 ≤ (n : ℝ) /
      (Fintype.card (blockExpField (d + 1) n
        (blockWindowFieldExponent (d + 1) (bsvwEpsilon α))) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling (by positivity)
      (by linarith [generalWindowSamplingParam_le_one (ε := bsvwEpsilon α) hγh0 hγh1 hδ1])
      (by positivity) hline
  have hrep2 := rep_le_blockExp_queryBound (rep := rep) (h := 2 ^ blockHeight (d + 1) n)
    (N := n) (n := d) (e := blockWindowFieldExponent (d + 1) (bsvwEpsilon α))
    (samplingDelta := generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2) (γ := γ / 2)
    he hγh0 (by positivity) hn hμ1 hwidthbd
  have hrepbd : rep ≤ 168960 *
      (2 ^ (blockWindowFieldExponent (d + 1) (bsvwEpsilon α) * (d + 1)) * 2 ^ (d + 1)) *
      ⌈1 / γ⌉₊ := by
    have h2 := Nat.mul_le_mul_left
      (84480 * (2 ^ (blockWindowFieldExponent (d + 1) (bsvwEpsilon α) * (d + 1)) * 2 ^ (d + 1)))
      (ceil_two_div_le hγ0)
    have h3 : 84480 *
        (2 ^ (blockWindowFieldExponent (d + 1) (bsvwEpsilon α) * (d + 1)) * 2 ^ (d + 1)) *
        (2 * ⌈1 / γ⌉₊) = 168960 *
        (2 ^ (blockWindowFieldExponent (d + 1) (bsvwEpsilon α) * (d + 1)) * 2 ^ (d + 1)) *
        ⌈1 / γ⌉₊ := by ring
    omega
  -- the absolute exponents
  have hk₀ : ⌈1 / bsvwEpsilon α⌉₊ + 2 ≤ 4 ^ (⌈1 / bsvwEpsilon α⌉₊ + 2) :=
    (Nat.lt_pow_self (by norm_num)).le
  have hE : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤
      4 ^ (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) :=
    (Nat.lt_pow_self (by norm_num)).le
  have hfield : 2 ^ blockWindowFieldExponent (d + 1) (bsvwEpsilon α) ≤
      generalMainConstructQueryBase (d + 1) n γ δ ^ (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1)) :=
    pow_blockWindowFieldExponent_le_pow_base hm (by omega) n hε0 γ δ hk₀
  have hwidth := generalWindowBaseWidth_le_pow_base (m := d + 1) (n := n)
    (e := blockWindowFieldExponent (d + 1) (bsvwEpsilon α))
    (k := 20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1))
    (kE := 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) hm hn (by omega) hγ0 hγ1 hδ0 hδ1 hE hfield
  -- the query count
  have hFcard : Fintype.card (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) =
      2 ^ (blockHeight (d + 1) n + blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) :=
    blockWindowMainConstructField_card (d + 1) n (bsvwEpsilon α)
  have hQ := generalWindowPackagedQueryCount_eq_baseBalancedBinary (d + 1) n rep
    (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) ⌈4 / (γ * δ)⌉₊
    (blockExpBundleBits (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))
    (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) hFcard
  have hρ0 : (0 : ℝ) < (1 - γ / 3) ^ 2 * δ := expectedRobustness_pos hγ1 hδ0
  have hρ1 : (1 - γ / 3) ^ 2 * δ ≤ 1 := expectedRobustness_le_one hγ0 hγ1 hδ1
  refine ⟨binaryProofLength
      (blockExpBundleBits (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))
      (bundledProofLength (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) (d + 1)),
    rep, blockWindowFieldExponent (d + 1) (bsvwEpsilon α),
    ⌈4 / (γ * δ)⌉₊ *
      (blockExpBundleBits (d + 1) n (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)) +
        eccBlockLength (blockExpBundleBits (d + 1) n
          (blockWindowFieldExponent (d + 1) (bsvwEpsilon α)))),
    GeneralTestRandom (blockWindowMainConstructField (d + 1) n (bsvwEpsilon α)) Y
      (5 * blockedRouteDimension (d + 1) n) d
      (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
      (nonzeroDirectionPivot direction hdirY),
    inferInstance,
    nonempty_generalTestRandom _ (by
      have := blockHeight_pos (Nat.succ_pos d) n
      have : 0 < blockedRouteDimension (d + 1) n := Nat.mul_pos (Nat.succ_pos d) (by assumption)
      omega),
    1 - (1 - γ / 3) ^ 2 * δ,
    Nat.mul_pos hL (by omega), by linarith, by linarith, ?_, ?_⟩
  · exact generalWindowPackaging_le_queryConstant_base (A := 168960) hm hγ0 (by norm_num)
      (by omega) hfield hrepbd hwidth
      (goldreichWalkLengthBound_le_pow_nine hm hγ0 hγ1 hδ0 hδ1)
  · rw [← hQ]
    exact ⟨V, hVlocal, hVsound⟩

end

end
end PCP.BGHSV04
