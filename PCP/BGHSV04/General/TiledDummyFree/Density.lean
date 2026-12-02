import PCP.BGHSV04.General.TiledDummyFree.Threshold
import PCP.BGHSV04.General.Parameters.SizeBounds
import PCP.BGHSV04.Binary.SpielmanFactor

/-!
# The input-density condition for the tiled dummy-free verifier

`bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness` has one side condition that
neither the universal constant of `PCP.BGHSV04.General.TiledDummyFree.Constant` nor Theorem 3.1's
hypothesis `δ ≤ γ/c₀` (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*)
provides: the input density condition

`12 ≤ Cr/(24·slotUpper) · (γ/4) · factor · κ`,  `κ ∈ {(ε/2^29)/8, 1/32}`,

where `Cr = baseGeneralProofCardDen h F = 7|F| + |H|` is the number of proof-side query slots and
`slotUpper = generalSamplingSlotUpper inputN n F samplingDelta` is the upper end of the sampling
window for the number of input locations on a line. Without the §8.3 weighting the condition is one
factor of `γ` weaker than for the weighted verifier (`O(γ·ε)` instead of `O(γ²·ε)`, see
`PCP.BGHSV04.General.Window.QuadraticDelta`), but it remains.

## The condition as a ratio

Rearranged, it reads `Cr/slotUpper ≥ 1152/(γ·factor·κ)` (`tiledDensity_of_ratio`), and it is used
at `γ/2`, i.e. as `Cr/slotUpper ≥ 2304/(γ·factor·κ)`. Over the field with
`|F| = 2^{blockHeight m inputN + fieldExp}` the ratio is bounded on both sides in terms of
`fieldExp·m`:

* `slotUpper ≤ 2·inputN/|F|^{m-1}` and `|F|^m ≥ 15·inputN·2^{fieldExp·m}`, so
  `Cr/slotUpper ≥ 2^{fieldExp·m}` (`baseTiled_cardRatio_ge`);
* `Cr/slotUpper < 1600·2^{(fieldExp+1)·m}` when `inputN ≥ 2` (`baseTiled_cardRatio_lt`).

So the density condition is a condition on `fieldExp·m`. `baseTiledDensity_forces_fieldExp` gives
the negative half: at a field exponent independent of `γ` it fails for all small enough `γ`. In
particular it fails over `blockWindowMainConstructField m n ε`, whose exponent does not depend on
`γ`.

## Sufficient field exponent

The condition holds once
`fieldExp·m ≥ baseTiledDensityExponent ε γ = 44 + ⌈log₂⌈1/ε⌉⌉ + ⌈log₂⌈1/fLB⌉⌉ + ⌈log₂⌈1/γ⌉⌉`,
where `fLB = spielmanRobustFactorLowerBound` (`baseTiled_hdensityAlg`, `baseTiled_hdensityArm`).
The parameter selection achieves this by adding `⌈baseTiledDensityExponent ε γ / m⌉` to the field
exponent `blockWindowFieldExponent`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The density condition is a ratio condition -/

/-- **The density condition as a ratio.**  For positive `s`, `γ`, `factor`, `κ`,
`Cr/s ≥ 1152/(γ·factor·κ)` implies `12 ≤ Cr/(24·s)·(γ/4)·factor·κ`. It is applied at `γ/2`, i.e.
with target `2304/(γ·factor·κ)`, because the `1/L` loss of balanced repetition is paid from the
slack of halving `γ`. -/
theorem tiledDensity_of_ratio {Cr s γ factor κ : ℝ}
    (hs : 0 < s) (hγ0 : 0 < γ) (hfactor : 0 < factor) (hκ : 0 < κ)
    (hratio : 1152 / (γ * factor * κ) ≤ Cr / s) :
    12 ≤ Cr / (24 * s) * (γ / 4) * factor * κ := by
  have hden : (0 : ℝ) < γ * factor * κ := by positivity
  rw [div_le_iff₀ hden] at hratio
  have hrw : Cr / (24 * s) * (γ / 4) * factor * κ = (Cr / s) * (γ * factor * κ) / 96 := by
    field_simp
    ring
  rw [hrw]
  linarith

/-! ### 2. The ratio over the block field -/

/-- `5·(3n + 19) ≤ 2^{m·blockHeight m n}`: the block-padded height accommodates the route's
node count. -/
theorem five_mul_le_two_pow_mul_blockHeight {m : ℕ} (hm : 0 < m) (n : ℕ) :
    5 * (3 * n + 19) ≤ 2 ^ (m * blockHeight m n) := by
  have hclog : 5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n := Nat.le_pow_clog (by norm_num) _
  have hexp : uniformRouteDimension n ≤ m * blockHeight m n :=
    uniformRouteDimension_le_blockedRouteDimension hm n
  have hmono : (2 : ℕ) ^ uniformRouteDimension n ≤ 2 ^ (m * blockHeight m n) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  omega

/-- The upper end of the sampling window is at most twice the line density
`μ = inputN/|F|^n`. -/
theorem generalSamplingSlotUpper_le_two_mul (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ0 : 0 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) := by
  have hfloor : ((⌊(1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)⌋₊ : ℕ) :
      ℝ) ≤ (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :=
    Nat.floor_le (by positivity)
  have hcoef : (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) := by nlinarith
  simpa only [generalSamplingSlotUpper] using le_trans hfloor hcoef

/-- `7·|F| ≤ Cr`, since the proof-side slot count is `7|F| + |H|`. -/
theorem seven_mul_card_le_baseGeneralProofCardDen (h : ℕ) (F : Type) [Field F] [Fintype F] :
    7 * (Fintype.card F : ℝ) ≤ baseGeneralProofCardDen h F := by
  have hnat : 7 * Fintype.card F ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
    rw [bundledPhysicalGeneralQueryCount_eq]
    omega
  have := (Nat.cast_le (α := ℝ)).2 hnat
  simpa only [baseGeneralProofCardDen] using by push_cast at this ⊢; linarith

/-- If `|F| = 2^{blockHeight m inputN + fieldExp}` then
`|F|^m = 2^{fieldExp·m} · 2^{m·blockHeight m inputN}`. -/
theorem card_pow_split {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp)) :
    (Fintype.card F : ℝ) ^ (n + 1) =
      ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) *
        ((2 ^ ((n + 1) * blockHeight (n + 1) inputN) : ℕ) : ℝ) := by
  have hnat : Fintype.card F ^ (n + 1) =
      2 ^ (fieldExp * (n + 1)) * 2 ^ ((n + 1) * blockHeight (n + 1) inputN) := by
    rw [hF, ← pow_mul, ← pow_add]
    congr 1
    ring
  exact_mod_cast congrArg (Nat.cast (R := ℝ)) hnat

/-- `2^{fieldExp·m} ≤ 7·|F|/(2·μ)` with `μ = inputN/|F|^n`, because
`2^{m·blockHeight m inputN} ≥ 15·inputN`. -/
theorem baseTiled_ratio_arith {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp)) (hN : 0 < inputN) :
    ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) ≤
      7 * (Fintype.card F : ℝ) / (2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) := by
  have hQ : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hNR : (0 : ℝ) < (inputN : ℝ) := by exact_mod_cast hN
  have hsplit := card_pow_split (n := n) (inputN := inputN) (fieldExp := fieldExp) F hF
  have hnodes : (15 : ℝ) * (inputN : ℝ) ≤
      ((2 ^ ((n + 1) * blockHeight (n + 1) inputN) : ℕ) : ℝ) := by
    have h := five_mul_le_two_pow_mul_blockHeight (m := n + 1) (Nat.succ_pos n) inputN
    have h3 := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h3 ⊢
    linarith
  have hpow0 : (0 : ℝ) < ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) := by positivity
  have hrw : 7 * (Fintype.card F : ℝ) / (2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) =
      7 * (Fintype.card F : ℝ) ^ (n + 1) / (2 * (inputN : ℝ)) := by
    rw [pow_succ]
    field_simp
  rw [hrw, hsplit, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hnodes hpow0.le, hNR, hpow0]

/-- **The lower bound on the density ratio.**  If `|F| = 2^{blockHeight m inputN + fieldExp}`,
`0 < samplingDelta ≤ 1` and the line density is at least `1`, then
`Cr/slotUpper ≥ 2^{fieldExp·m}`. -/
theorem baseTiled_cardRatio_ge {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hN : 0 < inputN)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) ≤
      baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
  have hQ : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hNR : (0 : ℝ) < (inputN : ℝ) := by exact_mod_cast hN
  have hslotpos : 0 < generalSamplingSlotUpper inputN n F samplingDelta :=
    generalSamplingSlotUpper_pos inputN n F hsd0.le hμ
  have hS : (0 : ℝ) < ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    exact_mod_cast hslotpos
  have hSle := generalSamplingSlotUpper_le_two_mul inputN n F hsd0 hsd1 (by positivity)
  have hCr := seven_mul_card_le_baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F
  have hstep : 7 * (Fintype.card F : ℝ) / (2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) ≤
      baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) hS hSle) ?_
    gcongr
  refine le_trans ?_ hstep
  exact baseTiled_ratio_arith (n := n) (inputN := inputN) (fieldExp := fieldExp) F hF hN

/-! ### 3. The extra field exponent the density condition costs -/

/-- `1/x ≤ 2^{⌈log₂⌈1/x⌉⌉}`. -/
theorem inv_le_two_pow_clog_ceil (x : ℝ) : 1 / x ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / x⌉₊ := by
  have h1 : 1 / x ≤ (⌈1 / x⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈1 / x⌉₊ : ℕ) ≤ 2 ^ Nat.clog 2 ⌈1 / x⌉₊ := Nat.le_pow_clog (by norm_num) _
  have h3 : ((⌈1 / x⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈1 / x⌉₊ : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  linarith

/-- `1 ≤ 2^{⌈log₂⌈1/x⌉⌉}`. -/
theorem one_le_two_pow_clog_ceil (x : ℝ) : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / x⌉₊ :=
  one_le_pow₀ (by norm_num)

/-- The part of the density exponent independent of `γ`:
`44 + ⌈log₂⌈1/ε⌉⌉ + ⌈log₂⌈1/fLB⌉⌉`, where `fLB = spielmanRobustFactorLowerBound`. The `44` covers
the constant `2304·2^{32}`. -/
def baseTiledDensityBits (ε : ℝ) : ℕ :=
  44 + Nat.clog 2 ⌈1 / ε⌉₊ + Nat.clog 2 ⌈1 / spielmanRobustFactorLowerBound⌉₊

/-- **The density exponent** `baseTiledDensityBits ε + ⌈log₂⌈1/γ⌉⌉`. A field exponent with
`fieldExp·m ≥ baseTiledDensityExponent ε γ` satisfies the density condition
(`baseTiled_hdensityAlg`, `baseTiled_hdensityArm`). -/
def baseTiledDensityExponent (ε γ : ℝ) : ℕ :=
  baseTiledDensityBits ε + Nat.clog 2 ⌈1 / γ⌉₊

/-- `(1/γ)·(1/factor)·(1/ε) ≤ 2^{baseTiledDensityExponent ε γ}/2^{44}` when `ε > 0` and
`factor ≥ spielmanRobustFactorLowerBound`. -/
theorem inv_triple_le_two_pow {ε γ factor : ℝ} (hε0 : 0 < ε)
    (hfac : spielmanRobustFactorLowerBound ≤ factor) :
    1 / γ * (1 / factor) * (1 / ε) ≤ (2 : ℝ) ^ baseTiledDensityExponent ε γ / 2 ^ 44 := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac0 : 0 < factor := lt_of_lt_of_le hlb hfac
  have hγ : 1 / γ ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / γ⌉₊ := inv_le_two_pow_clog_ceil γ
  have hε : 1 / ε ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / ε⌉₊ := inv_le_two_pow_clog_ceil ε
  have hf : 1 / factor ≤ (2 : ℝ) ^ Nat.clog 2 ⌈1 / spielmanRobustFactorLowerBound⌉₊ :=
    le_trans (one_div_le_one_div_of_le hlb hfac)
      (inv_le_two_pow_clog_ceil spielmanRobustFactorLowerBound)
  have hsplit : (2 : ℝ) ^ baseTiledDensityExponent ε γ / 2 ^ 44 =
      (2 : ℝ) ^ Nat.clog 2 ⌈1 / γ⌉₊ *
        (2 : ℝ) ^ Nat.clog 2 ⌈1 / spielmanRobustFactorLowerBound⌉₊ *
        (2 : ℝ) ^ Nat.clog 2 ⌈1 / ε⌉₊ := by
    unfold baseTiledDensityExponent baseTiledDensityBits
    rw [pow_add, pow_add, pow_add]
    field_simp
  rw [hsplit]
  have h1 : 1 / γ * (1 / factor) ≤
      (2 : ℝ) ^ Nat.clog 2 ⌈1 / γ⌉₊ *
        (2 : ℝ) ^ Nat.clog 2 ⌈1 / spielmanRobustFactorLowerBound⌉₊ :=
    mul_le_mul hγ hf (by positivity) (by positivity)
  exact mul_le_mul h1 hε (by positivity) (by positivity)

/-- **The `hdensityAlg` target is at most `2^{baseTiledDensityExponent ε γ}`:**
`2304/(γ·factor·((ε/2^29)/8)) ≤ 2^{baseTiledDensityExponent ε γ}`. -/
theorem tiledDensityTarget_alg_le {ε γ factor : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ)
    (hfac : spielmanRobustFactorLowerBound ≤ factor) :
    2304 / (γ * factor * ((ε / 2 ^ 29) / 8)) ≤ (2 : ℝ) ^ baseTiledDensityExponent ε γ := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac0 : 0 < factor := lt_of_lt_of_le hlb hfac
  have htriple := inv_triple_le_two_pow (γ := γ) hε0 hfac
  have hrw : 2304 / (γ * factor * ((ε / 2 ^ 29) / 8)) =
      2304 * 2 ^ 32 * (1 / γ * (1 / factor) * (1 / ε)) := by
    field_simp
    ring
  rw [hrw]
  have hpos : (0 : ℝ) < 2 ^ 44 := by positivity
  rw [le_div_iff₀ hpos] at htriple
  have hT : (0 : ℝ) ≤ 1 / γ * (1 / factor) * (1 / ε) := by positivity
  have hconst : (2304 : ℝ) * 2 ^ 32 ≤ 2 ^ 44 := by norm_num
  nlinarith [htriple, mul_le_mul_of_nonneg_right hconst hT]

/-- **The `hdensityArm` target is at most `2^{baseTiledDensityExponent ε γ}`:**
`2304/(γ·factor/32) ≤ 2^{baseTiledDensityExponent ε γ}` for `0 < ε ≤ 1/100`. -/
theorem tiledDensityTarget_arm_le {ε γ factor : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) (hγ0 : 0 < γ)
    (hfac : spielmanRobustFactorLowerBound ≤ factor) :
    2304 / (γ * factor * ((1 : ℝ) / 32)) ≤ (2 : ℝ) ^ baseTiledDensityExponent ε γ := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac0 : 0 < factor := lt_of_lt_of_le hlb hfac
  have hmono : 2304 / (γ * factor * ((1 : ℝ) / 32)) ≤
      2304 / (γ * factor * ((ε / 2 ^ 29) / 8)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hεsmall : (ε / 2 ^ 29) / 8 ≤ (1 : ℝ) / 32 := by
      rw [div_div]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    have := mul_le_mul_of_nonneg_left hεsmall (by positivity : (0 : ℝ) ≤ γ * factor)
    linarith
  exact le_trans hmono (tiledDensityTarget_alg_le hε0 hγ0 hfac)

/-! ### 4. The density condition from the field exponent -/

/-- `2^{baseTiledDensityExponent ε γ} ≤ 2^{fieldExp·m}` in `ℝ`. -/
theorem two_pow_densityExponent_le {n fieldExp : ℕ} {ε γ : ℝ}
    (hexp : baseTiledDensityExponent ε γ ≤ fieldExp * (n + 1)) :
    (2 : ℝ) ^ baseTiledDensityExponent ε γ ≤ ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) := by
  have h : (2 : ℕ) ^ baseTiledDensityExponent ε γ ≤ 2 ^ (fieldExp * (n + 1)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have h2 := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h2
  exact_mod_cast h2

/-- **The density condition from the field exponent.**  If `2^{fieldExp·m}` is at least the
target `2304/(γ·factor·κ)`, then the density condition holds at `γ/2`, i.e. with share `γ/2/4`.
The threshold is used at `γ/2` because the `1/L` loss of balanced repetition is paid from the
slack of halving `γ`. -/
theorem baseTiled_density_of_exponent {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta γ factor κ : ℝ} (hN : 0 < inputN)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hγ0 : 0 < γ) (hfactor : 0 < factor) (hκ : 0 < κ)
    (htarget : 2304 / (γ * factor * κ) ≤ ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ)) :
    12 ≤ baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        (24 * ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ)) *
        (γ / 2 / 4) * factor * κ := by
  have hslotpos : 0 < generalSamplingSlotUpper inputN n F samplingDelta :=
    generalSamplingSlotUpper_pos inputN n F hsd0.le hμ
  have hS : (0 : ℝ) < ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    exact_mod_cast hslotpos
  refine tiledDensity_of_ratio (γ := γ / 2) hS (by linarith) hfactor hκ ?_
  have hrw : 1152 / (γ / 2 * factor * κ) = 2304 / (γ * factor * κ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hrw]
  exact le_trans htarget (baseTiled_cardRatio_ge F hN hF hsd0 hsd1 hμ)

/-- **`hdensityAlg` at `γ/2`**, from `fieldExp·m ≥ baseTiledDensityExponent ε γ`. -/
theorem baseTiled_hdensityAlg {n inputN fieldExp bundleBits : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta ε γ : ℝ} (hN : 0 < inputN) (hA : 0 < bundleBits)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hε0 : 0 < ε) (hγ0 : 0 < γ)
    (hexp : baseTiledDensityExponent ε γ ≤ fieldExp * (n + 1)) :
    12 ≤ baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        (24 * ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ)) *
        (γ / 2 / 4) * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8) := by
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor bundleBits :=
    spielmanRobustFactorLowerBound_le hA
  have hfac0 : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos hfac
  refine baseTiled_density_of_exponent F hN hF hsd0 hsd1 hμ hγ0 hfac0 (by positivity) ?_
  exact le_trans (tiledDensityTarget_alg_le hε0 hγ0 hfac) (two_pow_densityExponent_le hexp)

/-- **`hdensityArm` at `γ/2`**, from `fieldExp·m ≥ baseTiledDensityExponent ε γ`. -/
theorem baseTiled_hdensityArm {n inputN fieldExp bundleBits : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta ε γ : ℝ} (hN : 0 < inputN) (hA : 0 < bundleBits)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) (hγ0 : 0 < γ)
    (hexp : baseTiledDensityExponent ε γ ≤ fieldExp * (n + 1)) :
    12 ≤ baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        (24 * ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ)) *
        (γ / 2 / 4) * spielmanRobustFactor bundleBits * ((1 : ℝ) / 32) := by
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor bundleBits :=
    spielmanRobustFactorLowerBound_le hA
  have hfac0 : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos hfac
  refine baseTiled_density_of_exponent F hN hF hsd0 hsd1 hμ hγ0 hfac0 (by norm_num) ?_
  exact le_trans (tiledDensityTarget_arm_le hε0 hε hγ0 hfac) (two_pow_densityExponent_le hexp)

/-! ### 5. The field exponent must depend on `γ`

The lower bound of §2 is tight up to constants: `Cr/slotUpper` is also less than
`1600·2^{(fieldExp+1)·m}`, a bound independent of `γ`. So the density condition cannot hold at a
field exponent independent of `γ` uniformly in `γ`; in particular it fails over
`blockWindowMainConstructField m n ε`. This is why the parameter selection enlarges the exponent by
`⌈baseTiledDensityExponent ε γ / m⌉`. -/

/-- The converse of `tiledDensity_of_ratio`: the density condition implies
`Cr/s ≥ 1152/(γ·factor·κ)`. -/
theorem ratio_of_tiledDensity {Cr s γ factor κ : ℝ}
    (hs : 0 < s) (hγ0 : 0 < γ) (hfactor : 0 < factor) (hκ : 0 < κ)
    (hd : 12 ≤ Cr / (24 * s) * (γ / 4) * factor * κ) :
    1152 / (γ * factor * κ) ≤ Cr / s := by
  have hden : (0 : ℝ) < γ * factor * κ := by positivity
  have hrw : Cr / (24 * s) * (γ / 4) * factor * κ = (Cr / s) * (γ * factor * κ) / 96 := by
    field_simp
    ring
  rw [hrw] at hd
  rw [div_le_iff₀ hden]
  linarith

/-- `⌊x⌋ ≥ x/2` for `x ≥ 1`. -/
theorem half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h1R : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  linarith

/-- The upper end of the sampling window is at least half the line density, when the line
density is at least `1`. -/
theorem generalSamplingSlotUpper_ge_half (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hsd0 : 0 ≤ samplingDelta)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    (inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2 ≤
      ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
  have hx : 1 ≤ (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) := by
    nlinarith
  have hfloor := half_le_floor_of_one_le hx
  have hmono : (inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2 ≤
      (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) / 2 := by nlinarith
  simpa only [generalSamplingSlotUpper] using le_trans hmono hfloor

/-- An upper bound on the block-padded node count: `2^{m·blockHeight m N} < 2^m·100·N` for
`N ≥ 2`. -/
theorem baseTiled_node_lt {n inputN : ℕ} (hN : 2 ≤ inputN) :
    ((2 ^ ((n + 1) * blockHeight (n + 1) inputN) : ℕ) : ℝ) <
      ((2 ^ (n + 1) : ℕ) : ℝ) * (100 * (inputN : ℝ)) := by
  have h := pow_blockHeight_pow_lt (m := n + 1) (Nat.succ_pos n) inputN
  have heq : (2 ^ blockHeight (n + 1) inputN) ^ (n + 1) =
      2 ^ ((n + 1) * blockHeight (n + 1) inputN) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [heq] at h
  have hle : 5 * (3 * inputN + 19) ≤ 100 * inputN := by omega
  have hnat : 2 ^ ((n + 1) * blockHeight (n + 1) inputN) < 2 ^ (n + 1) * (100 * inputN) :=
    lt_of_lt_of_le h (Nat.mul_le_mul_left _ hle)
  have hcast := (Nat.cast_lt (α := ℝ)).2 hnat
  push_cast at hcast ⊢
  linarith

/-- `8·|F|/(μ/2) < 1600·2^{(fieldExp+1)·m}`, the arithmetic behind `baseTiled_cardRatio_lt`. -/
theorem baseTiled_ratio_upper_arith {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp)) (hN : 2 ≤ inputN)
    (hNR : (0 : ℝ) < (inputN : ℝ)) :
    8 * (Fintype.card F : ℝ) / ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2) <
      1600 * ((2 ^ ((fieldExp + 1) * (n + 1)) : ℕ) : ℝ) := by
  have hsplit := card_pow_split (n := n) (inputN := inputN) (fieldExp := fieldExp) F hF
  have hnodes := baseTiled_node_lt (n := n) (inputN := inputN) hN
  have hid : ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) * ((2 ^ (n + 1) : ℕ) : ℝ) =
      ((2 ^ ((fieldExp + 1) * (n + 1)) : ℕ) : ℝ) := by
    have : (2 : ℕ) ^ (fieldExp * (n + 1)) * 2 ^ (n + 1) = 2 ^ ((fieldExp + 1) * (n + 1)) := by
      rw [← pow_add]; congr 1; ring
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) this
  have hP : (0 : ℝ) < ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) := by positivity
  have hrw : 8 * (Fintype.card F : ℝ) / ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2) =
      16 * (Fintype.card F : ℝ) ^ (n + 1) / (inputN : ℝ) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hrw, hsplit, div_lt_iff₀ hNR]
  nlinarith [mul_lt_mul_of_pos_left hnodes hP, hid, hNR, hP]

/-- **The upper bound on the density ratio.**  For `inputN ≥ 2` and line density at least `1`,
`Cr/slotUpper < 1600·2^{(fieldExp+1)·m}`, independently of `γ`. -/
theorem baseTiled_cardRatio_lt {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hN : 2 ≤ inputN) (hsd0 : 0 ≤ samplingDelta)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) <
      1600 * ((2 ^ ((fieldExp + 1) * (n + 1)) : ℕ) : ℝ) := by
  have hQ : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hNR : (0 : ℝ) < (inputN : ℝ) := by
    have : (0 : ℕ) < inputN := by omega
    exact_mod_cast this
  have hhF : 2 ^ blockHeight (n + 1) inputN ≤ Fintype.card F := by
    rw [hF]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hCr := baseGeneralProofCardDen_le_eight (2 ^ blockHeight (n + 1) inputN) F hhF
  have hlow := generalSamplingSlotUpper_ge_half inputN n F hsd0 hμ
  have hμpos : (0 : ℝ) < (inputN : ℝ) / (Fintype.card F : ℝ) ^ n := by positivity
  have hSpos : (0 : ℝ) < ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hlow
  have hstep1 : baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
      ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      8 * (Fintype.card F : ℝ) /
        ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    gcongr
  have hstep2 : 8 * (Fintype.card F : ℝ) /
      ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      8 * (Fintype.card F : ℝ) / ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
  exact lt_of_le_of_lt (le_trans hstep1 hstep2) (baseTiled_ratio_upper_arith F hF hN hNR)

/-- **The density condition forces `γ` to be large at a `γ`-free field exponent.**  If
`inputN ≥ 2`, the line density is at least `1`, and the density condition
`12 ≤ Cr/(24·slotUpper)·(γ/2/4)·factor·κ` holds for some `κ > 0`, then
`1152 < (γ/2)·factor·κ·1600·2^{(fieldExp+1)·m}`. Every factor on the right other than `γ` is
independent of `γ`, so for a field exponent independent of `γ` the condition fails for all small
enough `γ`; in particular over `blockWindowMainConstructField m n ε`. -/
theorem baseTiledDensity_forces_fieldExp {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta γ factor κ : ℝ} (hN : 2 ≤ inputN) (hsd0 : 0 ≤ samplingDelta)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hγ0 : 0 < γ) (hfactor : 0 < factor) (hκ : 0 < κ)
    (hd : 12 ≤ baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F /
        (24 * ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ)) *
        (γ / 2 / 4) * factor * κ) :
    (1152 : ℝ) < γ / 2 * factor * κ * (1600 * ((2 ^ ((fieldExp + 1) * (n + 1)) : ℕ) : ℝ)) := by
  have hslotpos : 0 < generalSamplingSlotUpper inputN n F samplingDelta :=
    generalSamplingSlotUpper_pos inputN n F hsd0 hμ
  have hS : (0 : ℝ) < ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    exact_mod_cast hslotpos
  have hratio := ratio_of_tiledDensity (γ := γ / 2) hS (by linarith) hfactor hκ hd
  have hupper := baseTiled_cardRatio_lt (samplingDelta := samplingDelta) F hN hsd0 hF hμ
  have hden : (0 : ℝ) < γ / 2 * factor * κ := by positivity
  rw [div_le_iff₀ hden] at hratio
  nlinarith [hratio, hupper, hden]

end

end
end PCP.BGHSV04
