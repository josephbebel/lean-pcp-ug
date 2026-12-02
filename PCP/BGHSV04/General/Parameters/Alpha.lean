import PCP.BGHSV04.General.Parameters.Margins
import PCP.BGHSV04.Claim85.SamplerNumerics

/-!
# Parameters of the general-dimensional Main Construct derived from the low-degree constant `α`

This file chooses the parameters of the general-dimensional Main Construct (Theorem 3.1 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) as functions of the
universal constant `α` of the low-degree test analysis of Ben-Sasson–Sudan–Vadhan–Wigderson
(BSVW), which `exists_bsvwLowDegreeTestConstant` provides only as `∃ α, 0 < α ∧ …`. The other
numeric margins are settled over the field `blockMainConstructField m n` in
`PCP.BGHSV04.General.Parameters.Margins`; this one cannot be settled by any choice of field,
because `α` is not explicit.

Claim 8.1 (`exists_claim81_lowDegreeTestConstant_of_codeFarness`) has three hypotheses involving
`α`. Over `blockMainConstructField m n` we have `log₂|F| = blockHeight m n + blockFieldExponent m`
exactly (`blockMainConstructField_fieldBitSize`), so they read:

1. Ambient dimension: `m · (h + e) ≤ α · |F|`, a second lower bound on `n`, depending on `α`, of
   shape `n ≳ C_m·(log n)^m/α^m`. It does not follow from the Claim 8.5 size hypothesis
   `generalSizeConstant m ≤ (γδ)³·2^{blockHeight m n}`, which does not mention `α`. §3 derives it
   from a separate size condition
   `blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m`
   (that is, `|F| ≥ ⌈m/α⌉₊²`).
2. Bias: `λ ≤ α / (m · log₂|F|)`. This shrinks like `1/log n`, so for large `n` it, and not the
   Claim 8.5 sampling condition `λ ≤ generalSamplingBias m (γδ)` (constant in `n`), is the binding
   constraint on the bias of the Alon–Goldreich–Håstad–Peralta (AGHP) direction family. §4 sets
   `blockBsvwBias` to the minimum of the two, and §6 bounds the resulting AGHP seed-set size by
   `≈ 4·(m·log₂|F|)⁴/α²`.
3. Low-degree parameter: `2·εLD ≤ α` with `εLD = ε/2^29`, i.e. `ε ≤ α·2^28`. If
   `α < 1/(100·2^28) ≈ 3.7·10⁻¹¹` then `ε = 1/100` is not admissible, so `ε` has to be derived
   from `α`. §1 replaces the constant `generalMainConstructConstant`, which is specific to
   `ε = 1/100`, by `generalMainConstructConstantAt ε`, and §2 sets `ε := min (1/100) (α·2^28)`.

§5 combines these: one `α` for which Claim 8.1 holds, and all numeric margins at the parameters it
determines (`exists_bsvwConstant_withGeneralParameters`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

open scoped BigOperators

noncomputable section

/-! ### 1. The `ε`-parametric universal constant

`bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness` needs
`12 ≤ c · spielmanRobustFactor · ((ε/2^28)/8)`, i.e. `c · spielmanRobustFactor ≥ 12·2^31/ε`.
`generalAlgebraicRequirement = 2576980377600` is the value of `12·2^31/ε` at `ε = 1/100`;
`generalAlgebraicRequirementAt` is the function of `ε` it specializes. -/

/-- The `ε`-dependent algebraic requirement `12 · 2^31 / ε` of the general-dimensional threshold. -/
def generalAlgebraicRequirementAt (ε : ℝ) : ℝ := 12 * 2 ^ 31 / ε

theorem generalAlgebraicRequirementAt_pos {ε : ℝ} (hε : 0 < ε) :
    0 < generalAlgebraicRequirementAt ε := by
  unfold generalAlgebraicRequirementAt
  positivity

/-- At `ε = 1/100` the `ε`-parametric requirement is exactly `generalAlgebraicRequirement`. -/
theorem generalAlgebraicRequirementAt_one_hundred :
    generalAlgebraicRequirementAt (1 / 100) = (generalAlgebraicRequirement : ℝ) := by
  unfold generalAlgebraicRequirementAt generalAlgebraicRequirement
  norm_num

/-- Theorem 3.1's universal constant for the general-dimensional construction at a general `ε`:
`⌈12·2^31/ε / spielmanRobustFactorLowerBound⌉₊`.

`generalMainConstructConstant` is `generalAlgebraicRequirement` plus this value at `ε = 1/100`.
The `ε`-dependent version is needed because `ε = 1/100` need not be admissible (see §2). -/
def generalMainConstructConstantAt (ε : ℝ) : ℕ :=
  ⌈generalAlgebraicRequirementAt ε / spielmanRobustFactorLowerBound⌉₊

theorem generalMainConstructConstantAt_pos {ε : ℝ} (hε : 0 < ε) :
    0 < generalMainConstructConstantAt ε := by
  unfold generalMainConstructConstantAt
  refine Nat.ceil_pos.2 ?_
  exact div_pos (generalAlgebraicRequirementAt_pos hε) spielmanRobustFactorLowerBound_pos

/-- For every `a > 0`, `12·2^31/ε ≤ generalMainConstructConstantAt ε · spielmanRobustFactor a`.
This is the `ε`-dependent analogue of `generalMainConstructConstant_mul_factor`. -/
theorem generalMainConstructConstantAt_mul_factor {ε : ℝ} {a : ℕ} (ha : 0 < a) :
    generalAlgebraicRequirementAt ε ≤
      (generalMainConstructConstantAt ε : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : generalAlgebraicRequirementAt ε / spielmanRobustFactorLowerBound ≤
      (generalMainConstructConstantAt ε : ℝ) := Nat.le_ceil _
  have h1 : generalAlgebraicRequirementAt ε ≤
      (generalMainConstructConstantAt ε : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hceil
    exact hceil
  have hcpos : (0 : ℝ) ≤ (generalMainConstructConstantAt ε : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-- The `hcAlg` side condition at a general `ε`: `12 · 2^31/ε ≤ c·factor` implies
`12 ≤ c·factor·((ε/2^28)/8)`. -/
theorem generalMainConstruct_cAlg_at {C fac ε : ℝ} (hε : 0 < ε)
    (h : generalAlgebraicRequirementAt ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * ((ε / 2 ^ 28) / 8) := by
  have hscale : (0 : ℝ) < ε / 2 ^ 31 := by positivity
  have hstep := mul_le_mul_of_nonneg_right h hscale.le
  have hrw : generalAlgebraicRequirementAt ε * (ε / 2 ^ 31) = 12 := by
    unfold generalAlgebraicRequirementAt
    field_simp
  have hgoal : C * fac * ((ε / 2 ^ 28) / 8) = C * fac * (ε / 2 ^ 31) := by
    rw [div_div]
    norm_num
  rw [hgoal]
  linarith [hstep, hrw.le, hrw.ge]

/-- `12·2^31/ε ≥ 384` for every `0 < ε ≤ 1/100`; this is what the `hcArm` side condition needs at a
general `ε`. -/
theorem generalAlgebraicRequirementAt_ge_arm {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) :
    (384 : ℝ) ≤ generalAlgebraicRequirementAt ε := by
  unfold generalAlgebraicRequirementAt
  rw [le_div_iff₀ hε0]
  nlinarith

/-- The `hcArm` side condition at a general `ε ≤ 1/100`: `12·2^31/ε ≤ c·factor` implies
`12 ≤ c·factor·(1/32)`. -/
theorem generalMainConstruct_cArm_at {C fac ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (h : generalAlgebraicRequirementAt ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (1 / 32 : ℝ) := by
  have hbig : (384 : ℝ) ≤ C * fac := le_trans (generalAlgebraicRequirementAt_ge_arm hε0 hε) h
  linarith

/-- The general-dimensional dummy-free threshold reaches Theorem 3.1's expected robustness at any
`0 < ε ≤ 1/100`, with the constant `generalMainConstructConstantAt ε`: if
`δ ≤ γ / generalMainConstructConstantAt ε`, there is `rep > 0` with
`(1 - γ/3)² δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ`.

This generalizes `exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atConstant`, which is
the case `ε = 1/100`. -/
theorem exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atEpsilon
    (K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hKC : K ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F)
    (hbundle : 0 < bundleBits)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hδγ : δ ≤ γ / (generalMainConstructConstantAt ε : ℝ)) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F ε samplingDelta δ := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalMainConstructConstantAt ε : ℝ) := by
    exact_mod_cast generalMainConstructConstantAt_pos hε0
  have hreq := generalMainConstructConstantAt_mul_factor (ε := ε) (a := bundleBits) hbundle
  exact exists_rep_bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness
    K h bundleBits F hh hK hKC hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    hfactor hc0 (generalMainConstruct_cAlg_at hε0 hreq) (generalMainConstruct_cArm_at hε0 hε hreq)
    hδγ

/-! ### 2. `ε` derived from `α`

Claim 8.1's third hypothesis is `2·εLD ≤ α`, and the general-dimensional construction runs the
low-degree test at `εLD = ε/2^29` (the BSVW analysis turns `8ε`-farness into line distance
`2εLD = ε/2^28`). So the admissible range is `ε ≤ α·2^28`, and the construction takes

`ε := min (1/100) (α · 2^28)`.

For `α ≥ 1/(100·2^28)` this is `1/100`; below that it is smaller, and the universal constant grows
like `1/ε = 1/(α·2^28)`. -/

/-- The largest admissible low-degree parameter at BSVW constant `α`: `min (1/100) (α·2^28)`. -/
def bsvwEpsilon (α : ℝ) : ℝ := min (1 / 100) (α * 2 ^ 28)

theorem bsvwEpsilon_pos {α : ℝ} (hα : 0 < α) : 0 < bsvwEpsilon α := by
  unfold bsvwEpsilon
  refine lt_min (by norm_num) ?_
  positivity

theorem bsvwEpsilon_le_hundredth (α : ℝ) : bsvwEpsilon α ≤ 1 / 100 := min_le_left _ _

theorem bsvwEpsilon_le_alpha_scaled (α : ℝ) : bsvwEpsilon α ≤ α * 2 ^ 28 := min_le_right _ _

/-- Claim 8.1's hypothesis `2·εLD ≤ α` at `ε = bsvwEpsilon α`, where `εLD = ε/2^29` is the
low-degree parameter used by the general-dimensional construction. -/
theorem bsvwEpsilon_lowDegree_le (α : ℝ) : 2 * (bsvwEpsilon α / 2 ^ 29) ≤ α := by
  have h := bsvwEpsilon_le_alpha_scaled α
  have hrw : 2 * (bsvwEpsilon α / 2 ^ 29) = bsvwEpsilon α / 2 ^ 28 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ^ 28 ≠ 0)]
    ring
  rw [hrw, div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 28)]
  linarith

/-- `ε = 1/100` is not admissible when the BSVW constant is small.

If `α < 1/(100·2^28) ≈ 3.7·10⁻¹¹` then `2·((1/100)/2^29) > α`, so Claim 8.1's third hypothesis
fails at `ε = 1/100`. Since no lower bound on `α` is available, `ε` must be chosen after `α`. -/
theorem hundredth_lowDegree_not_le {α : ℝ} (hα : α < 1 / (100 * 2 ^ 28)) :
    α < 2 * (((1 : ℝ) / 100) / 2 ^ 29) := by
  have hrw : 2 * (((1 : ℝ) / 100) / 2 ^ 29) = 1 / (100 * 2 ^ 28) := by
    norm_num
  rw [hrw]
  exact hα

/-- Theorem 3.1's universal constant for the general-dimensional construction at the BSVW constant
`α`: `generalMainConstructConstantAt (bsvwEpsilon α)`. -/
def bsvwMainConstructConstant (α : ℝ) : ℕ := generalMainConstructConstantAt (bsvwEpsilon α)

theorem bsvwMainConstructConstant_pos {α : ℝ} (hα : 0 < α) : 0 < bsvwMainConstructConstant α :=
  generalMainConstructConstantAt_pos (bsvwEpsilon_pos hα)

/-- The general-dimensional dummy-free threshold at the parameters derived from `α`.

This is `exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atEpsilon` with
`ε = bsvwEpsilon α` and the constant `bsvwMainConstructConstant α`: if
`δ ≤ γ / bsvwMainConstructConstant α`, there is `rep > 0` at which the threshold is at least
`(1 - γ/3)² δ`. -/
theorem exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atBsvw
    (K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {α samplingDelta δ γ : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hKC : K ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F)
    (hbundle : 0 < bundleBits) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hδγ : δ ≤ γ / (bsvwMainConstructConstant α : ℝ)) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F (bsvwEpsilon α)
          samplingDelta δ :=
  exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atEpsilon K h bundleBits F hh hK hKC
    hbundle hγ0 hγ1 hδ0 hδ1 (bsvwEpsilon_pos hα) (bsvwEpsilon_le_hundredth α) hsampling0 hsampling
    hδγ

/-! ### 3. The ambient-dimension condition: a second size hypothesis

Claim 8.1 needs `m ≤ α·|F|/log₂|F|`, i.e. `m·log₂|F| ≤ α·|F|`. Over `blockMainConstructField m n`,
`log₂|F| = blockHeight m n + blockFieldExponent m`, so this is a lower bound on the block height
that depends on `α`. The Claim 8.5 size hypothesis `generalSizeConstant m ≤ (γδ)³·2^{blockHeight}`
does not mention `α` and so cannot imply it for arbitrarily small `α`.

It is derived here from the separate condition
`blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m`,
i.e. `|F| ≥ ⌈m/α⌉₊²` (up to rounding to a power of two). In terms of `n` this is
`n^{1/m} ≳ (m/α)²/2^{blockFieldExponent m}`, a second size condition, polynomial in `1/α`.
-/

/-- `2y ≤ 2^y` for every natural `y`. -/
theorem two_mul_le_two_pow (y : ℕ) : 2 * y ≤ 2 ^ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · have h : y - 1 < 2 ^ (y - 1) := Nat.lt_two_pow_self
    have hsplit : (2 : ℕ) ^ y = 2 * 2 ^ (y - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- If `N ≤ 2^b` and `x ≥ 2b` then `N·x ≤ 2^x`. This is the fact behind
`blockBsvwHeightThreshold`: doubling the logarithm of the threshold absorbs the linear factor
`x`. -/
theorem mul_le_two_pow_of_le_two_pow {N b x : ℕ} (hN : N ≤ 2 ^ b) (hx : 2 * b ≤ x) :
    N * x ≤ 2 ^ x := by
  have hsplit : (2 : ℕ) ^ x = 2 ^ b * 2 ^ (x - b) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : 2 * (x - b) ≤ 2 ^ (x - b) := two_mul_le_two_pow _
  have hxle : x ≤ 2 ^ (x - b) := by omega
  calc N * x ≤ 2 ^ b * 2 ^ (x - b) := Nat.mul_le_mul hN hxle
    _ = 2 ^ x := hsplit.symm

/-- The height threshold above which Claim 8.1's ambient-dimension condition holds:
`2·⌈log₂⌈m/α⌉₊⌉`, i.e. field size at least `⌈m/α⌉₊²`. -/
def blockBsvwHeightThreshold (m : ℕ) (α : ℝ) : ℕ := 2 * Nat.clog 2 ⌈(m : ℝ) / α⌉₊

/-- The real form of `mul_le_two_pow_of_le_two_pow`: `m·x ≤ α·2^x` once `x` exceeds
`blockBsvwHeightThreshold m α`. -/
theorem natMul_le_mul_two_pow {m x : ℕ} {α : ℝ} (hα : 0 < α)
    (hx : blockBsvwHeightThreshold m α ≤ x) :
    (m : ℝ) * (x : ℝ) ≤ α * ((2 ^ x : ℕ) : ℝ) := by
  have hNb : ⌈(m : ℝ) / α⌉₊ ≤ 2 ^ Nat.clog 2 ⌈(m : ℝ) / α⌉₊ := Nat.le_pow_clog (by norm_num) _
  have hnat : ⌈(m : ℝ) / α⌉₊ * x ≤ 2 ^ x := mul_le_two_pow_of_le_two_pow hNb hx
  have hnatR : ((⌈(m : ℝ) / α⌉₊ : ℕ) : ℝ) * (x : ℝ) ≤ ((2 ^ x : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hm : (m : ℝ) ≤ (⌈(m : ℝ) / α⌉₊ : ℝ) * α := (div_le_iff₀ hα).1 (Nat.le_ceil _)
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  calc (m : ℝ) * (x : ℝ) ≤ ((⌈(m : ℝ) / α⌉₊ : ℝ) * α) * (x : ℝ) :=
        mul_le_mul_of_nonneg_right hm hx0
    _ = α * ((⌈(m : ℝ) / α⌉₊ : ℝ) * (x : ℝ)) := by ring
    _ ≤ α * ((2 ^ x : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hnatR hα.le

/-- Claim 8.1's ambient-dimension condition `m ≤ α·|F|/log₂|F|` over
`blockMainConstructField m n`, from the height condition
`blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m`.

`blockMainConstruct_bsvwDimension_of_le` reduces the condition to `m·log₂|F| ≤ α·|F|`. The height
condition is independent of `generalSizeConstant m ≤ (γδ)³·2^{blockHeight m n}`: the first depends
on `α`, the second on `γδ`. -/
theorem blockMainConstruct_bsvwDimension_of_height {m n : ℕ} {α : ℝ} (hα : 0 < α)
    (hheight : blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m) :
    (m : ℝ) ≤ α * (Fintype.card (blockMainConstructField m n) : ℝ) /
      fieldBitSize (blockMainConstructField m n) := by
  refine blockMainConstruct_bsvwDimension_of_le ?_
  have hcard : (Fintype.card (blockMainConstructField m n) : ℝ) =
      ((2 ^ (blockHeight m n + blockFieldExponent m) : ℕ) : ℝ) := by
    rw [blockMainConstructField_card]
  rw [hcard]
  exact natMul_le_mul_two_pow hα hheight

/-! ### 4. The AGHP bias: two constraints, and which one binds

The general-dimensional construction constrains the AGHP bias `λ` twice:

* Claim 8.5 (`blockMainConstruct_samplingBias_le`) asks `λ ≤ (γδ/2)³·μ/10077696`, and
  `generalSamplingBias m (γδ)` is an admissible value independent of `n`;
* Claim 8.1 asks `λ ≤ α/(m·log₂|F|)`, which shrinks like `1/log n`.

So for large `n` the Claim 8.1 constraint binds, and the sampler is taken at the minimum of the
two, `blockBsvwBias`. -/

/-- The AGHP bias of the general-dimensional construction: the smaller of the Claim 8.5 bound
`generalSamplingBias m u` (constant in `n`) and the Claim 8.1 bound `α/(m·log₂|F|)` (shrinking like
`1/log n`). -/
def blockBsvwBias (m n : ℕ) (α u : ℝ) : ℝ :=
  min (generalSamplingBias m u)
    (α / ((m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ)))

theorem blockFieldBitSize_pos (m n : ℕ) :
    (0 : ℝ) < ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ) := by
  have hpos : 0 < blockHeight m n + blockFieldExponent m := by
    have := blockFieldExponent_pos m
    omega
  exact_mod_cast hpos

theorem blockBsvwBias_pos {m n : ℕ} {α u : ℝ} (hm : 0 < m) (hα : 0 < α) (hu : 0 < u) :
    0 < blockBsvwBias m n α u := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbit := blockFieldBitSize_pos m n
  refine lt_min (generalSamplingBias_pos hu) ?_
  positivity

theorem blockBsvwBias_le_samplingBias (m n : ℕ) (α u : ℝ) :
    blockBsvwBias m n α u ≤ generalSamplingBias m u := min_le_left _ _

/-- Claim 8.1's bias condition holds at `λ = blockBsvwBias`: over `blockMainConstructField m n`,
`fieldBitSize F = blockHeight m n + blockFieldExponent m` exactly. -/
theorem blockBsvwBias_le_claim81 (m n : ℕ) (α u : ℝ) :
    blockBsvwBias m n α u ≤
      α / ((m : ℝ) * fieldBitSize (blockMainConstructField m n)) := by
  rw [blockMainConstructField_fieldBitSize]
  exact min_le_right _ _

/-- Claim 8.5's sampling condition on the bias holds at `λ = blockBsvwBias`. -/
theorem blockBsvwBias_le_samplingBudget {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α u : ℝ}
    (hu : 0 < u) :
    blockBsvwBias m n α u ≤
      (u / 2) ^ 3 *
        ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m) / 10077696 :=
  le_trans (blockBsvwBias_le_samplingBias m n α u) (blockMainConstruct_samplingBias_le hm hn hu)

/-- Claim 8.5's proof-side bias condition `λ ≤ (u/2)/864` holds at `λ = blockBsvwBias`. -/
theorem blockBsvwBias_le_proofParam {m n : ℕ} {α u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    blockBsvwBias m n α u ≤ (u / 2) / 864 :=
  le_trans (blockBsvwBias_le_samplingBias m n α u) (generalSamplingBias_le_proofParam hu hu1)

/-- The general-dimensional Claim 8.5 input-side sampling condition holds at
`λ = blockBsvwBias`, given the size hypothesis `generalSizeConstant m ≤ u³·2^{blockHeight m n}`. -/
theorem blockMainConstruct_samplingParam_atBsvw {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α u : ℝ}
    (hu : 0 < u)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    419904 * (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + blockBsvwBias m n α u) /
        ((u / 2) ^ 2 *
          ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m)) ≤ (u / 2) / 12 :=
  blockMainConstruct_samplingParam hm hn hu hsize (blockBsvwBias_le_samplingBudget hm hn hu)

/-- The general-dimensional Claim 8.5 proof-side condition holds at `λ = blockBsvwBias`, given the
size hypothesis `generalSizeConstant m ≤ u³·2^{blockHeight m n}`. -/
theorem blockMainConstruct_proofParam_atBsvw {m n : ℕ} (hm : 0 < m) {α u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + blockBsvwBias m n α u) *
        (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (u / 2) / 12 :=
  generalProofParam_of_bias_le (blockBsvwBias_le_proofParam (n := n) (α := α) hu hu1)
    (blockMainConstruct_proofParamField hm hu hu1 hsize)

/-! ### 5. One `α` for all parameters

`exists_claim81_lowDegreeTestConstant_of_codeFarness` provides only an `α`, and every other
parameter of the general-dimensional construction is derived from it. `Claim81At` names the
statement of that theorem at a fixed `α`, and `exists_bsvwConstant_withGeneralParameters` gives
one `α` for which Claim 8.1 holds together with every numeric margin at the parameters `α`
determines. -/

open PCP.RobustLTC PCP.MRLowDegree in
/-- Claim 8.1 at ambient dimension `dim + 1` for a fixed constant `α`, i.e. the statement of
`exists_claim81_lowDegreeTestConstant_of_codeFarness` after its `∃ α`: under the listed degree,
dimension and small-bias conditions and `2ε ≤ α`, a function that is `2³²·ε`-far from total degree
`(dim + 1)·d` has expected distance at least `2ε` from degree-`d` polynomials along a random
canonical line. -/
def Claim81At (α : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (Y : Type) [Fintype Y] [Nonempty Y]
    (dim d : ℕ) (lambda ε : ℝ)
    (direction : Y → (Fin (dim + 1) → F)) (pivot : Y → Fin (dim + 1))
    (A : (Fin (dim + 1) → F) → F),
    (∀ y : Y, direction y (pivot y) ≠ 0) →
    5 * d ≤ Fintype.card F →
    ((dim : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
    0 ≤ lambda →
    finiteFieldSmallBias (F := F) direction lambda →
    lambda ≤ α / (((dim : ℝ) + 1) * fieldBitSize F) →
    (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (dim + 1) →
    0 < ε →
    2 * ε ≤ α →
    (2 ^ 32 * ε : ℝ) ≤
      distanceToCode
        {v : (Fin (dim + 1) → F) → F |
          ∃ Q : MvPolynomial (Fin (dim + 1)) F,
            Q.totalDegree ≤ (dim + 1) * d ∧ v = fun x => MvPolynomial.eval x Q} A →
    2 * ε ≤
      Probability.avg (fun line : canonicalLineCarrier (F := F) pivot =>
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t => A (canonicalLinePoint direction pivot line t)))

/-- There is `α > 0` for which `Claim81At α` holds. -/
theorem exists_claim81At : ∃ α : ℝ, 0 < α ∧ Claim81At α :=
  exists_claim81_lowDegreeTestConstant_of_codeFarness

/-- The `hcAlg` side condition `12 ≤ c·factor·((ε/2^28)/8)` at `ε = bsvwEpsilon α` and
`c = bsvwMainConstructConstant α`. -/
theorem bsvwMainConstructConstant_cAlg {α : ℝ} (hα : 0 < α) {a : ℕ} (ha : 0 < a) :
    (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a *
      ((bsvwEpsilon α / 2 ^ 28) / 8) :=
  generalMainConstruct_cAlg_at (bsvwEpsilon_pos hα)
    (generalMainConstructConstantAt_mul_factor (ε := bsvwEpsilon α) ha)

/-- The `hcArm` side condition `12 ≤ c·factor·(1/32)` at `c = bsvwMainConstructConstant α`. -/
theorem bsvwMainConstructConstant_cArm {α : ℝ} (hα : 0 < α) {a : ℕ} (ha : 0 < a) :
    (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a * (1 / 32 : ℝ) :=
  generalMainConstruct_cArm_at (bsvwEpsilon_pos hα) (bsvwEpsilon_le_hundredth α)
    (generalMainConstructConstantAt_mul_factor (ε := bsvwEpsilon α) ha)

/-- Every general-dimensional numeric margin, at the parameters the BSVW constant `α` determines.

Given `0 < α`, `0 < u ≤ 1` and two size conditions,

* `generalSizeConstant m ≤ u³·2^{blockHeight m n}` (Claim 8.5, independent of `α`; the paper's
  `n^{1/m} ≥ m^{cm}/(γδ)³`), and
* `blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m` (Claim 8.1's
  ambient-dimension condition, which depends on `α` and is independent of the first),

the parameters `ε = bsvwEpsilon α`, `λ = blockBsvwBias m n α u` and
`c = bsvwMainConstructConstant α` satisfy every numeric side condition of the general-dimensional
construction. -/
theorem blockMainConstruct_bsvwMargins {m n : ℕ} {α u : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hα : 0 < α) (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ))
    (hheight : blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m) :
    (0 < bsvwEpsilon α ∧ bsvwEpsilon α ≤ 1 / 100) ∧
      2 * (bsvwEpsilon α / 2 ^ 29) ≤ α ∧
      (m : ℝ) ≤ α * (Fintype.card (blockMainConstructField m n) : ℝ) /
        fieldBitSize (blockMainConstructField m n) ∧
      (0 < blockBsvwBias m n α u ∧
        blockBsvwBias m n α u ≤
          α / ((m : ℝ) * fieldBitSize (blockMainConstructField m n))) ∧
      419904 * (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + blockBsvwBias m n α u) /
          ((u / 2) ^ 2 *
            ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m)) ≤ (u / 2) / 12 ∧
      (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + blockBsvwBias m n α u) *
          (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (u / 2) / 12 ∧
      ∀ a : ℕ, 0 < a →
        (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a *
            ((bsvwEpsilon α / 2 ^ 28) / 8) ∧
          (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a * (1 / 32 : ℝ) :=
  ⟨⟨bsvwEpsilon_pos hα, bsvwEpsilon_le_hundredth α⟩,
    bsvwEpsilon_lowDegree_le α,
    blockMainConstruct_bsvwDimension_of_height hα hheight,
    ⟨blockBsvwBias_pos hm hα hu, blockBsvwBias_le_claim81 m n α u⟩,
    blockMainConstruct_samplingParam_atBsvw hm hn hu hsize,
    blockMainConstruct_proofParam_atBsvw hm hu hu1 hsize,
    fun _ ha => ⟨bsvwMainConstructConstant_cAlg hα ha, bsvwMainConstructConstant_cArm hα ha⟩⟩

/-- One BSVW constant for the low-degree test and all parameters.

There is `α > 0` such that Claim 8.1 holds at `α` (`Claim81At α`) and, for all `m, n, u` satisfying
the two size conditions of `blockMainConstruct_bsvwMargins`, the parameters derived from `α` satisfy
all of its numeric margins. The statement does not fix `ε = 1/100`, and it states the second size
condition `blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m` explicitly. -/
theorem exists_bsvwConstant_withGeneralParameters :
    ∃ α : ℝ, 0 < α ∧ Claim81At α ∧
      ∀ {m n : ℕ} {u : ℝ}, 0 < m → 0 < n → 0 < u → u ≤ 1 →
        (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) →
        blockBsvwHeightThreshold m α ≤ blockHeight m n + blockFieldExponent m →
        (0 < bsvwEpsilon α ∧ bsvwEpsilon α ≤ 1 / 100) ∧
          2 * (bsvwEpsilon α / 2 ^ 29) ≤ α ∧
          (m : ℝ) ≤ α * (Fintype.card (blockMainConstructField m n) : ℝ) /
            fieldBitSize (blockMainConstructField m n) ∧
          (0 < blockBsvwBias m n α u ∧
            blockBsvwBias m n α u ≤
              α / ((m : ℝ) * fieldBitSize (blockMainConstructField m n))) ∧
          419904 * (1 / (Fintype.card (blockMainConstructField m n) : ℝ) +
              blockBsvwBias m n α u) /
              ((u / 2) ^ 2 *
                ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m)) ≤
            (u / 2) / 12 ∧
          (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + blockBsvwBias m n α u) *
              (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (u / 2) / 12 ∧
          ∀ a : ℕ, 0 < a →
            (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a *
                ((bsvwEpsilon α / 2 ^ 28) / 8) ∧
              (12 : ℝ) ≤ (bsvwMainConstructConstant α : ℝ) * spielmanRobustFactor a *
                (1 / 32 : ℝ) := by
  obtain ⟨α, hα, hclaim⟩ := exists_claim81At
  exact ⟨α, hα, hclaim, fun hm hn hu hu1 hsize hheight =>
    blockMainConstruct_bsvwMargins hm hn hα hu hu1 hsize hheight⟩

/-! ### 6. The AGHP seed set at the smaller bias

`exists_generalDimension_canonicalLineSampler_of_aghpSeedFits` builds the AGHP direction family at
Theorem B.4's bias `α/N` (`N = m·log₂|F|`), with a seed set of size `4·(N²/α + 1)²`. The
general-dimensional construction needs the smaller bias `blockBsvwBias`, so the seed set is larger;
this section shows that it still fits in `F^m` past a threshold depending only on `m`, `α` and
`u = γδ`. The seed set at `λ = blockBsvwBias` has size at most
`4·(N²·(1/generalSamplingBias m u + 1/α) + 1)²`, a fixed polynomial in `N`, against `|F^m| = 2^N`
points. It has `Θ((m·log₂|F|)⁴/α²)` elements, which is `polylog(n)`, so the sampler uses
`O(log log n + log(1/α))` random bits: within Theorem 3.1's randomness bound, but not constant. -/

/-- `N/min a b ≤ N/a + N/b`: taking the smaller of two biases at most adds the two seed-set
costs. -/
theorem div_min_le_add {N a b : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hb : 0 < b) :
    N / min a b ≤ N / a + N / b := by
  have hda : (0 : ℝ) ≤ N / a := by positivity
  have hdb : (0 : ℝ) ≤ N / b := by positivity
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- The `𝔽₂`-bit length `m · log₂|F|` of the ambient space `F^m` over
`blockMainConstructField m n`. -/
def blockBsvwFieldBits (m n : ℕ) : ℕ := m * (blockHeight m n + blockFieldExponent m)

theorem blockBsvwFieldBits_cast (m n : ℕ) :
    ((blockBsvwFieldBits m n : ℕ) : ℝ) =
      (m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ) := by
  unfold blockBsvwFieldBits
  push_cast
  ring

/-- `|F^m| = 2^{blockBsvwFieldBits m n}`. -/
theorem blockMainConstructField_card_pi (m n : ℕ) :
    ((Fintype.card (Fin m → blockMainConstructField m n) : ℕ) : ℝ) =
      (2 : ℝ) ^ blockBsvwFieldBits m n := by
  unfold blockBsvwFieldBits
  rw [Fintype.card_fun, blockMainConstructField_card, Fintype.card_fin]
  push_cast
  rw [← pow_mul]
  ring_nf

/-- The seed-set cost of the smaller bias.

`N/blockBsvwBias ≤ N/generalSamplingBias + N²/α`: the Claim 8.5 constraint contributes a term
linear in `N` and the Claim 8.1 constraint the quadratic term `N²/α`. Squaring gives the seed-set
size `Θ(N⁴/α²) = Θ((m·log₂|F|)⁴/α²)` stated in §6. -/
theorem blockBsvwFieldBits_div_bias_le {m n : ℕ} {α u : ℝ} (hm : 0 < m) (hα : 0 < α) (hu : 0 < u) :
    ((blockBsvwFieldBits m n : ℕ) : ℝ) / blockBsvwBias m n α u ≤
      ((blockBsvwFieldBits m n : ℕ) : ℝ) / generalSamplingBias m u +
        ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / α := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbit := blockFieldBitSize_pos m n
  have hNpos : (0 : ℝ) < ((blockBsvwFieldBits m n : ℕ) : ℝ) := by
    rw [blockBsvwFieldBits_cast]
    positivity
  have hclaim81 : (0 : ℝ) < α / ((m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ)) := by
    positivity
  have hstep := div_min_le_add (N := ((blockBsvwFieldBits m n : ℕ) : ℝ))
    (a := generalSamplingBias m u)
    (b := α / ((m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ)))
    hNpos.le (generalSamplingBias_pos hu) hclaim81
  have hsecond : ((blockBsvwFieldBits m n : ℕ) : ℝ) /
      (α / ((m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ))) =
      ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / α := by
    rw [blockBsvwFieldBits_cast]
    field_simp
  rw [hsecond] at hstep
  exact hstep

/-- The rate `1/(1/generalSamplingBias m u + 1/α)` with which `N/blockBsvwBias` is bounded by
`N²/rate`. -/
def blockBsvwSeedRate (m : ℕ) (α u : ℝ) : ℝ := 1 / (1 / generalSamplingBias m u + 1 / α)

theorem blockBsvwSeedRate_pos {m : ℕ} {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    0 < blockBsvwSeedRate m α u := by
  have h := generalSamplingBias_pos (m := m) hu
  unfold blockBsvwSeedRate
  positivity

/-- `N/blockBsvwBias ≤ N²/blockBsvwSeedRate` once `1 ≤ N`: the seed set at the smaller bias has the
shape that `exists_threshold_aghpSeedFits` handles, with `α` replaced by `blockBsvwSeedRate`. -/
theorem blockBsvwFieldBits_div_bias_le_sq {m n : ℕ} {α u : ℝ} (hm : 0 < m) (hα : 0 < α) (hu : 0 < u)
    (hN : (1 : ℝ) ≤ ((blockBsvwFieldBits m n : ℕ) : ℝ)) :
    ((blockBsvwFieldBits m n : ℕ) : ℝ) / blockBsvwBias m n α u ≤
      ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / blockBsvwSeedRate m α u := by
  have hg := generalSamplingBias_pos (m := m) hu
  have hstep := blockBsvwFieldBits_div_bias_le (n := n) hm hα hu
  have hlin : ((blockBsvwFieldBits m n : ℕ) : ℝ) / generalSamplingBias m u ≤
      ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / generalSamplingBias m u := by
    apply div_le_div_of_nonneg_right ?_ hg.le
    nlinarith
  have hrw : ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / blockBsvwSeedRate m α u =
      ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / generalSamplingBias m u +
        ((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / α := by
    unfold blockBsvwSeedRate
    field_simp
  rw [hrw]
  linarith

/-- The AGHP seed set fits at the smaller bias.

For every `m, α, u` there is a bit-length threshold `N₀` such that for `N = blockBsvwFieldBits m n`
with `N₀ ≤ N` and `1 ≤ N`, the AGHP seed-set size `4·(N/λ + 1)²` at `λ = blockBsvwBias m n α u` is
less than `|F^m|`. This is the `hlarge` hypothesis of
`exists_generalDimension_canonicalLineSampler`, so the AGHP family provides a direction family
meeting both the Claim 8.5 and the Claim 8.1 bias constraints. -/
theorem exists_threshold_blockBsvwSeedFits {m : ℕ} {α u : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hu : 0 < u) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ blockBsvwFieldBits m n → 1 ≤ blockBsvwFieldBits m n →
      4 * (((blockBsvwFieldBits m n : ℕ) : ℝ) / blockBsvwBias m n α u + 1) ^ 2 <
        ((Fintype.card (Fin m → blockMainConstructField m n) : ℕ) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_aghpSeedFits (blockBsvwSeedRate m α u)
    (blockBsvwSeedRate_pos hα hu)
  refine ⟨N₀, fun n hn hn1 => ?_⟩
  have hN1 : (1 : ℝ) ≤ ((blockBsvwFieldBits m n : ℕ) : ℝ) := by exact_mod_cast hn1
  have hbias := blockBsvwFieldBits_div_bias_le_sq (n := n) hm hα hu hN1
  have hpos : (0 : ℝ) ≤ ((blockBsvwFieldBits m n : ℕ) : ℝ) / blockBsvwBias m n α u := by
    have := blockBsvwBias_pos (n := n) hm hα hu
    positivity
  have hmono : 4 * (((blockBsvwFieldBits m n : ℕ) : ℝ) / blockBsvwBias m n α u + 1) ^ 2 ≤
      4 * (((blockBsvwFieldBits m n : ℕ) : ℝ) ^ 2 / blockBsvwSeedRate m α u + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) (add_le_add_right hbias 1) 2
    linarith
  have hfits := hN₀ (blockBsvwFieldBits m n) hn
  rw [blockMainConstructField_card_pi]
  linarith

/-- The AGHP direction family at the smaller bias, over the general-dimensional field.

If the seed-set size `4·(N/λ + 1)²` at `λ = blockBsvwBias` is less than `|F^{k+1}|`, there is a
family of nonzero directions, with pivots, that is `λ`-biased and has fewer than `4·(N/λ + 1)²`
members, where `N = blockBsvwFieldBits (k + 1) n = (k + 1)·log₂|F|`. This is
`exists_generalDimension_canonicalLineSampler` at `λ = blockBsvwBias`; by
`blockBsvwFieldBits_div_bias_le` the size is `O((m·log₂|F|)⁴/α²)`, i.e. `polylog(n)` seeds and
`O(log log n + log(1/α))` random bits. -/
theorem exists_blockBsvw_canonicalLineSampler {k n : ℕ} {α u : ℝ} (hα : 0 < α) (hu : 0 < u)
    (hfits :
      4 * (((blockBsvwFieldBits (k + 1) n : ℕ) : ℝ) / blockBsvwBias (k + 1) n α u + 1) ^ 2 <
        ((Fintype.card (Fin (k + 1) → blockMainConstructField (k + 1) n) : ℕ) : ℝ)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
        (direction : Y → (Fin (k + 1) → blockMainConstructField (k + 1) n))
        (pivot : Y → Fin (k + 1)),
      (∀ y : Y, direction y ≠ 0) ∧
      (∀ y : Y, direction y (pivot y) ≠ 0) ∧
      PCP.BGHSV04.finiteFieldSmallBias (F := blockMainConstructField (k + 1) n) direction
        (blockBsvwBias (k + 1) n α u) ∧
      ((Fintype.card Y : ℕ) : ℝ) <
        4 * (((blockBsvwFieldBits (k + 1) n : ℕ) : ℝ) /
          blockBsvwBias (k + 1) n α u + 1) ^ 2 := by
  have hfin : (k + 1) * Module.finrank (ZMod 2) (blockMainConstructField (k + 1) n) =
      blockBsvwFieldBits (k + 1) n := by
    rw [blockMainConstructField_finrank]
    rfl
  have hNpos : 0 < blockBsvwFieldBits (k + 1) n := by
    have := blockFieldExponent_pos (k + 1)
    unfold blockBsvwFieldBits
    have hpos : 0 < blockHeight (k + 1) n + blockFieldExponent (k + 1) := by omega
    exact Nat.mul_pos (by omega) hpos
  have hN : 0 < (k + 1) * Module.finrank (ZMod 2) (blockMainConstructField (k + 1) n) := by
    rw [hfin]
    exact hNpos
  have hlambda : 0 < blockBsvwBias (k + 1) n α u := blockBsvwBias_pos (by omega) hα hu
  have hlarge :
      4 * ((((k + 1) * Module.finrank (ZMod 2) (blockMainConstructField (k + 1) n) : ℕ) : ℝ) /
        blockBsvwBias (k + 1) n α u + 1) ^ 2 <
        (Fintype.card (Fin (k + 1) → blockMainConstructField (k + 1) n) : ℕ) := by
    rw [hfin]
    exact hfits
  have hres := exists_generalDimension_canonicalLineSampler
    (F := blockMainConstructField (k + 1) n) (n := k)
    (lambda := blockBsvwBias (k + 1) n α u) hN hlambda hlarge
  rw [hfin] at hres
  exact hres

end

end
end PCP.BGHSV04
