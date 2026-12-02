import PCP.BGHSV04.General.Parameters.ConstantAbsorption
import PCP.BGHSV04.General.Parameters.Field
import PCP.BGHSV04.MainConstruct.Parameters

/-!
# Parameter margins for the general-`m` Main Construct

`PCP.BGHSV04.MainConstruct.Parameters` selects every parameter of the `m = 1` proof of
Theorem 3.1 and discharges its numeric side conditions. Two of those discharges are specific to
`m = 1` and are redone here for general ambient dimension `m`:

1. The algebraic side condition of `mainConstructConstant` is
   `12 ≤ c · spielmanRobustFactor · (8ε/7)`. The general-`m` threshold
   `bundledPhysicalGeneralBaseRobustThreshold` uses the Low-Degree bound `ε / 2^28` from the
   Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW) low-degree test against a proof-side carrier ratio
   `8`, so its side condition is `12 ≤ c · spielmanRobustFactor · ((ε / 2^28) / 8)`
   (`bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness`). At `ε = 1/100` this is
   `c · spielmanRobustFactor ≥ 12 · 100 · 2^31 = 2576980377600`, whereas
   `mainConstructConstant_mul_factor` gives only `1050`. The `m = 1` constant does not suffice
   (`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement`, under a mild lower bound on
   `spielmanRobustFactorLowerBound`); `generalMainConstructConstant` is the general-`m` constant.

2. `mainConstruct_samplingParam` discharges the Claim 8.5 condition `hparam` from
   `5038848 · (1 + λ|F|) ≤ samplingDelta³ · n`, using `λ|F| ≤ 2` for the `m = 1` field family and
   the `m = 1` density `μ = n/|F|`. At general `m` the density is `μ = n/|F|^m` and the bias of the
   Alon–Goldreich–Håstad–Peralta (AGHP) small-bias generator is of constant order, so
   `generalSamplingParam_of_bias_le` asks instead for `1/|F|` and `λ` each to be below
   `samplingDelta³·μ/10077696`. The field-side half depends on the concrete field, and this file
   proves it: over `blockMainConstructField m n` it is equivalent to

   `10077696 · |F|^{m-1} ≤ samplingDelta³ · n`,

   which holds exactly when the block height satisfies

   `generalSizeConstant m ≤ (γδ)³ · 2^{blockHeight m n}`,

   i.e. `n^{1/m} ≥ C_m/(γδ)³`. This is the hypothesis `n^{1/m} ≥ m^{cm}/(γδ)³` of the paper's
   Theorem 3.1, not the `m = 1` condition `c ≤ (γδ)³·n`.

The remaining field-size margins are also checked here: the degree exponent
`blockFieldExponent m` (`= 14 + ⌈log₂ m⌉`) is large enough for the repair-degree condition
(`blockMainConstruct_repairBound`), for Claim 8.1's `5d ≤ |F|`
(`blockMainConstruct_lineDegree_le`), and for the proof-side sampling condition
(`blockMainConstruct_proofParamField`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

open scoped BigOperators

noncomputable section

/-! ### 1. The general-`m` universal constant -/

/-- The algebraic side condition of
`bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness` at `ε = 1/100`, cleared of its
denominator: `12 / ((1/100) / 2^28 / 8) = 12 · 100 · 2^31`.

The `m = 1` analogue is the literal `1050` of `mainConstructConstant_mul_factor`. The ratio
`2576980377600 / 1050 ≈ 2.45 · 10^9` comes from the BSVW low-degree bound (`8ε`-farness gives only
line distance `2ε` at `εLD = ε/2^29`) together with the extra Zero-Propagation line
(`7|F| → 8|F|` on the proof-side carrier). -/
def generalAlgebraicRequirement : ℕ := 2576980377600

/-- **The universal constant of Theorem 3.1 for general `m`:**
`generalAlgebraicRequirement + ⌈generalAlgebraicRequirement / spielmanRobustFactorLowerBound⌉₊`.

It has the shape of the `m = 1` constant
`mainConstructConstant = 200000000 + ⌈1050 / spielmanRobustFactorLowerBound⌉₊`, with `1050`
replaced by `generalAlgebraicRequirement`. At general `m` the Claim 8.5 sampling budget is not
discharged from a bound of the form `c ≤ (γδ)³·n` (see §3 below), so it places no condition on
this constant. -/
def generalMainConstructConstant : ℕ :=
  generalAlgebraicRequirement +
    ⌈(generalAlgebraicRequirement : ℝ) / spielmanRobustFactorLowerBound⌉₊

theorem generalMainConstructConstant_pos : 0 < generalMainConstructConstant := by
  unfold generalMainConstructConstant generalAlgebraicRequirement
  omega

/-- The general-`m` constant dominates `generalAlgebraicRequirement / spielmanRobustFactor a` for
every positive block size `a`. This is the general-`m` analogue of
`mainConstructConstant_mul_factor`. -/
theorem generalMainConstructConstant_mul_factor {a : ℕ} (ha : 0 < a) :
    (generalAlgebraicRequirement : ℝ) ≤
      (generalMainConstructConstant : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : (generalAlgebraicRequirement : ℝ) / spielmanRobustFactorLowerBound ≤
      (⌈(generalAlgebraicRequirement : ℝ) / spielmanRobustFactorLowerBound⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hle : (⌈(generalAlgebraicRequirement : ℝ) / spielmanRobustFactorLowerBound⌉₊ : ℝ) ≤
      (generalMainConstructConstant : ℝ) := by
    unfold generalMainConstructConstant
    exact_mod_cast Nat.le_add_left _ generalAlgebraicRequirement
  have hstep : (generalAlgebraicRequirement : ℝ) / spielmanRobustFactorLowerBound ≤
      (generalMainConstructConstant : ℝ) := le_trans hceil hle
  have h1 : (generalAlgebraicRequirement : ℝ) ≤
      (generalMainConstructConstant : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hstep
    exact hstep
  have hcpos : (0 : ℝ) ≤ (generalMainConstructConstant : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-- The `hcAlg` side condition of `bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness`
at `ε = 1/100`. The `m = 1` analogue is `mainConstruct_cAlg`, whose right-hand side is `8ε/7`. -/
theorem generalMainConstruct_cAlg {C fac : ℝ}
    (h : (generalAlgebraicRequirement : ℝ) ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (((1 / 100 : ℝ) / 2 ^ 28) / 8) := by
  have hreq : ((generalAlgebraicRequirement : ℕ) : ℝ) = 2576980377600 := by
    unfold generalAlgebraicRequirement
    norm_num
  rw [hreq] at h
  have hrw : C * fac * (((1 / 100 : ℝ) / 2 ^ 28) / 8) = C * fac / 214748364800 := by
    norm_num
    ring
  rw [hrw, le_div_iff₀ (by norm_num : (0:ℝ) < 214748364800)]
  linarith

/-- The `hcArm` side condition of
`bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness`, unchanged from the `m = 1`
chain's `mainConstruct_cArm` but discharged from the larger general-`m` requirement. -/
theorem generalMainConstruct_cArm {C fac : ℝ}
    (h : (generalAlgebraicRequirement : ℝ) ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (1 / 32 : ℝ) := by
  have hreq : ((generalAlgebraicRequirement : ℕ) : ℝ) = 2576980377600 := by
    unfold generalAlgebraicRequirement
    norm_num
  rw [hreq] at h
  linarith

/-- **The `m = 1` universal constant does not satisfy the general-`m` algebraic side condition.**

`spielmanRobustFactor a ≤ 1` always, so `mainConstructConstant · spielmanRobustFactor a` is at most
`mainConstructConstant = 200000000 + ⌈1050 / spielmanRobustFactorLowerBound⌉₊`. Under the mild
assumption `spielmanRobustFactorLowerBound ≥ 1/1000` this is at most `201050000`, far below
`generalAlgebraicRequirement = 2576980377600`. Hence the constant is redefined at general `m` as
`generalMainConstructConstant`. -/
theorem mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement
    (hlb : (1 : ℝ) / 1000 ≤ spielmanRobustFactorLowerBound) (a : ℕ) :
    (mainConstructConstant : ℝ) * spielmanRobustFactor a <
      (generalAlgebraicRequirement : ℝ) := by
  have hlb0 : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hceilbound : ⌈(1050 : ℝ) / spielmanRobustFactorLowerBound⌉₊ ≤ 1050000 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hlb0]
    push_cast
    linarith
  have hcnat : mainConstructConstant ≤ 201050000 := by
    unfold mainConstructConstant
    omega
  have hc : (mainConstructConstant : ℝ) ≤ 201050000 := by exact_mod_cast hcnat
  have hfac1 : spielmanRobustFactor a ≤ 1 := spielmanRobustFactor_le_one
  have hfac0 : 0 ≤ spielmanRobustFactor a := spielmanRobustFactor_nonneg
  have hc0 : (0 : ℝ) ≤ (mainConstructConstant : ℝ) := by positivity
  have hreq : ((generalAlgebraicRequirement : ℕ) : ℝ) = 2576980377600 := by
    unfold generalAlgebraicRequirement
    norm_num
  rw [hreq]
  nlinarith

/-! ### 2. The degree margins over `blockMainConstructField`

The exponent `blockFieldExponent m = 14 + ⌈log₂ m⌉` is chosen for `blockMainConstruct_rootBound`.
The three other field-size side conditions of `PCP.BGHSV04.MainConstruct.Parameters` are checked
here against it; none needs a larger exponent. -/

/-- **The Claim 8.5 repair-degree condition at general `m`.**

At `m = 1` this is `mainConstruct_degreeBound`: `(P + 1)/(16384·P) ≤ 1/6` with `P = |H|` and repair
degree `|H|`. At general `m` the repair polynomial has total degree `m·|H|`, and the field has
size `2^{blockFieldExponent m}·|H|` with `2^{blockFieldExponent m} ≥ 16384·m`, so the ratio is at
most `(m + 1)/(16384·m) ≤ 1/8192`. No larger exponent is needed. -/
theorem blockMainConstruct_repairBound {m : ℕ} (hm : 0 < m) {P : ℝ} (hP : 1 ≤ P) :
    ((m : ℝ) * P + 1) / (((2 ^ blockFieldExponent m : ℕ) : ℝ) * P) ≤ 1 / 6 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : (16384 : ℝ) * (m : ℝ) ≤ ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by
    exact_mod_cast pow_blockFieldExponent_ge m
  have hPpos : (0 : ℝ) < P := by linarith
  have hden : (0 : ℝ) < ((2 ^ blockFieldExponent m : ℕ) : ℝ) * P := by
    have h1 : (0 : ℝ) < ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by nlinarith
    positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith [hpow, hPpos, hmR]

/-- **Claim 8.1's field-size condition `5 · d ≤ |F|` at general `m`.**

`exists_claim81_lowDegreeTestConstant_of_codeFarness` needs `5·d ≤ |F|` for the line degree
`d`. For the §8.2 constraint of total degree `117·m·|H|` the line degree is `d = 117·|H|`, so the
requirement is `585·|H| ≤ |F| = 2^{blockFieldExponent m}·|H|`, which holds with a factor of `28`
to spare since `2^{blockFieldExponent m} ≥ 16384·m ≥ 16384`. No larger exponent is needed. -/
theorem blockMainConstruct_lineDegree_le {m : ℕ} (hm : 0 < m) (n : ℕ) :
    5 * (117 * 2 ^ blockHeight m n) ≤ Fintype.card (blockMainConstructField m n) := by
  have hcard := blockMainConstructField_card m n
  have hQ := pow_blockFieldExponent_ge m
  have hsplit : (2 : ℕ) ^ (blockHeight m n + blockFieldExponent m) =
      2 ^ blockFieldExponent m * 2 ^ blockHeight m n := by
    rw [pow_add]
    ring
  have h585 : 585 ≤ 2 ^ blockFieldExponent m := by omega
  have hmul : 585 * 2 ^ blockHeight m n ≤ 2 ^ blockFieldExponent m * 2 ^ blockHeight m n :=
    Nat.mul_le_mul_right _ h585
  rw [hcard, hsplit]
  omega

/-! ### 3. The Claim-8.5 sampling margin over `blockMainConstructField`

The general-`m` sampling condition is `generalSamplingParam_of_bias_le`: both `1/|F|` and the AGHP
bias `λ` must lie below `samplingDelta³·μ/10077696`, with `μ = K/|F|^m` the *global* input-location
density.  The field-side half is the one that depends on the concrete field. -/

/-- The general-`m` size constant: `8868372480 · 2^m · (2^{blockFieldExponent m})^{m-1}`.

`8868372480 = 8 · 110 · 10077696` collects the cube-scaling `samplingDelta = γδ/2` (the `8`), the
slack between the padded node count `5(3n+19)` and `15n` (the `110`), and the Claim-8.5 composite
`a²·b = 648²·12` (the `10077696 = 2·419904·12`).  With `2^{blockFieldExponent m} < 32768·m` this is
`2^{O(m)}·m^{m-1}`, matching the paper's `m^{cm}`. -/
def generalSizeConstant (m : ℕ) : ℕ :=
  8868372480 * 2 ^ m * (2 ^ blockFieldExponent m) ^ (m - 1)

/-- The purely real core of the sampling margin: with `|F| = Q·H`, a block-height bound
`H^{m} ≤ 2^{m}·110·n` and the size hypothesis `8868372480·2^m·Q^{m-1} ≤ u³·H`, the field power
`|F|^{m-1}` is small enough for the Claim-8.5 budget at `samplingDelta = u/2`. -/
theorem generalSampling_core {Q H nR u : ℝ} {k : ℕ}
    (hQ : 0 < Q) (hH : 0 < H) (hn : 1 ≤ nR)
    (hHpow : H ^ (k + 1) ≤ 2 ^ (k + 1) * (110 * nR))
    (hsize : 8868372480 * 2 ^ (k + 1) * Q ^ k ≤ u ^ 3 * H) :
    10077696 * (Q * H) ^ k ≤ (u / 2) ^ 3 * nR := by
  have hQk : (0 : ℝ) < Q ^ k := pow_pos hQ k
  have hsplit : (Q * H) ^ k = Q ^ k * H ^ k := mul_pow Q H k
  have h1 : H ^ k * H ≤ 2 ^ (k + 1) * (110 * nR) := by
    rw [← pow_succ]
    exact hHpow
  have h2 : 10077696 * (Q ^ k * H ^ k) * H ≤
      10077696 * Q ^ k * (2 ^ (k + 1) * (110 * nR)) := by
    have hstep := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 10077696 * Q ^ k)
    calc 10077696 * (Q ^ k * H ^ k) * H = 10077696 * Q ^ k * (H ^ k * H) := by ring
      _ ≤ 10077696 * Q ^ k * (2 ^ (k + 1) * (110 * nR)) := hstep
  have h4 : (2 : ℝ) ^ (k + 1) * Q ^ k ≤ u ^ 3 * H / 8868372480 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8868372480)]
    linarith
  have h5 : 1108546560 * nR * ((2 : ℝ) ^ (k + 1) * Q ^ k) ≤
      1108546560 * nR * (u ^ 3 * H / 8868372480) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : 1108546560 * nR * (u ^ 3 * H / 8868372480) = (u / 2) ^ 3 * nR * H := by ring
  have h3 : 10077696 * Q ^ k * ((2 : ℝ) ^ (k + 1) * (110 * nR)) =
      1108546560 * nR * ((2 : ℝ) ^ (k + 1) * Q ^ k) := by ring
  have hfinal : 10077696 * (Q * H) ^ k * H ≤ (u / 2) ^ 3 * nR * H := by
    rw [hsplit]
    linarith
  exact le_of_mul_le_mul_right hfinal hH

/-- The field-side Claim 8.5 budget in the form used by `generalSamplingParam_of_bias_le`:
`10077696·|F|^k ≤ samplingDelta³·K` is exactly `1/|F| ≤ samplingDelta³·μ/10077696` at the global
density `μ = K/|F|^{k+1}`. -/
theorem generalSampling_field_of_pow_le {Fc sd nR : ℝ} {k : ℕ} (hFc : 0 < Fc)
    (h : 10077696 * Fc ^ k ≤ sd ^ 3 * nR) :
    1 / Fc ≤ sd ^ 3 * (nR / Fc ^ (k + 1)) / 10077696 := by
  have hpk : (0 : ℝ) < Fc ^ k := pow_pos hFc k
  have hrw : sd ^ 3 * (nR / Fc ^ (k + 1)) / 10077696
      = (sd ^ 3 * nR / (10077696 * Fc ^ k)) / Fc := by
    rw [pow_succ]
    field_simp
    ring
  rw [hrw, div_le_div_iff_of_pos_right hFc, le_div_iff₀ (by positivity)]
  linarith

/-- **The general-`m` field satisfies the field-side Claim 8.5 budget.**

Over `blockMainConstructField m n`, the size hypothesis

`generalSizeConstant m ≤ u³ · 2^{blockHeight m n}`  (`u = γδ`),

a discretized form of the paper's `n^{1/m} ≥ m^{cm}/(γδ)³`, gives
`10077696 · |F|^{m-1} ≤ (u/2)³ · n`.

The hypothesis bounds `2^{blockHeight m n} ≈ n^{1/m}` from below, not `n`. The `m = 1` condition
`mainConstructConstant ≤ (γδ)³·n` corresponds to the case `m = 1` and is not the general form. -/
theorem blockMainConstruct_sampling_pow_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ}
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    10077696 * (Fintype.card (blockMainConstructField m n) : ℝ) ^ (m - 1) ≤
      (u / 2) ^ 3 * (n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set Q : ℝ := ((2 ^ blockFieldExponent (k + 1) : ℕ) : ℝ) with hQdef
  set H : ℝ := ((2 ^ blockHeight (k + 1) n : ℕ) : ℝ) with hHdef
  have hQpos : (0 : ℝ) < Q := by
    rw [hQdef]
    exact_mod_cast Nat.two_pow_pos _
  have hHpos : (0 : ℝ) < H := by
    rw [hHdef]
    exact_mod_cast Nat.two_pow_pos _
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard : (Fintype.card (blockMainConstructField (k + 1) n) : ℝ) = Q * H := by
    rw [blockMainConstructField_card, hQdef, hHdef]
    push_cast
    rw [pow_add]
    ring
  -- the block-height bound, cast to `ℝ` and relaxed to `110 · n`
  have hblock := pow_blockHeight_pow_lt hm n
  have hblockR : H ^ (k + 1) ≤ 2 ^ (k + 1) * (110 * (n : ℝ)) := by
    have hcast : H ^ (k + 1) ≤ ((2 : ℝ)) ^ (k + 1) * (5 * (3 * (n : ℝ) + 19)) := by
      have := (Nat.cast_le (α := ℝ)).2 hblock.le
      rw [hHdef]
      push_cast at this ⊢
      linarith
    have hpow2 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hstep : (5 : ℝ) * (3 * (n : ℝ) + 19) ≤ 110 * (n : ℝ) := by linarith
    calc H ^ (k + 1) ≤ 2 ^ (k + 1) * (5 * (3 * (n : ℝ) + 19)) := hcast
      _ ≤ 2 ^ (k + 1) * (110 * (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hpow2.le
  -- the size hypothesis, cast to `ℝ`
  have hsizeR : 8868372480 * 2 ^ (k + 1) * Q ^ k ≤ u ^ 3 * H := by
    have hcast : ((generalSizeConstant (k + 1) : ℕ) : ℝ) =
        8868372480 * 2 ^ (k + 1) * Q ^ k := by
      unfold generalSizeConstant
      rw [hQdef]
      push_cast
      ring
    rw [hcast] at hsize
    exact hsize
  have hcore := generalSampling_core (Q := Q) (H := H) (nR := (n : ℝ)) (u := u) (k := k)
    hQpos hHpos hnR hblockR hsizeR
  rw [hcard]
  simpa using hcore

/-! #### The bias side: an explicit admissible AGHP parameter

The other half of `generalSamplingParam_of_bias_le` constrains the sampler, not the field:
`λ ≤ samplingDelta³·μ/10077696`. Since `μ = n/|F|^m` is bounded below by a constant depending only
on `m` (`blockMainConstructField` is chosen so that `|F|^m = Θ_m(n)`), this constraint is
`λ ≤ Θ_m((γδ)³)`, independent of `n`, and the AGHP family of `PCP.BGHSV04.Claim85.AGHPBinary`
attains any positive `λ` with a seed set of size `O((m·log₂|F|/λ)²)`. `generalSamplingBias` is an
explicit admissible value. -/
/-- The explicit AGHP bias `u³ / (8868372480 · (2 · 2^{blockFieldExponent m})^m)`, independent
of `n`. -/
def generalSamplingBias (m : ℕ) (u : ℝ) : ℝ :=
  u ^ 3 / (8868372480 * (2 * ((2 ^ blockFieldExponent m : ℕ) : ℝ)) ^ m)

theorem generalSamplingBias_pos {m : ℕ} {u : ℝ} (hu : 0 < u) : 0 < generalSamplingBias m u := by
  unfold generalSamplingBias
  have hQ : (0 : ℝ) < ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by
    exact_mod_cast Nat.two_pow_pos _
  positivity

/-- The real core of the bias margin: at the global density `μ = nR/(Q·H)^m` with
`H^m ≤ 2^m·110·nR`, the explicit value `u³/(8868372480·(2Q)^m)` is inside the Claim-8.5 budget. -/
theorem generalSamplingBias_core {Q H nR u : ℝ} {m : ℕ}
    (hQ : 0 < Q) (hH : 0 < H) (hu : 0 < u)
    (hHpow : H ^ m ≤ 2 ^ m * (110 * nR)) :
    u ^ 3 / (8868372480 * (2 * Q) ^ m) ≤ (u / 2) ^ 3 * (nR / (Q * H) ^ m) / 10077696 := by
  have hQm : (0 : ℝ) < Q ^ m := pow_pos hQ m
  have hHm : (0 : ℝ) < H ^ m := pow_pos hH m
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hu3 : (0 : ℝ) < u ^ 3 := by positivity
  have hlhs : u ^ 3 / (8868372480 * (2 * Q) ^ m) =
      u ^ 3 / (8868372480 * (2 ^ m * Q ^ m)) := by
    rw [mul_pow]
  have hrhs : (u / 2) ^ 3 * (nR / (Q * H) ^ m) / 10077696
      = u ^ 3 * nR / (80621568 * (Q ^ m * H ^ m)) := by
    rw [mul_pow]
    field_simp
    ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hHpow
    (by positivity : (0 : ℝ) ≤ u ^ 3 * 80621568 * Q ^ m)]

/-- **`generalSamplingBias` is an admissible AGHP bias over the concrete field.**

This gives the bias-side hypothesis of `blockMainConstruct_samplingParam` at an explicit value
independent of `n`, so the general-`m` Claim 8.5 sampling condition reduces to the size hypothesis
on `2^{blockHeight m n}`. -/
theorem blockMainConstruct_samplingBias_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ}
    (hu : 0 < u) :
    generalSamplingBias m u ≤
      (u / 2) ^ 3 *
        ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m) / 10077696 := by
  set Q : ℝ := ((2 ^ blockFieldExponent m : ℕ) : ℝ) with hQdef
  set H : ℝ := ((2 ^ blockHeight m n : ℕ) : ℝ) with hHdef
  have hQpos : (0 : ℝ) < Q := by
    rw [hQdef]
    exact_mod_cast Nat.two_pow_pos _
  have hHpos : (0 : ℝ) < H := by
    rw [hHdef]
    exact_mod_cast Nat.two_pow_pos _
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard : (Fintype.card (blockMainConstructField m n) : ℝ) = Q * H := by
    rw [blockMainConstructField_card, hQdef, hHdef]
    push_cast
    rw [pow_add]
    ring
  have hblock := pow_blockHeight_pow_lt hm n
  have hblockR : H ^ m ≤ 2 ^ m * (110 * (n : ℝ)) := by
    have hcast : H ^ m ≤ ((2 : ℝ)) ^ m * (5 * (3 * (n : ℝ) + 19)) := by
      have := (Nat.cast_le (α := ℝ)).2 hblock.le
      rw [hHdef]
      push_cast at this ⊢
      linarith
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep : (5 : ℝ) * (3 * (n : ℝ) + 19) ≤ 110 * (n : ℝ) := by linarith
    calc H ^ m ≤ 2 ^ m * (5 * (3 * (n : ℝ) + 19)) := hcast
      _ ≤ 2 ^ m * (110 * (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hpow2.le
  rw [hcard]
  exact generalSamplingBias_core (Q := Q) (H := H) (nR := (n : ℝ)) (u := u) (m := m)
    hQpos hHpos hu hblockR

/-- **The Claim 8.5 sampling hypothesis `hparam` at general `m`, over the concrete field.**

The hypothesis is the one of `eventProb_proximityInputSlot_natCard_lt_le_of_smallBias`, whose
`hparam` is `419904·(1/|F| + λ)/(samplingDelta²·μ) ≤ samplingDelta/12` at `μ = K/|F|^m`. The
field-side half follows from the size hypothesis; the bias-side half is a constraint on the AGHP
parameter `λ` and remains a hypothesis (at `m = 1` it is met by `λ = 1/(|F| - 1)`). -/
theorem blockMainConstruct_samplingParam {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u lam : ℝ}
    (hu : 0 < u)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ))
    (hbias : lam ≤ (u / 2) ^ 3 *
      ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m) / 10077696) :
    419904 * (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + lam) /
        ((u / 2) ^ 2 *
          ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m)) ≤ (u / 2) / 12 := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockMainConstructField m n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmu : (0 : ℝ) <
      (n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m := by positivity
  have hpow := blockMainConstruct_sampling_pow_le hm hn hsize
  have hfield : 1 / (Fintype.card (blockMainConstructField m n) : ℝ) ≤
      (u / 2) ^ 3 * ((n : ℝ) /
        (Fintype.card (blockMainConstructField m n) : ℝ) ^ m) / 10077696 := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    have hk' : k + 1 - 1 = k := by omega
    rw [hk'] at hpow
    exact generalSampling_field_of_pow_le (k := k) hFpos hpow
  exact generalSamplingParam_of_bias_le hmu (by linarith) hbias hfield

/-- **The general-`m` Claim 8.5 sampling condition, with every parameter fixed.**

Both halves of `generalSamplingParam_of_bias_le` hold: the field side from the size hypothesis,
the bias side at the explicit value `generalSamplingBias m (γδ)`. The only remaining hypothesis is
the size hypothesis, the paper's `n^{1/m} ≥ m^{cm}/(γδ)³`. -/
theorem blockMainConstruct_samplingParam_of_size {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ}
    (hu : 0 < u)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    419904 * (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + generalSamplingBias m u) /
        ((u / 2) ^ 2 *
          ((n : ℝ) / (Fintype.card (blockMainConstructField m n) : ℝ) ^ m)) ≤ (u / 2) / 12 :=
  blockMainConstruct_samplingParam hm hn hu hsize (blockMainConstruct_samplingBias_le hm hn hu)

/-- **The proof-side Claim 8.5 condition `hproof_param` at general `m`, over the concrete field.**

`generalProofParam_of_bias_le` needs `1/|F| ≤ samplingDelta/864`, i.e. `|F| ≥ 1728/u`. The size
hypothesis already forces `2^{blockHeight m n} ≥ 17736744960/u³ ≥ 17736744960/u` for `u ≤ 1`, and
`|F| = 2^{blockFieldExponent m}·2^{blockHeight m n}`, so the condition holds with a factor of over
`10^7` to spare without using the field exponent. -/
theorem blockMainConstruct_proofParamField {m n : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    1 / (Fintype.card (blockMainConstructField m n) : ℝ) ≤ (u / 2) / 864 := by
  have hHpos : (0 : ℝ) < ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    exact_mod_cast Nat.two_pow_pos _
  have hbase : (17736744960 : ℝ) ≤ (generalSizeConstant m : ℝ) := by
    have hnat : 17736744960 ≤ generalSizeConstant m := by
      unfold generalSizeConstant
      have h2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h1 : 1 ≤ (2 ^ blockFieldExponent m) ^ (m - 1) :=
        Nat.one_le_pow _ _ (Nat.two_pow_pos _)
      calc 17736744960 = 8868372480 * 2 * 1 := by norm_num
        _ ≤ 8868372480 * 2 ^ m * (2 ^ blockFieldExponent m) ^ (m - 1) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
    exact_mod_cast hnat
  have hcube : u ^ 3 ≤ u := by nlinarith [mul_pos hu hu, sq_nonneg u]
  have hH : (17736744960 : ℝ) ≤ u * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    have h1 : u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ) ≤ u * ((2 ^ blockHeight m n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hcube hHpos.le
    linarith
  have hcard : (Fintype.card (blockMainConstructField m n) : ℝ) =
      ((2 ^ blockFieldExponent m : ℕ) : ℝ) * ((2 ^ blockHeight m n : ℕ) : ℝ) := by
    rw [blockMainConstructField_card]
    push_cast
    rw [pow_add]
    ring
  have hQ : (1 : ℝ) ≤ ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  have hFbig : (1728 : ℝ) ≤ u * (Fintype.card (blockMainConstructField m n) : ℝ) := by
    rw [hcard]
    nlinarith
  have hFpos : (0 : ℝ) < (Fintype.card (blockMainConstructField m n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hgoal : (u / 2) / 864 = u / 1728 := by ring
  rw [hgoal, div_le_div_iff₀ hFpos (by norm_num : (0:ℝ) < 1728)]
  linarith

/-- The same explicit bias clears the proof-side budget `λ ≤ samplingDelta/864` of
`generalProofParam_of_bias_le`, with a factor of over `5 · 10^6` to spare. -/
theorem generalSamplingBias_le_proofParam {m : ℕ} {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    generalSamplingBias m u ≤ (u / 2) / 864 := by
  have hQ : (1 : ℝ) ≤ ((2 ^ blockFieldExponent m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  have hpow : (1 : ℝ) ≤ (2 * ((2 ^ blockFieldExponent m : ℕ) : ℝ)) ^ m :=
    one_le_pow₀ (by linarith)
  have hden : (8868372480 : ℝ) ≤
      8868372480 * (2 * ((2 ^ blockFieldExponent m : ℕ) : ℝ)) ^ m := by nlinarith
  have hcube : u ^ 3 ≤ u := by nlinarith [mul_pos hu hu, sq_nonneg u]
  have hgoal : (u / 2) / 864 = u / 1728 := by ring
  unfold generalSamplingBias
  rw [hgoal, div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 1728)]
  nlinarith

/-- **The general-`m` proof-side Claim 8.5 condition `hproof_param`, with every parameter
fixed**, from the size hypothesis alone. -/
theorem blockMainConstruct_proofParam_of_size {m n : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hsize : (generalSizeConstant m : ℝ) ≤ u ^ 3 * ((2 ^ blockHeight m n : ℕ) : ℝ)) :
    (1 / (Fintype.card (blockMainConstructField m n) : ℝ) + generalSamplingBias m u) *
        (1 / 4 : ℝ) / (1 / 12 : ℝ) ^ (2 : ℕ) ≤ (u / 2) / 12 :=
  generalProofParam_of_bias_le (generalSamplingBias_le_proofParam hu hu1)
    (blockMainConstruct_proofParamField hm hu hu1 hsize)

/-! ### 4. The Claim 8.1 side conditions and the BSVW constant

`exists_claim81_lowDegreeTestConstant_of_codeFarness` (`PCP.BGHSV04.LowDegree.TheoremB4`) has
three hypotheses involving the universal constant `α` of the BSVW low-degree test, which
`exists_bsvwLowDegreeTestConstant` provides only as `∃ α, 0 < α ∧ …`:

* the ambient-dimension condition `m ≤ α·|F| / log₂|F|`,
* the bias condition `λ ≤ α / (m · log₂|F|)`, and
* `2·εLD ≤ α`.

Since `α` is not an explicit number, none of these follows from the choice of field alone. They
are stated here in the form they take over `blockMainConstructField m n`, where
`log₂|F| = blockHeight m n + blockFieldExponent m` exactly. Consequences for the general-`m`
parameter selection:

* the low-degree parameter must satisfy `εLD ≤ α/2`, hence `ε = min (1/100) (α · 2^28)` rather
  than the `m = 1` value `ε = 1/100`, and `generalMainConstructConstant` (computed at
  `ε = 1/100`) must be replaced by the `ε`-dependent `12 · 2^31 / (ε · lowerBound)` when
  `α < 1/(100 · 2^28)`;
* the AGHP bias must be at most both `generalSamplingBias m (γδ)` (constant in `n`) and
  `α/(m·log₂|F|)` (decreasing like `1/log n`), so for large `n` the Claim 8.1 bound is the binding
  one and the AGHP seed set grows like `(m·log₂|F|)⁴/α²`: polylogarithmic in `n`, consistent with
  the paper's randomness bound, but not of constant size;
* the ambient-dimension condition needs `m·log₂|F| ≤ α·|F|`, i.e. a second lower bound on `n`, of
  the form `n ≥ C_m·(log n)^m/α^m` and depending on `α`, which the size hypothesis
  `generalSizeConstant m ≤ (γδ)³·2^{blockHeight m n}` does not imply. -/

/-- Over the general-`m` field the paper's `log|F|` is exactly the `𝔽₂`-dimension. -/
theorem blockMainConstructField_fieldBitSize (m n : ℕ) :
    fieldBitSize (blockMainConstructField m n) =
      ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ) := by
  unfold fieldBitSize
  rw [blockMainConstructField_card]
  push_cast
  rw [Real.logb_pow]
  simp

/-- **Claim 8.1's ambient-dimension condition over the concrete field.** It follows from
`m · (blockHeight m n + blockFieldExponent m) ≤ α · |F|`, a lower bound on `n` that depends on the
BSVW constant `α` and is not implied by the Claim 8.5 size hypothesis. -/
theorem blockMainConstruct_bsvwDimension_of_le {m n : ℕ} {α : ℝ}
    (h : (m : ℝ) * ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ) ≤
      α * (Fintype.card (blockMainConstructField m n) : ℝ)) :
    (m : ℝ) ≤ α * (Fintype.card (blockMainConstructField m n) : ℝ) /
      fieldBitSize (blockMainConstructField m n) := by
  have hbit : (0 : ℝ) < ((blockHeight m n + blockFieldExponent m : ℕ) : ℝ) := by
    have hpos : 0 < blockHeight m n + blockFieldExponent m := by
      have := blockFieldExponent_pos m
      omega
    exact_mod_cast hpos
  rw [blockMainConstructField_fieldBitSize, le_div_iff₀ hbit]
  linarith

/-! ### 5. The constant absorbs both general-`m` losses

With `c = generalMainConstructConstant` and `ε = 1/100` as at `m = 1`, the general-`m` dummy-free
threshold reaches the expected robustness `(1 - γ/3)²·δ` of Theorem 3.1. Both general-`m` losses,
the BSVW Low-Degree bound `ε/2^28` in place of `8ε` and the extra Zero-Propagation line
(`7|F| → 8|F|`), are absorbed by this constant. -/

/-- **The `2ε`-versus-`8ε` loss is absorbed by `generalMainConstructConstant`.**

This is `exists_rep_bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness` with
`ε = 1/100` and `c = generalMainConstructConstant`; the two algebraic side conditions are
discharged, so the remaining hypotheses are Theorem 3.1's `δ ≤ γ/c` and the carrier bounds. -/
theorem exists_rep_generalBaseRobustThreshold_ge_expectedRobustness_atConstant
    (K h bundleBits : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {samplingDelta δ γ : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hKC : K ≤ bundledPhysicalGeneralQueryCount F h + Fintype.card F)
    (hbundle : 0 < bundleBits)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hδγ : δ ≤ γ / (generalMainConstructConstant : ℝ)) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralBaseRobustThreshold rep K h bundleBits F (1 / 100)
          samplingDelta δ := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalMainConstructConstant : ℝ) := by
    exact_mod_cast generalMainConstructConstant_pos
  have hreq := generalMainConstructConstant_mul_factor (a := bundleBits) hbundle
  exact exists_rep_bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness
    K h bundleBits F hh hK hKC hγ0 hγ1 hδ0 hδ1 (by norm_num) le_rfl hsampling0 hsampling
    hfactor hc0 (generalMainConstruct_cAlg hreq) (generalMainConstruct_cArm hreq) hδγ

end

end
end PCP.BGHSV04
