import PCP.BGHSV04.General.Parameters.Field
import PCP.BGHSV04.General.FullCarrier.InputSlotShares
import PCP.BGHSV04.General.Parameters.ConstantAbsorption
import PCP.BGHSV04.General.Parameters.Margins

/-!
# The general-`m` Claim 8.5 sampling condition over the §6.2 field

`PCP.BGHSV04.General.FullCarrier.InputSlotShares` restates the §8.3 oracle-share analysis at
general ambient dimension: for all but a `sd/6` fraction of canonical lines the dummy-free five-way
threshold is at least Theorem 3.1's expected robustness.  Its two numeric hypotheses are stated over
an abstract field:

* `hparam`, the Claim 8.5 sampling condition
  `419904·(1/|F| + λ) / (sd²·μ) ≤ sd/12` with `μ = K/|F|^m` the global input-location density; and
* `hslotC`, `(1 + sd/648)·(K/|F|^{m-1}) ≤ 7|F| + h` (the proof-side position count of the
  general-`m` local view), which says the input side of a typical line does not outweigh the proof
  side.

This file checks both over `blockMainConstructField m n` and makes the sampling condition explicit.

**What `hparam` asks.**  `generalSamplingParam_of_bias_le`
(`PCP.BGHSV04.General.Parameters.ConstantAbsorption`) reduces `hparam` to two separate bounds,
`1/|F| ≤ sd³·μ/10077696` and `λ ≤ sd³·μ/10077696`.  The first of these is equivalent to

```
10077696 / sd³  ≤  K / |F|^{m-1},
```

i.e. *a canonical line must contain at least `10077696/sd³ ≈ 1.008·10⁷/sd³` input locations in
expectation* (`samplingField_le_iff_lineDensity_ge`; `K/|F|^{m-1}` is that expectation, by
`proximityInputSlot_natCard_eq_lineDensity`).  At `m = 1` the expectation is `K` itself and the
condition becomes `10077696 ≤ sd³·K` (`lineDensity_ge_dim_one`), a pure input-length condition,
which is why the `m = 1` construction derives it from `mainConstruct_cubeBound`.  At `m ≥ 2` it is a
constraint relating the input length to the field size, and it is the binding one.

**Does the field satisfy it?**  Yes, but only above an explicit size threshold.  Over
`F = blockMainConstructField m n` one has `|F| = 2^e·2^h` with `e = blockFieldExponent m` and
`2^h = 2^{blockHeight m n}`, so the condition reads

```
10077696 · 2^{(m-1)·(h + e)}  ≤  sd³ · K
```

(`blockMainConstructField_lineDensity_ge_of_pow_le`).  Since `(2^h)^m < 2^m·(5(3n+19))`
(`pow_blockHeight_pow_lt`), `2^h` is `O(n^{1/m})` and the left-hand side is `O_m(n^{(m-1)/m})`.
`blockMainConstructField_lineDensity_of_input_pow_ge` turns this into the sufficient condition

```
(10077696 · 2^{(m-1)·e})^m · (2^m · 20)^{m-1} · n^{m-1}  ≤  (sd³)^m · K^m      (n ≥ 19),
```

of degree `m - 1` in `n` against degree `m` in `K`.  Two consequences:

* **In the regime `K = Θ(n)` it holds for all large `n`**, with the threshold
  `n ≥ (10077696·2^{(m-1)e})^m · (2^m·20)^{m-1} / (sd³)^m`.  That threshold is a constant for the
  fixed `m` of Theorem 3.1, but it is not uniform in `m`: `2^{(m-1)e} = (16384·m)^{m-1}` up to
  the `⌈log₂ m⌉` rounding, so it grows like `((16384m)^{m-1}·10⁷/sd³)^m`.
* **It fails when the input is short**, `K = o(n^{(m-1)/m})`: then a canonical line contains
  `o(1)` input locations in expectation.  This is not caused by the reduction through
  `generalSamplingParam_of_bias_le`: `hparam` is the inequality
  `419904·(1/|F| + λ)/(sd²·μ) ≤ sd/12` with `λ ≥ 0`, so on its own it forces `μ·|F| = K/|F|^{m-1}`
  to be at least `5038848/sd³`, within a factor `2` of the condition above.  (This is arithmetic on
  the statement of `hparam`; it is not stated as a theorem here.)  The constraint is invisible at
  `m = 1`, where the condition is the input-length condition `10077696 ≤ sd³·K` alone.

`blockMainConstructField_lineDensity_pow_le` records the underlying estimate in `ℕ`.

`hslotC`, by contrast, has room to spare: it needs only `K ≤ 3·|F|^m` (`slotC_of_card_pow_le`), and
`|F|^m` already dominates the padded node count `5(3n+19)`
(`size_le_blockMainConstructField_card_pow`), so `blockMainConstructField_slotC_bound` discharges
it.

**The size-hypothesis form.**  `blockMainConstruct_sampling_pow_le`
(`PCP.BGHSV04.General.Parameters.Margins`) settles the same condition at `K = n`: it derives
`10077696·|F|^{m-1} ≤ (u/2)³·n` from `generalSizeConstant m ≤ u³·2^{blockHeight m n}`, the
discretized form of the paper's `n^{1/m} ≥ m^{cm}/(γδ)³`.
`blockMainConstructField_lineDensity_of_size` identifies that with this file's per-line input count,
and `exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness_of_size` is the
resulting §8.3 threshold with every density hypothesis discharged: `hparam` holds at general `m`
under the paper's own size hypothesis.

**The threshold.**  Every threshold below is `bundledPhysicalGeneralBaseRobustThreshold`, the one
matching the general-`m` verifier: shares against `bundledPhysicalGeneralQuerySlot F h = 6|F| + h`
(proof-side denominator `7|F| + h`), Low-Degree term `ε/2^28`.  Its algebraic side condition is
`12 ≤ c·spielmanRobustFactor·((ε/2^28)/8)`, which the `m = 1` universal constant fails
(`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement`), so the fully instantiated
form `exists_rep_blockMainConstructField_generalBaseRobustThreshold_atConstant` uses
`generalMainConstructConstant` and `ε = 1/100`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge Probability

noncomputable section

/-! ### What the sampling condition asks: a per-line input count -/

/-- **The field half of the Claim-8.5 sampling condition, read as a per-line input count.**

`generalSamplingParam_of_bias_le` asks for `1/|F| ≤ sd³·μ/10077696` where `μ = K/|F|^{d+1}` is the
global density of the `K` input locations in `F^{d+1}`.  Since `μ·|F| = K/|F|^d` is the expected
number of input locations on a canonical line
(`proximityInputSlot_natCard_eq_lineDensity`), that hypothesis is *equivalent* to asking that a
line carry at least `10077696/sd³` of them in expectation. -/
theorem samplingField_le_iff_lineDensity_ge {Fc K sd : ℝ} (hFc : 0 < Fc) (d : ℕ) :
    1 / Fc ≤ sd ^ 3 * (K / Fc ^ (d + 1)) / 10077696 ↔
      10077696 ≤ sd ^ 3 * (K / Fc ^ d) := by
  have hpow : (0 : ℝ) < Fc ^ d := pow_pos hFc d
  have hkey : sd ^ 3 * (K / Fc ^ (d + 1)) / 10077696 =
      (sd ^ 3 * (K / Fc ^ d)) / (10077696 * Fc) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hkey]
  rw [div_le_div_iff₀ hFc (by positivity)]
  constructor
  · intro h; nlinarith [h, hFc]
  · intro h; nlinarith [h, hFc]

/-- At ambient dimension one (`d = 0`) the per-line input count is the input length, so the
sampling condition becomes the pure size condition `10077696 ≤ sd³·K`, the form the `m = 1`
construction derives from `mainConstruct_cubeBound`. -/
theorem lineDensity_ge_dim_one {Fc K sd : ℝ} :
    10077696 ≤ sd ^ 3 * (K / Fc ^ (0 : ℕ)) ↔ 10077696 ≤ sd ^ 3 * K := by
  simp

/-- **`hparam` from the per-line input count.**  If a canonical line contains at least
`10077696/sd³` input locations in expectation (`hline`) and the bias satisfies
`λ ≤ sd³·μ/10077696`, then the Claim 8.5 sampling parameter
`419904·(1/|F| + λ)/(sd²·μ) ≤ sd/12` of
`eventProb_proximityInputSlot_natCard_lt_le_of_smallBias` holds, where `μ = K/|F|^{d+1}`. -/
theorem generalSamplingParam_of_lineDensity_ge {Fc K sd lam : ℝ} {d : ℕ}
    (hFc : 0 < Fc) (hK : 0 < K) (hsd : 0 < sd)
    (hline : 10077696 ≤ sd ^ 3 * (K / Fc ^ d))
    (hbias : lam ≤ sd ^ 3 * (K / Fc ^ (d + 1)) / 10077696) :
    419904 * (1 / Fc + lam) / (sd ^ 2 * (K / Fc ^ (d + 1))) ≤ sd / 12 := by
  have hmu : 0 < K / Fc ^ (d + 1) := by positivity
  exact generalSamplingParam_of_bias_le hmu hsd hbias
    ((samplingField_le_iff_lineDensity_ge hFc d).mpr hline)

/-! ### The input-side carrier bound `hslotC` -/

/-- **`hslotC` has room to spare.**  If the input length is at most `3·|F|^{d+1}`, then
`(1 + sd/648)·(K/|F|^d)` (an upper bound for the Proximity Test's input-slot count on a line) is at
most the `m = 1` proof-side count `6|F| + h`.  Over `blockMainConstructField` the input length is
at most `|F|^m` (`size_le_blockMainConstructField_card_pow`), so this is never binding. -/
theorem slotC_of_card_pow_le {F : Type} [Field F] [Fintype F] {d K h : ℕ} {sd : ℝ}
    (hsd0 : 0 ≤ sd) (hsd1 : sd ≤ 648)
    (hK : (K : ℝ) ≤ 3 * (Fintype.card F : ℝ) ^ (d + 1)) :
    (1 + sd / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ d) ≤
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hpow : (0 : ℝ) < (Fintype.card F : ℝ) ^ d := pow_pos hFpos d
  have hslot : Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) =
      5 * Fintype.card F + h := bundledPhysicalAlgebraicQuerySlot_card F h
  have hRHS : 6 * (Fintype.card F : ℝ) ≤
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) := by
    have hnat : 6 * Fintype.card F ≤
        Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by omega
    exact_mod_cast hnat
  refine le_trans ?_ hRHS
  have hdiv : (K : ℝ) / (Fintype.card F : ℝ) ^ d ≤ 3 * (Fintype.card F : ℝ) := by
    rw [div_le_iff₀ hpow]
    calc (K : ℝ) ≤ 3 * (Fintype.card F : ℝ) ^ (d + 1) := hK
      _ = 3 * (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d := by rw [pow_succ]; ring
  have hfac : (1 : ℝ) + sd / 648 ≤ 2 := by linarith
  have hnn : (0 : ℝ) ≤ (K : ℝ) / (Fintype.card F : ℝ) ^ d := by positivity
  nlinarith [hdiv, hfac, hnn, hFpos]

/-- **`hslotC` for the general-`m` verifier.**  The general-`m` verifier reads
`bundledPhysicalGeneralQuerySlot F h = 6|F| + h`, so its proof-side count is `7|F| + h`, larger
than the `m = 1` count `6|F| + h`, and the bound of `slotC_of_card_pow_le` still holds.  This is
the form `exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness` asks
for. -/
theorem slotC_of_card_pow_le_general {F : Type} [Field F] [Fintype F] {d K h : ℕ} {sd : ℝ}
    (hsd0 : 0 ≤ sd) (hsd1 : sd ≤ 648)
    (hK : (K : ℝ) ≤ 3 * (Fintype.card F : ℝ) ^ (d + 1)) :
    (1 + sd / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ d) ≤
      ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) := by
  refine le_trans (slotC_of_card_pow_le (h := h) hsd0 hsd1 hK) ?_
  have hnat : Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F ≤
      bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
    rw [bundledPhysicalAlgebraicQuerySlot_card, bundledPhysicalGeneralQueryCount_eq]
    omega
  exact_mod_cast hnat

/-! ### The field `blockMainConstructField` -/

theorem blockMainConstructField_card_pos (m n : ℕ) :
    0 < Fintype.card (blockMainConstructField m n) := Fintype.card_pos

/-- The interpolation-node count `blockHeight m n` of the general-`m` construction is at most the
field size; this is the `hh` hypothesis every base-threshold theorem takes. -/
theorem blockHeight_le_blockMainConstructField_card (m n : ℕ) :
    blockHeight m n ≤ Fintype.card (blockMainConstructField m n) := by
  have hcard := blockMainConstructField_card m n
  have h1 : blockHeight m n < 2 ^ blockHeight m n := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ blockHeight m n ≤ 2 ^ (blockHeight m n + blockFieldExponent m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The sampling condition over the §6.2 field.**  `|F| = 2^{h + e}` with `h = blockHeight m n`
and `e = blockFieldExponent m`, so the numeric condition `10077696·2^{(m-1)(h+e)} ≤ sd³·K` implies
the per-line input-count condition `10077696 ≤ sd³ · K/|F|^{m-1}`. -/
theorem blockMainConstructField_lineDensity_ge_of_pow_le {d N K : ℕ} {sd : ℝ}
    (hle : 10077696 * ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ≤
      sd ^ 3 * (K : ℝ)) :
    10077696 ≤ sd ^ 3 *
      ((K : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d) := by
  have hcard : (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) =
      (2 : ℝ) ^ (blockHeight (d + 1) N + blockFieldExponent (d + 1)) := by
    rw [blockMainConstructField_card]
    push_cast
    ring
  have hpow : (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d =
      (2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1))) := by
    rw [hcard, ← pow_mul, Nat.mul_comm]
  have hpos : (0 : ℝ) <
      (2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1))) := by positivity
  rw [hpow, mul_div_assoc', le_div_iff₀ hpos]
  linarith [hle]

/-- The `ℕ`-side estimate behind "the condition holds for all large `n`": the `m`-th power of the
field factor `2^{(m-1)(h+e)}` is bounded by a constant (depending on `m` only) times the padded node
count `5·(3n + 19)` raised to `m - 1`.  Since the condition
`10077696·2^{(m-1)(h+e)} ≤ sd³·K` is an inequality between the `(m-1)/m`-th power of `n` and `K`,
this is what makes it hold for all sufficiently large `n` at `K = Θ(n)`. -/
theorem blockMainConstructField_lineDensity_pow_le (d N : ℕ) :
    (2 ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) ≤
      2 ^ (d * (d + 1) * blockFieldExponent (d + 1)) *
        (2 ^ (d + 1) * (5 * (3 * N + 19))) ^ d := by
  have hblock := pow_blockHeight_pow_lt (m := d + 1) (Nat.succ_pos d) N
  have hsplit : (2 ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) =
      2 ^ (d * (d + 1) * blockFieldExponent (d + 1)) *
        ((2 ^ blockHeight (d + 1) N) ^ (d + 1)) ^ d := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hblock.le d)

/-- The real-valued form of `blockMainConstructField_lineDensity_pow_le`: the `m`-th power of the
field factor `2^{(m-1)(h+e)}` appearing in the sampling condition is bounded by a constant depending
on `m` alone times the `(m-1)`-st power of the padded node count. -/
theorem blockMainConstructField_lineFactor_pow_le (d N : ℕ) :
    ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) ≤
      ((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
        ((2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19))) ^ d := by
  have hnat := pow_blockHeight_pow_lt (m := d + 1) (Nat.succ_pos d) N
  have hcast : ((2 : ℝ) ^ blockHeight (d + 1) N) ^ (d + 1) ≤
      (2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19)) := by
    have hR : (((2 ^ blockHeight (d + 1) N) ^ (d + 1) : ℕ) : ℝ) ≤
        ((2 ^ (d + 1) * (5 * (3 * N + 19)) : ℕ) : ℝ) := by exact_mod_cast hnat.le
    push_cast at hR
    exact hR
  have hid : ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) =
      (((2 : ℝ) ^ blockHeight (d + 1) N) ^ (d + 1)) ^ d *
        ((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hid, mul_comm (((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcast d) (by positivity)

/-- **The sampling condition, as an explicit condition on the input length.**

Combining `blockMainConstructField_lineFactor_pow_le` with `5·(3n + 19) ≤ 20n` (`n ≥ 19`): the
per-line input-count condition follows from

```
(10077696 · 2^{(m-1)·e})^m · (2^m · 20)^{m-1} · n^{m-1}  ≤  (sd³)^m · K^m,
```

an inequality of degree `m - 1` in `n` against degree `m` in `K`.  So `hparam` holds at general
`m` only in a regime: it needs `K ≳_m n^{(m-1)/m}/sd³`.  With `K = Θ(n)` it holds for all `n`
above a threshold that is a constant for fixed `m`, but that constant contains
`2^{(m-1)·blockFieldExponent m} = (16384·m)^{m-1}` raised to the `m`-th power, so the threshold is
not uniform in `m`.  With `K = o(n^{(m-1)/m})` (a proximity parameter measured against an input
much shorter than the circuit) the condition fails, and the Sampling Lemma has too few input
locations per line. -/
theorem blockMainConstructField_lineDensity_of_input_pow_ge {d N K : ℕ} {sd : ℝ}
    (hsd : 0 < sd) (hN : 19 ≤ N)
    (hK : (10077696 * (2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
        ((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d ≤ (sd ^ 3) ^ (d + 1) * (K : ℝ) ^ (d + 1)) :
    10077696 ≤ sd ^ 3 *
      ((K : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d) := by
  have hNr : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnode : 5 * (3 * (N : ℝ) + 19) ≤ 20 * (N : ℝ) := by linarith
  have hfactor : ((2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19))) ^ d ≤
      ((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d := by
    have hstep : (2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19)) ≤
        (2 : ℝ) ^ (d + 1) * 20 * (N : ℝ) := by nlinarith [hnode, pow_pos (by norm_num : (0:ℝ) < 2) (d + 1)]
    calc ((2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19))) ^ d ≤
        ((2 : ℝ) ^ (d + 1) * 20 * (N : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep d
      _ = ((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d := by rw [mul_pow]
  have hpow : (10077696 * (2 : ℝ) ^
      (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) ≤
      (sd ^ 3 * (K : ℝ)) ^ (d + 1) := by
    have hsplit : (10077696 * (2 : ℝ) ^
        (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) =
        (10077696 : ℝ) ^ (d + 1) *
          ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) := by
      rw [mul_pow]
    have hchain := blockMainConstructField_lineFactor_pow_le d N
    have hcombine : (10077696 : ℝ) ^ (d + 1) *
        ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) ≤
        (10077696 * (2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
          ((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d := by
      have h1 : (10077696 : ℝ) ^ (d + 1) *
          ((2 : ℝ) ^ (d * (blockHeight (d + 1) N + blockFieldExponent (d + 1)))) ^ (d + 1) ≤
          (10077696 : ℝ) ^ (d + 1) *
            (((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
              ((2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19))) ^ d) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
      have h2 : (10077696 : ℝ) ^ (d + 1) *
          (((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
            ((2 : ℝ) ^ (d + 1) * (5 * (3 * (N : ℝ) + 19))) ^ d) ≤
          (10077696 : ℝ) ^ (d + 1) *
            (((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
              (((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hfactor (by positivity)
      have h3 : (10077696 : ℝ) ^ (d + 1) *
          (((2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
            (((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d)) =
          (10077696 * (2 : ℝ) ^ (d * blockFieldExponent (d + 1))) ^ (d + 1) *
            ((2 : ℝ) ^ (d + 1) * 20) ^ d * (N : ℝ) ^ d := by
        rw [mul_pow]; ring
      linarith [h1, h2, h3.le, h3.ge]
    rw [hsplit, mul_pow]
    exact le_trans hcombine hK
  have hnonneg : (0 : ℝ) ≤ sd ^ 3 * (K : ℝ) := by positivity
  have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hnonneg hpow
  exact blockMainConstructField_lineDensity_ge_of_pow_le hle

/-- `5·(3N + 19) ≤ |blockMainConstructField m N|^m`: the `m`-th power of the general-`m` field
dominates the padded node count, because `m` name blocks hold the whole routing word.  This is why
`hslotC` has room to spare: the input length never exceeds the node count. -/
theorem size_le_blockMainConstructField_card_pow {m N : ℕ} (hm : 0 < m) :
    5 * (3 * N + 19) ≤ Fintype.card (blockMainConstructField m N) ^ m := by
  have hclog : 5 * (3 * N + 19) ≤ 2 ^ uniformRouteDimension N :=
    Nat.le_pow_clog (by norm_num) _
  have hexp : uniformRouteDimension N ≤ m * (blockHeight m N + blockFieldExponent m) := by
    have h1 := uniformRouteDimension_le_blockedRouteDimension hm N
    have h2 : blockedRouteDimension m N = m * blockHeight m N := rfl
    have h3 : m * blockHeight m N ≤ m * (blockHeight m N + blockFieldExponent m) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hmono : (2 : ℕ) ^ uniformRouteDimension N ≤
      2 ^ (m * (blockHeight m N + blockFieldExponent m)) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hcard : Fintype.card (blockMainConstructField m N) ^ m =
      2 ^ (m * (blockHeight m N + blockFieldExponent m)) := by
    rw [blockMainConstructField_card, ← pow_mul, Nat.mul_comm]
  omega

/-- `hslotC`'s hypothesis over `blockMainConstructField`: if the number `K` of embedded input
locations is at most the padded node count `5·(3N + 19)`, then `K ≤ 3·|F|^m`. -/
theorem blockMainConstructField_slotC_bound {m N K : ℕ} (hm : 0 < m)
    (hK : K ≤ 5 * (3 * N + 19)) :
    (K : ℝ) ≤ 3 * (Fintype.card (blockMainConstructField m N) : ℝ) ^ m := by
  have hnat : K ≤ Fintype.card (blockMainConstructField m N) ^ m :=
    le_trans hK (size_le_blockMainConstructField_card_pow hm)
  have hcast : (K : ℝ) ≤ ((Fintype.card (blockMainConstructField m N) ^ m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : ((Fintype.card (blockMainConstructField m N) ^ m : ℕ) : ℝ) =
      (Fintype.card (blockMainConstructField m N) : ℝ) ^ m := by push_cast; ring
  have hnn : (0 : ℝ) ≤ (Fintype.card (blockMainConstructField m N) : ℝ) ^ m := by positivity
  rw [hpow] at hcast
  linarith

/-- **The per-line input count from Theorem 3.1's size hypothesis.**

`generalSizeConstant m ≤ u³·2^{blockHeight m n}` implies `10077696 ≤ (u/2)³ · N/|F|^d`.
`blockMainConstruct_sampling_pow_le` (`PCP.BGHSV04.General.Parameters.Margins`) derives
`10077696·|F|^{m-1} ≤ (u/2)³·n` from that size hypothesis, the discretized form of Theorem 3.1's
`n^{1/m} ≥ m^{cm}/(γδ)³`, and this is the per-line input-count condition of this file at `K = n`
and `samplingDelta = u/2`.  So the field satisfies `hparam` under the paper's own size hypothesis,
and not under the weaker `m = 1` hypothesis `c ≤ (γδ)³·n`. -/
theorem blockMainConstructField_lineDensity_of_size {d N : ℕ} (hN : 0 < N) {u : ℝ}
    (hsize : (generalSizeConstant (d + 1) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ)) :
    10077696 ≤ (u / 2) ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d) := by
  have hpow := blockMainConstruct_sampling_pow_le (m := d + 1) (n := N) (Nat.succ_pos d) hN hsize
  have hk : d + 1 - 1 = d := by omega
  rw [hk] at hpow
  have hFpos : (0 : ℝ) < (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) := by
    exact_mod_cast blockMainConstructField_card_pos (d + 1) N
  have hden : (0 : ℝ) < (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d := by
    positivity
  rw [← mul_div_assoc, le_div_iff₀ hden]
  linarith

/-! ### The fully instantiated general-`m` threshold -/

set_option maxHeartbeats 1000000 in
/-- **The general-`m` §8.3 threshold over the §6.2 field.**

`exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness`
(`PCP.BGHSV04.General.FullCarrier.InputSlotShares`) with `F := blockMainConstructField m n` and its
two density hypotheses replaced by explicit numeric conditions: there is `rep > 0` such that, for a
uniformly random canonical line, the threshold computed from that line's input-slot count is below
`(1 - γ/3)²·δ` with probability at most `samplingDelta/6`.  The numeric conditions are

* `hline`: a canonical line contains at least `10077696/sd³` input locations in expectation.  Over
  this field that follows from the explicit condition `10077696·2^{(m-1)(h+e)} ≤ sd³·K`
  (`blockMainConstructField_lineDensity_ge_of_pow_le`), or, in a form polynomial in the size
  parameter, from `blockMainConstructField_lineDensity_of_input_pow_ge`; and
* `hKsmall`: `K ≤ 3·|F|^m`, which `hslotC` needs and which this field satisfies with room to
  spare.

The bias hypotheses `hsmall`/`hbias` remain hypotheses: the direction family is the AGHP set of
Lemma B.1, and its bias `λ` is a parameter of that construction.

The threshold is `bundledPhysicalGeneralBaseRobustThreshold`: every share is taken against the
positions the general-`m` verifier reads (`bundledPhysicalGeneralQuerySlot F h = 6|F| + h`,
denominator `7|F| + h`), and the Low-Degree term uses the proved BSVW endpoint `ε/2^28`.  The
algebraic side conditions are the general-`m` ones; the `m = 1` universal constant does not satisfy
the first of them (`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement`), so
applications take `c := generalMainConstructConstant`, as in
`exists_rep_blockMainConstructField_generalBaseRobustThreshold_atConstant` below. -/
theorem exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness
    {Y : Type*} [Fintype Y] [Nonempty Y] {d N K bundleBits : ℕ}
    (direction : Y → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hinj : Function.Injective inputPoint)
    {ε samplingDelta δ γ c lambda : ℝ}
    (hK : 0 < K)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hKsmall : (K : ℝ) ≤
      3 * (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ (d + 1))
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((K : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hbias : lambda ≤ samplingDelta ^ 3 *
      ((K : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ (d + 1)) / 10077696)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := blockMainConstructField (d + 1) N)
          (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY)
              s inputPoint))
            (blockHeight (d + 1) N) bundleBits (blockMainConstructField (d + 1) N)
            ε samplingDelta δ)) ≤ samplingDelta / 6 := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) := by
    exact_mod_cast blockMainConstructField_card_pos (d + 1) N
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness
    (F := blockMainConstructField (d + 1) N) (h := blockHeight (d + 1) N)
    direction hdirY inputPoint hinj
    (blockHeight_le_blockMainConstructField_card (d + 1) N) hK hsmall hlambda ?_ ?_
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling1 hsampling hfactor hc0 hcAlg hcArm hδγ
  · exact slotC_of_card_pow_le_general (hsd0 := hsampling0.le) (hsd1 := by linarith) hKsmall
  · exact generalSamplingParam_of_lineDensity_ge hFpos hKr hsampling0 hline hbias

set_option maxHeartbeats 1000000 in
/-- **The general-`m` §8.3 threshold from Theorem 3.1's size hypothesis.**

Over `blockMainConstructField m n`, with the number of embedded input locations equal to the size
parameter `N`: there is `rep > 0` such that, for a uniformly random canonical line, the threshold is
below `(1 - γ/3)²·δ` with probability at most `(u/2)/6`.  Every density hypothesis of
`exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness` is derived from

* `generalSizeConstant m ≤ u³·2^{blockHeight m n}` with `0 < u ≤ min 1 (γδ)`, the discretized
  form of Theorem 3.1's `n^{1/m} ≥ m^{cm}/(γδ)³`; and
* a bias bound on the AGHP direction family, a parameter of that construction
  (`generalSamplingBias` is an explicit admissible value).

So the general-`m` Claim 8.5 sampling condition holds over this field under the paper's own size
hypothesis, not only under the `m = 1` hypothesis `c ≤ (γδ)³·n`. -/
theorem exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness_of_size
    {Y : Type*} [Fintype Y] [Nonempty Y] {d N bundleBits : ℕ}
    (direction : Y → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin N → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hinj : Function.Injective inputPoint)
    {ε δ γ c u lambda : ℝ}
    (hN : 0 < N)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hsize : (generalSizeConstant (d + 1) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ))
    (hbias : lambda ≤ (u / 2) ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ (d + 1)) / 10077696)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hu : u ≤ γ * δ)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := blockMainConstructField (d + 1) N)
          (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY)
              s inputPoint))
            (blockHeight (d + 1) N) bundleBits (blockMainConstructField (d + 1) N)
            ε (u / 2) δ)) ≤ (u / 2) / 6 := by
  refine exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness
    direction hdirY inputPoint hinj hN hsmall hlambda ?_
    (blockMainConstructField_lineDensity_of_size hN hsize) hbias
    hγ0 hγ1 hδ0 hδ1 hε0 hε (by linarith) (by linarith) (by linarith)
    hfactor hc0 hcAlg hcArm hδγ
  exact blockMainConstructField_slotC_bound (Nat.succ_pos d) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The general-`m` §8.3 threshold at the general-`m` universal constant.**

`exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness_of_size` with `ε`
fixed at `1/100` and `c` fixed at `generalMainConstructConstant`, so both algebraic side conditions
are discharged by `generalMainConstruct_cAlg`/`generalMainConstruct_cArm`.  The `m = 1` constant
`mainConstructConstant` cannot be used here
(`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement`: `≤ 201050000` supplied against
`2576980377600` needed).

The remaining hypotheses are hypotheses of Theorem 3.1 or parameters of an external construction:

* `hsize`: `generalSizeConstant m ≤ u³·2^{blockHeight m n}`, the discretized
  `n^{1/m} ≥ m^{cm}/(γδ)³`.  This is where the short-input requirement enters: the density
  condition it implies forces `K/|F|^{m-1} ≥ 5038848/samplingDelta³` on its own, so it fails for
  `K = o(n^{(m-1)/m})` however it is derived (see the module docstring).  Here `K = N` is the size
  parameter;
* `hsmall`/`hbias`: the bias of the AGHP direction family; and
* `hbundle`: the Spielman block size is nonzero. -/
theorem exists_rep_blockMainConstructField_generalBaseRobustThreshold_atConstant
    {Y : Type*} [Fintype Y] [Nonempty Y] {d N bundleBits : ℕ}
    (direction : Y → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin N → (Fin (d + 1) → blockMainConstructField (d + 1) N))
    (hinj : Function.Injective inputPoint)
    {δ γ u lambda : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hsize : (generalSizeConstant (d + 1) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ))
    (hbias : lambda ≤ (u / 2) ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ (d + 1)) / 10077696)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hu : u ≤ γ * δ)
    (hδγ : δ ≤ γ / (generalMainConstructConstant : ℝ)) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := blockMainConstructField (d + 1) N)
          (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := blockMainConstructField (d + 1) N) direction hdirY)
              s inputPoint))
            (blockHeight (d + 1) N) bundleBits (blockMainConstructField (d + 1) N)
            (1 / 100) (u / 2) δ)) ≤ (u / 2) / 6 := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalMainConstructConstant : ℝ) := by
    exact_mod_cast generalMainConstructConstant_pos
  have hreq := generalMainConstructConstant_mul_factor (a := bundleBits) hbundle
  exact exists_rep_blockMainConstructField_baseRobustThreshold_ge_expectedRobustness_of_size
    direction hdirY inputPoint hinj hN hsmall hlambda hsize hbias
    hγ0 hγ1 hδ0 hδ1 (by norm_num) le_rfl hu0 hu1 hu hfactor hc0
    (generalMainConstruct_cAlg hreq) (generalMainConstruct_cArm hreq) hδγ

end

end
end PCP.BGHSV04
