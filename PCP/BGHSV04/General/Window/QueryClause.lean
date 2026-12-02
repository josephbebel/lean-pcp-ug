import PCP.BGHSV04.MainConstruct.QueryConstant

/-!
# The query clause of the general-`m` Main Construct, as base-power arithmetic

In the formalization of the Main Construct (Theorem 3.1) of Ben-Sasson, Goldreich, Harsha, Sudan
and Vadhan, *Robust PCPs of Proximity*, `exists_generalMainConstructExpectedRobust` has to show

`(8 + rep)·2^{fieldExp}·(width·walk) ≤ generalMainConstructQueryConstant c m n γ δ`,

and `generalMainConstructQueryConstant c m n γ δ = B ^ (c·m)` for
`B = generalMainConstructQueryBase m n γ δ = m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2 ≥ 4`.

This file provides the arithmetic that turns "each factor is at most a fixed power of `B`, and the
exponents total at most `c·m`" into that inequality, together with the fixed-power bounds for the
three factors other than `rep`.  The bound on `rep` (§4) comes from the width bound
`exists_rep_blockWindowMainConstructField_generalWindowWeighted_twoPow_bounded`.

All exponents produced here are an absolute constant, or an absolute constant times `m`.  This
matters because `c` is chosen before `m`, so a constraint on `c` that mentions `m` is unusable.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. Base-power combinators -/

/-- The base `generalMainConstructQueryBase` is at least `4`, so it is at least `1`. -/
theorem one_le_generalMainConstructQueryBase {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ) :
    1 ≤ generalMainConstructQueryBase m n γ δ :=
  le_trans (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ)

/-- Anything bounded by a power of `4` is bounded by the same power of the base. -/
theorem le_pow_generalMainConstructQueryBase {A k m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ)
    (hA : A ≤ 4 ^ k) : A ≤ generalMainConstructQueryBase m n γ δ ^ k :=
  le_trans hA (Nat.pow_le_pow_left (four_le_generalMainConstructQueryBase hm n γ δ) k)

/-- **The working form of the query clause.**  A product of two factors, each a fixed power of the
base, with exponents totalling at most `c·m`. -/
theorem mul_le_generalMainConstructQueryConstant {A B k l c m n : ℕ} {γ δ : ℝ} (hm : 2 ≤ m)
    (hA : A ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hB : B ≤ generalMainConstructQueryBase m n γ δ ^ l)
    (hkl : k + l ≤ c * m) :
    A * B ≤ generalMainConstructQueryConstant c m n γ δ := by
  calc A * B ≤ generalMainConstructQueryBase m n γ δ ^ k *
        generalMainConstructQueryBase m n γ δ ^ l := Nat.mul_le_mul hA hB
    _ = generalMainConstructQueryBase m n γ δ ^ (k + l) := (pow_add _ _ _).symm
    _ ≤ generalMainConstructQueryConstant c m n γ δ :=
        Nat.pow_le_pow_right (one_le_generalMainConstructQueryBase hm n γ δ) hkl

/-- Products of base powers stay base powers. -/
theorem mul_le_pow_generalMainConstructQueryBase {A B k l m n : ℕ} {γ δ : ℝ}
    (hA : A ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hB : B ≤ generalMainConstructQueryBase m n γ δ ^ l) :
    A * B ≤ generalMainConstructQueryBase m n γ δ ^ (k + l) := by
  rw [pow_add]
  exact Nat.mul_le_mul hA hB

/-- `⌈1/γ⌉` and `⌈1/δ⌉` are each at most the base, by construction. -/
theorem ceil_inv_le_generalMainConstructQueryBase (m n : ℕ) (γ δ : ℝ) :
    ⌈1 / γ⌉₊ ≤ generalMainConstructQueryBase m n γ δ := by
  simp only [generalMainConstructQueryBase]
  omega

theorem ceil_inv_delta_le_generalMainConstructQueryBase (m n : ℕ) (γ δ : ℝ) :
    ⌈1 / δ⌉₊ ≤ generalMainConstructQueryBase m n γ δ := by
  simp only [generalMainConstructQueryBase]
  omega

/-- The ambient dimension is at most the base. -/
theorem dim_le_generalMainConstructQueryBase (m n : ℕ) (γ δ : ℝ) :
    m ≤ generalMainConstructQueryBase m n γ δ := by
  simp only [generalMainConstructQueryBase]
  omega

/-- **`m + A₀` fits inside a base power whose exponent depends only on `A₀`.**

This is the shape every `ε`-dependent constant takes: `ε` is `n`- and `m`-independent (it is
`bsvwEpsilon α`), so `⌈1/ε⌉` is an absolute constant `A₀`, and `m + A₀ + 2 ≤ B^{k+1}` for the
absolute `k` with `A₀ + 2 ≤ 4^k`.  The exponent produced is absolute, not a function of `m`. -/
theorem dim_add_le_pow_generalMainConstructQueryBase {A₀ k m : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (n : ℕ) (γ δ : ℝ) (hA : A₀ ≤ 4 ^ k) :
    m + A₀ ≤ generalMainConstructQueryBase m n γ δ ^ (k + 1) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB4 : 4 ≤ B := four_le_generalMainConstructQueryBase hm n γ δ
  have hm' : m ≤ B := dim_le_generalMainConstructQueryBase m n γ δ
  have hA' : A₀ ≤ B ^ k := le_pow_generalMainConstructQueryBase hm n γ δ hA
  have hBk : B ≤ B ^ k := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ k := Nat.pow_le_pow_right (by omega) hk
  have hstep : B ^ k + B ^ k ≤ B ^ (k + 1) := by
    have : B ^ (k + 1) = B ^ k * B := by ring
    have hpos : 0 < B ^ k := Nat.pow_pos (by omega)
    nlinarith [hpos, hB4]
  omega

/-! ### 2. The enlarged field's exponent -/

/-- **`2^{fieldExp}` is a fixed power of the base.**

`pow_blockWindowFieldExponent_le_poly` gives `2^{fieldExp} ≤ (m + ⌈1/ε⌉ + 2)^20`, and `ε` is
`n`- and `m`-independent, so `⌈1/ε⌉ + 2 ≤ 4^k` for an absolute `k`.  The exponent `20·(k + 1)` is
absolute — it carries no `m`, so it costs `c` nothing. -/
theorem pow_blockWindowFieldExponent_le_pow_base {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (n : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (γ δ : ℝ) (hA : ⌈1 / ε⌉₊ + 2 ≤ 4 ^ k) :
    2 ^ blockWindowFieldExponent m ε ≤
      generalMainConstructQueryBase m n γ δ ^ (20 * (k + 1)) := by
  have hpoly := pow_blockWindowFieldExponent_le_poly (by omega : 0 < m) hε0
  have hbase : m + (⌈1 / ε⌉₊ + 2) ≤ generalMainConstructQueryBase m n γ δ ^ (k + 1) :=
    dim_add_le_pow_generalMainConstructQueryBase hm hk n γ δ hA
  have hrw : m + ⌈1 / ε⌉₊ + 2 = m + (⌈1 / ε⌉₊ + 2) := by omega
  calc 2 ^ blockWindowFieldExponent m ε ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 20 := hpoly
    _ ≤ (generalMainConstructQueryBase m n γ δ ^ (k + 1)) ^ 20 := by
        rw [hrw]; exact Nat.pow_le_pow_left hbase 20
    _ = generalMainConstructQueryBase m n γ δ ^ (20 * (k + 1)) := by
        rw [← pow_mul, Nat.mul_comm]

/-! ### 3. The Lemma 2.11 walk length -/

/-- The shape `goldreichWalkLengthBound_le` delivers — `2·a·b + 2·a·d² + 1` with each ceiling at
most the base — is at most `B^5`. -/
theorem walkShape_le_pow_five {a b d B : ℕ} (hB : 4 ≤ B) (ha : a ≤ B) (hb : b ≤ B) (hd : d ≤ B) :
    2 * a * b + 2 * a * d ^ 2 + 1 ≤ B ^ 5 := by
  have h1 : 2 * a * b ≤ 2 * B * B := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb
  have h2 : 2 * a * d ^ 2 ≤ 2 * B * B ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) (Nat.pow_le_pow_left hd 2)
  have hB2 : B * B ≤ B ^ 2 := by ring_nf; exact le_rfl
  have hpow : B ^ 5 = B ^ 2 * B ^ 3 := by ring
  have h3 : (5 : ℕ) * B ^ 3 ≤ B ^ 2 * B ^ 3 :=
    Nat.mul_le_mul_right _ (by nlinarith [hB])
  have h4 : 2 * B * B ^ 2 ≤ 2 * B ^ 3 := by
    have : 2 * B * B ^ 2 = 2 * B ^ 3 := by ring
    omega
  have h5 : (2 : ℕ) * B * B ≤ 2 * B ^ 3 := by nlinarith [hB]
  have h6 : (1 : ℕ) ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The walk length is a fixed power of the base**, once the soundness error `s` is chosen so
that `⌈1/(1 - s)⌉` is itself bounded by the base.  The exponent `5` is absolute. -/
theorem goldreichWalkLengthBound_le_pow_base {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    {s ε g : ℝ} (hs1 : s < 1) (hε0 : 0 < ε) (hg : 0 < g)
    (hεB : ⌈1 / ε⌉₊ ≤ generalMainConstructQueryBase m n γ δ)
    (hsB : ⌈1 / (1 - s)⌉₊ ≤ generalMainConstructQueryBase m n γ δ)
    (hgB : ⌈1 / g⌉₊ ≤ generalMainConstructQueryBase m n γ δ) :
    goldreichWalkLengthBound s ε g ≤ generalMainConstructQueryBase m n γ δ ^ 5 := by
  refine le_trans (goldreichWalkLengthBound_le hs1 hε0 hg) ?_
  exact walkShape_le_pow_five (four_le_generalMainConstructQueryBase hm n γ δ) hεB hsB hgB

/-! ### 4. The repetition count

`exists_rep_blockWindowMainConstructField_generalWindowWeighted_twoPow_bounded` gives
`baseGeneralQueryCardDen rep slotUpper h F ≤ 384·|F|/γ`, hence `rep·slotUpper ≤ 384·|F|/γ`.  The
slot count is `⌊(1 + samplingDelta/648)·(N/|F|^{m-1})⌋`, which is at least half the line density,
so `rep ≤ 768·|F|^m/(γ·N)`.  Over `blockExpField m N e` the numerator is
`< 2^{e·m}·2^m·5(3N + 19)`, so the `N` cancels and `rep = O(2^{(e+1)m}/γ)`.  This bound does not
depend on `n`, and its exponent is `Θ(m)`. -/

/-- `⌊x⌋ ≥ x/2` for `x ≥ 1`. -/
theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h1R : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  linarith

/-- The window slot count is at least half the line density. -/
theorem lineDensity_half_le_generalSamplingSlotUpper (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hsd0 : 0 ≤ samplingDelta)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    (inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2 ≤
      (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) := by
  have hx : 1 ≤ (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) := by
    nlinarith
  have hfloor := half_le_floor hx
  have hmono : (inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2 ≤
      (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) / 2 := by
    nlinarith
  simpa only [generalSamplingSlotUpper] using le_trans hmono hfloor

/-- **The width bound, turned into a bound on `rep` alone.**

If `baseGeneralQueryCardDen rep slotUpper h F ≤ 384·|F|/γ`, then
`rep ≤ 768·|F|^{n+1}/(γ·inputN)`: the slot count contributes `|F|^n/inputN`, and the factor `2`
comes from the floor. -/
theorem rep_le_of_honestWidth {rep h inputN n : ℕ} {F : Type} [Field F] [Fintype F]
    {samplingDelta γ : ℝ} (hγ0 : 0 < γ) (hsd0 : 0 ≤ samplingDelta) (hN : 0 < inputN)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hwidth : baseGeneralQueryCardDen rep (generalSamplingSlotUpper inputN n F samplingDelta) h F ≤
      384 * (Fintype.card F : ℝ) / γ) :
    (rep : ℝ) ≤ 768 * (Fintype.card F : ℝ) ^ (n + 1) / (γ * (inputN : ℝ)) := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hNpos : (0 : ℝ) < (inputN : ℝ) := by exact_mod_cast hN
  have hKpos : 0 < generalSamplingSlotUpper inputN n F samplingDelta :=
    generalSamplingSlotUpper_pos inputN n F hsd0 hμ
  have hKR : (0 : ℝ) < (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) := by
    exact_mod_cast hKpos
  have hstep := rep_le_of_baseGeneralQueryCardDen_le hKpos hwidth
  have hlow := lineDensity_half_le_generalSamplingSlotUpper inputN n F hsd0 hμ
  have hμpos : (0 : ℝ) < (inputN : ℝ) / (Fintype.card F : ℝ) ^ n := by positivity
  have hmono : 384 * (Fintype.card F : ℝ) / γ /
      (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) ≤
      384 * (Fintype.card F : ℝ) / γ / ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n / 2) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
  refine le_trans hstep (le_trans hmono ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  ring_nf
  nlinarith [hFpos, hNpos, pow_pos hFpos n]

/-- The `m`-th power of the enlarged field, split into its `n`-free part `2^{e·m}·2^m` and the
padded node count `5(3N + 19)`. -/
theorem blockExpField_card_pow_lt {m e N : ℕ} (hm : 0 < m) (he : 0 < e) :
    Fintype.card (blockExpField m N e) ^ m <
      2 ^ (e * m) * (2 ^ m * (5 * (3 * N + 19))) := by
  have hsplit : Fintype.card (blockExpField m N e) ^ m =
      2 ^ (e * m) * (2 ^ blockHeight m N) ^ m := by
    rw [blockExpField_card he, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit]
  exact Nat.mul_lt_mul_of_le_of_lt le_rfl (pow_blockHeight_pow_lt hm N)
    (Nat.pow_pos (by norm_num))

/-- The arithmetic behind the `rep` bound: the `N` in `|F|^m ≤ Q·5(3N + 19)` cancels the `N` in the
line density, leaving an `n`-free multiple of `Q/γ`. -/
theorem rep_bound_arith {r P Q N γ : ℝ} (hγ0 : 0 < γ) (hN : 1 ≤ N) (hQ : 0 ≤ Q)
    (hr : r ≤ 768 * P / (γ * N)) (hPQ : P ≤ Q * (5 * (3 * N + 19))) :
    r ≤ 84480 * Q / γ := by
  have hstep : 768 * P / (γ * N) ≤ 84480 * Q / γ := by
    rw [div_le_div_iff₀ (by positivity) hγ0]
    nlinarith [mul_le_mul_of_nonneg_right hPQ hγ0.le,
      mul_nonneg (mul_nonneg hQ hγ0.le) (sub_nonneg.2 hN)]
  linarith

/-- A natural number bounded by `M/γ` in `ℝ` is bounded by `M·⌈1/γ⌉` in `ℕ`. -/
theorem nat_le_mul_ceil_inv {r M : ℕ} {γ : ℝ} (h : (r : ℝ) ≤ (M : ℝ) / γ) :
    r ≤ M * ⌈1 / γ⌉₊ := by
  have hceil : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hstep : (M : ℝ) / γ ≤ (M : ℝ) * (⌈1 / γ⌉₊ : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
  have : (r : ℝ) ≤ ((M * ⌈1 / γ⌉₊ : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- **The window repetition count is bounded independently of `n`.**

Over `blockExpField m N e` at ambient dimension `m = n + 1`, the width bound
`baseGeneralQueryCardDen rep slotUpper h F ≤ 384·|F|/γ` gives
`rep ≤ 84480·2^{(e+1)·m}·⌈1/γ⌉`.  This is the bound on `rep` the query clause needs. -/
theorem rep_le_blockExp_queryBound {rep h N n e : ℕ} {samplingDelta γ : ℝ}
    (he : 0 < e) (hγ0 : 0 < γ) (hsd0 : 0 ≤ samplingDelta) (hN : 0 < N)
    (hμ : 1 ≤ (N : ℝ) / (Fintype.card (blockExpField (n + 1) N e) : ℝ) ^ n)
    (hwidth : baseGeneralQueryCardDen rep
        (generalSamplingSlotUpper N n (blockExpField (n + 1) N e) samplingDelta) h
        (blockExpField (n + 1) N e) ≤
      384 * (Fintype.card (blockExpField (n + 1) N e) : ℝ) / γ) :
    rep ≤ 84480 * (2 ^ (e * (n + 1)) * 2 ^ (n + 1)) * ⌈1 / γ⌉₊ := by
  have hreal := rep_le_of_honestWidth hγ0 hsd0 hN hμ hwidth
  have hpow := (blockExpField_card_pow_lt (m := n + 1) (e := e) (N := N)
    (Nat.succ_pos n) he).le
  have hpowR : (Fintype.card (blockExpField (n + 1) N e) : ℝ) ^ (n + 1) ≤
      ((2 ^ (e * (n + 1)) * 2 ^ (n + 1) : ℕ) : ℝ) * (5 * (3 * (N : ℝ) + 19)) := by
    have := (Nat.cast_le (α := ℝ)).2 hpow
    push_cast at this ⊢
    linarith
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine nat_le_mul_ceil_inv ?_
  have := rep_bound_arith (r := (rep : ℝ)) (P := (Fintype.card (blockExpField (n + 1) N e) : ℝ) ^ (n + 1))
    (Q := ((2 ^ (e * (n + 1)) * 2 ^ (n + 1) : ℕ) : ℝ)) (N := (N : ℝ)) hγ0 hNR
    (by positivity) hreal hpowR
  push_cast at this ⊢
  linarith

/-! ### 5. The clause, assembled -/

/-- **The query clause of `exists_generalMainConstructExpectedRobust`, from four base-power
bounds.**

Each of `8 + rep`, `2^{fieldExp}`, `width` and the walk length is a fixed power of the base; the
clause holds as soon as the four exponents total at most `c·m`. -/
theorem generalWindowPackaging_le_queryConstant {c m n rep fieldExp width walk kr kf kw kt : ℕ}
    {γ δ : ℝ} (hm : 2 ≤ m)
    (hrep : 8 + rep ≤ generalMainConstructQueryBase m n γ δ ^ kr)
    (hfield : 2 ^ fieldExp ≤ generalMainConstructQueryBase m n γ δ ^ kf)
    (hwidth : width ≤ generalMainConstructQueryBase m n γ δ ^ kw)
    (hwalk : walk ≤ generalMainConstructQueryBase m n γ δ ^ kt)
    (hexp : kr + kf + (kw + kt) ≤ c * m) :
    (8 + rep) * 2 ^ fieldExp * (width * walk) ≤ generalMainConstructQueryConstant c m n γ δ :=
  mul_le_generalMainConstructQueryConstant hm
    (mul_le_pow_generalMainConstructQueryBase hrep hfield)
    (mul_le_pow_generalMainConstructQueryBase hwidth hwalk) hexp

/-- `2^{e·m} = (2^e)^m` is a base power whose exponent is `m` times the exponent of `2^e`. -/
theorem pow_mul_le_pow_base {e m k n : ℕ} {γ δ : ℝ}
    (he : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k) :
    2 ^ (e * m) ≤ generalMainConstructQueryBase m n γ δ ^ (k * m) := by
  calc (2 : ℕ) ^ (e * m) = (2 ^ e) ^ m := by rw [← pow_mul]
    _ ≤ (generalMainConstructQueryBase m n γ δ ^ k) ^ m := Nat.pow_le_pow_left he m
    _ = generalMainConstructQueryBase m n γ δ ^ (k * m) := by rw [← pow_mul]

/-- **`8 + rep` as a base power**, from the `n`-free bound of §4.

The exponent is `10 + m + k·m`, with `k` the (absolute) exponent bounding `2^{fieldExp}`: `m`-linear
as required, so the resulting constraint on `c` never mentions `m`. -/
theorem eight_add_rep_le_pow_base {rep e m n k : ℕ} {γ δ : ℝ} (hm : 2 ≤ m) (hγ0 : 0 < γ)
    (hfield : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hrep : rep ≤ 84480 * (2 ^ (e * m) * 2 ^ m) * ⌈1 / γ⌉₊) :
    8 + rep ≤ generalMainConstructQueryBase m n γ δ ^ (10 + m + k * m) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB4 : 4 ≤ B := four_le_generalMainConstructQueryBase hm n γ δ
  have hem : (2 : ℕ) ^ (e * m) ≤ B ^ (k * m) := pow_mul_le_pow_base hfield
  have h2m : (2 : ℕ) ^ m ≤ B ^ m := Nat.pow_le_pow_left (by omega) m
  have hγB : ⌈1 / γ⌉₊ ≤ B := ceil_inv_le_generalMainConstructQueryBase m n γ δ
  have hγ1 : 1 ≤ ⌈1 / γ⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hconst : (84488 : ℕ) ≤ B ^ 9 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hB4 9)
  have hpos : 1 ≤ 2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have hassoc : 84480 * (2 ^ (e * m) * 2 ^ m) * ⌈1 / γ⌉₊ =
      84480 * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) := by ring
  have hstep : 8 + rep ≤ 84488 * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) := by omega
  refine le_trans hstep ?_
  have hfinal : (84488 : ℕ) * (2 ^ (e * m) * 2 ^ m * ⌈1 / γ⌉₊) ≤
      B ^ 9 * (B ^ (k * m) * B ^ m * B) :=
    Nat.mul_le_mul hconst (Nat.mul_le_mul (Nat.mul_le_mul hem h2m) hγB)
  refine le_trans hfinal (le_of_eq ?_)
  have hpow : B ^ 9 * (B ^ (k * m) * B ^ m * B) = B ^ (9 + (k * m + m + 1)) := by ring
  rw [hpow]
  congr 1
  omega

/-- The exponent count: `(10 + m + k·m) + k + (kw + 5) ≤ c·m` whenever `c ≥ 16 + 2k + kw` and
`2 ≤ m`.  The constraint on `c` mentions only `k` and `kw`, not `m`, which makes it usable since `c`
is chosen before `m`. -/
theorem queryClause_exponent_budget {k kw c m : ℕ} (hm : 2 ≤ m) (hc : 16 + 2 * k + kw ≤ c) :
    (10 + m + k * m) + k + (kw + 5) ≤ c * m := by
  have hstep : (16 + 2 * k + kw) * m ≤ c * m := Nat.mul_le_mul_right m hc
  nlinarith [hm, hc]

/-- **The query clause of `exists_generalMainConstructExpectedRobust`, under an `m`-uniform
constraint on the constant `c`.**

Given the `n`-free `rep` bound of §4, the field-exponent bound of §2, a fixed-power bound `B^{kw}`
on `width` and the walk bound of §3, the clause holds for every `c ≥ 16 + 2k + kw`.  Both `k` (the
exponent bounding `2^{fieldExp}`, `20·(k₀ + 1)` with `k₀` determined by `ε` alone) and `kw` are
absolute, so this constraint does not depend on `m`. -/
theorem generalWindowPackaging_le_queryConstant_of_c {c m n rep fieldExp width walk k kw : ℕ}
    {γ δ : ℝ} (hm : 2 ≤ m) (hγ0 : 0 < γ) (hc : 16 + 2 * k + kw ≤ c)
    (hfield : 2 ^ fieldExp ≤ generalMainConstructQueryBase m n γ δ ^ k)
    (hrep : rep ≤ 84480 * (2 ^ (fieldExp * m) * 2 ^ m) * ⌈1 / γ⌉₊)
    (hwidth : width ≤ generalMainConstructQueryBase m n γ δ ^ kw)
    (hwalk : walk ≤ generalMainConstructQueryBase m n γ δ ^ 5) :
    (8 + rep) * 2 ^ fieldExp * (width * walk) ≤ generalMainConstructQueryConstant c m n γ δ :=
  generalWindowPackaging_le_queryConstant hm (eight_add_rep_le_pow_base hm hγ0 hfield hrep)
    hfield hwidth hwalk (queryClause_exponent_budget hm hc)

end

end
end PCP.BGHSV04
