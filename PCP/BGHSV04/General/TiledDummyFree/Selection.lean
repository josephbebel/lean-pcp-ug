import PCP.BGHSV04.General.TiledDummyFree.QueryClause
import PCP.BGHSV04.General.TiledDummyFree.SizeLeaves
import PCP.BGHSV04.General.TiledDummyFree.SizeClauses

/-!
# Parameter selection for the tiled, dummy-free general-`m` Main Construct

This file proves `exists_generalBaseTiledMainConstructExpectedRobust_selection`, the parameter
choice for the general-`m` Main Construct (Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) in its tiled,
dummy-free form. There is a universal constant `c` such that, for all `n`, `m ≥ 2` and
`δ, γ ∈ (0, 1/2)` with `n^{1/m} ≥ m^{c·m}/(γδ)⁴` and `δ ≤ γ/c`, Circuit Value has a PCPP verifier
with robust soundness `(1 - γ/3)²·δ` at proximity `δ`, soundness error `s = 1 - (1 - γ/3)²·δ`, and
proof length, randomness and query count bounded by powers of
`generalMainConstructFixedQueryConstant c m n γ δ`.

The verifier is `exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL`. Its
proof-side query set on every line has the same size `(7|F| + |H|) + w`
(`generalWindowTiledCarrier` plus the tiling width `w`), with no repetition count `rep` of the
input positions, so the query count is the fixed power `base ^ c` rather than `base ^ (c·m)` as in
the untiled selection `exists_generalMainConstructExpectedRobust_selection`, whose query set has
size `(7|F| + |H|) + rep·|F|`. Compared with that selection, three choices change:

* the field is `blockExpField m n (baseTiledFieldExponent m ε γ)` rather than
  `blockWindowMainConstructField m n ε`: the density condition of the tiled threshold forces the
  extra `γ`-dependent exponent (`baseTiledDensity_forces_fieldExp`);
* the width is `generalWindowTiledWidth C slotUpper (γ/2/4) δ` and the tiling loss is
  `(γ/2)·δ/48`, which is the bound of `generalWindowTiledWidth_loss_le` at `η = γ/8`;
* there is no `rep`, so `PCP.BGHSV04.General.DummyFree.RepBound` is not used and the bound on the
  input length `hNbound` is an equality.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The proof-side query count -/

/-- At a field of size `2^{blockHeight m n + fieldExp}`, the proof-side query count
`bundledPhysicalGeneralQueryCount F |H| + |F|` equals `generalWindowTiledCarrier m n fieldExp`. -/
theorem baseTiledCarrier_eq {m n fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    bundledPhysicalGeneralQueryCount F (Fintype.card (Fin (blockHeight m n) → ZMod 2)) +
        Fintype.card F = generalWindowTiledCarrier m n fieldExp := by
  rw [card_binaryNameBlock, bundledPhysicalGeneralQueryCount_eq, hF, generalWindowTiledCarrier]
  ring

/-- If the input density `inputN / |F|^n` is at least `1`, the slot bound
`generalSamplingSlotUpper` of the Sampling window is at most `generalWindowTiledCarrier`. This is
the hypothesis `hslot` of `generalWindowTiledWidth_le_mul`. -/
theorem slotUpper_le_tiledCarrier {n inputN fieldExp : ℕ} (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hN : 0 < inputN)
    (hF : Fintype.card F = 2 ^ (blockHeight (n + 1) inputN + fieldExp))
    (hsd0 : 0 < samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    generalSamplingSlotUpper inputN n F samplingDelta ≤
      generalWindowTiledCarrier (n + 1) inputN fieldExp := by
  have hslotpos : 0 < generalSamplingSlotUpper inputN n F samplingDelta :=
    generalSamplingSlotUpper_pos inputN n F hsd0.le hμ
  have hS : (0 : ℝ) < ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) := by
    exact_mod_cast hslotpos
  have hratio := baseTiled_cardRatio_ge (samplingDelta := samplingDelta) F hN hF hsd0 hsd1 hμ
  have hone : (1 : ℝ) ≤ ((2 ^ (fieldExp * (n + 1)) : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ 2 ^ (fieldExp * (n + 1)) := Nat.one_le_two_pow
    exact_mod_cast this
  have hle : ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F := by
    rw [le_div_iff₀ hS] at hratio
    nlinarith [hratio, hS]
  have hcast : baseGeneralProofCardDen (2 ^ blockHeight (n + 1) inputN) F =
      ((generalWindowTiledCarrier (n + 1) inputN fieldExp : ℕ) : ℝ) := by
    have hnat : bundledPhysicalGeneralQueryCount F (2 ^ blockHeight (n + 1) inputN) +
        Fintype.card F = generalWindowTiledCarrier (n + 1) inputN fieldExp := by
      rw [bundledPhysicalGeneralQueryCount_eq, hF, generalWindowTiledCarrier]
      ring
    simp only [baseGeneralProofCardDen, hnat]
  rw [hcast] at hle
  exact_mod_cast hle

/-! ### 2. The query-count factors are fixed powers of the base -/

/-- If `2^{fieldExp} ≤ base^{kf}`, the tiling factor
`8·2^{fieldExp}·(1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉)` at `η = γ/8` is at most `base^{kf + 7}`, where `base`
is `generalMainConstructQueryBase m n γ δ`. -/
theorem baseTiledHead_le_pow_base {m n fieldExp kf : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hfe : 2 ^ fieldExp ≤ generalMainConstructQueryBase m n γ δ ^ kf) :
    8 * 2 ^ fieldExp * (1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊) ≤
      generalMainConstructQueryBase m n γ δ ^ (kf + 7) := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have h8 : (8 : ℕ) ≤ B ^ 2 := by nlinarith
  have hhead := tiledHead_le_pow_base (m := m) (n := n) hm hγ0 hγ1 hδ0 hδ1
  have hprod : 8 * 2 ^ fieldExp * (1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊) ≤
      B ^ 2 * B ^ kf * B ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul h8 hfe) hhead
  refine le_trans hprod (le_of_eq ?_)
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- The binary width `⌈4/(γδ)⌉·(bundleBits + eccBlockLength bundleBits)` (the balanced arity times
the §8.2 bundle and its block error-correcting code) is at most `base^{3 + (kE + (k + 6))}`, given
`2^e ≤ base^k` and `1 + expansion ≤ 4^{kE}`. -/
theorem baseTiledWidth_le_pow_base {m n e k kE : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (hk : 1 ≤ k)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hE : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤ 4 ^ kE)
    (hfield : 2 ^ e ≤ generalMainConstructQueryBase m n γ δ ^ k) :
    ⌈4 / (γ * δ)⌉₊ *
        (blockExpBundleBits m n e + eccBlockLength (blockExpBundleBits m n e)) ≤
      generalMainConstructQueryBase m n γ δ ^ (3 + (kE + (k + 6))) :=
  generalWindowBaseWidth_le_pow_base hm hn hk hγ0 hγ1 hδ0 hδ1 hE hfield

/-! ### 3. The side conditions `hτ`, `hlossbound` and `hslotw` -/

/-- **`hlossbound`.** The Claim-8.5 imbalance `slotUpper / w` of the tiled width at `η = γ/2/4`
is at most `(γ/2)·δ/48`, by `generalWindowTiledWidth_loss_le`. -/
theorem baseTiled_hlossbound {C slotUpper : ℕ} {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hC : 0 < C) :
    ((slotUpper : ℕ) : ℝ) /
        ((generalWindowTiledWidth C slotUpper (γ / 2 / 4) δ : ℕ) : ℝ) ≤ γ / 2 * δ / 48 := by
  have h := generalWindowTiledWidth_loss_le (C := C) (slotUpper := slotUpper)
    (γ := γ / 2 / 4) (δ := δ) (by linarith) hδ0 hC
  have hrw : γ / 2 / 4 * δ / 12 = γ / 2 * δ / 48 := by ring
  linarith [hrw ▸ h]

/-- **`hτ`.** If `samplingDelta ≤ γδ/4` and the tiling loss is `γδ/96`, then
`δ - samplingDelta/324 - γδ/96 ≥ 0`. -/
theorem baseTiled_hτ {samplingDelta γ δ : ℝ} (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hsd : samplingDelta ≤ γ * δ / 4) :
    0 ≤ δ - samplingDelta / 324 - γ / 2 * δ / 48 := by
  nlinarith

/-- **`hslotw`.** The tiled width at `η = γ/2/4` is at least the slot bound,
because `96/(γδ) ≥ 1`. -/
theorem baseTiled_hslotw {C slotUpper : ℕ} {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    slotUpper ≤ generalWindowTiledWidth C slotUpper (γ / 2 / 4) δ := by
  have hkey := generalWindowTiledWidth_ge_slot C slotUpper (γ / 2 / 4) δ
  have hs0 : (0 : ℝ) ≤ (slotUpper : ℝ) := Nat.cast_nonneg _
  have hηδ : (0 : ℝ) < γ / 2 / 4 * δ := by positivity
  have hsmall : γ / 2 / 4 * δ ≤ 12 := by nlinarith
  have hstep : (slotUpper : ℝ) ≤ 12 * (slotUpper : ℝ) / (γ / 2 / 4 * δ) := by
    rw [le_div_iff₀ hηδ]
    nlinarith
  have : (slotUpper : ℝ) ≤ ((generalWindowTiledWidth C slotUpper (γ / 2 / 4) δ : ℕ) : ℝ) := by
    linarith
  exact_mod_cast this

/-! ### 4. The universal constant -/

/-- The universal constant `c` of the selection: the sum of the six requirements on `c` that the
proof of `exists_generalBaseTiledMainConstructExpectedRobust_selection` uses. Each summand depends
only on `ε`, `α` and the threshold constant `c₀`, never on `m`, since `c` is chosen before `m`. -/
def baseTiledMainConstructConstant (ε α : ℝ) (c₀ : ℕ) : ℕ :=
  (2 * (20 * ((⌈1 / ε⌉₊ + 2) + 1) + (baseTiledDensityBits ε + 1 + 1)) +
      (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) + 25) +
    2 * c₀ +
    (37 + baseTiledDensityBits ε + Nat.clog 2 ⌈1 / ε⌉₊ +
      Nat.clog 2 (8 * generalWindowSamplingScale ε)) +
    (64 + baseTiledDensityBits ε + blockExpSeedConstant ε α) +
    (2 + Nat.clog 2 ⌈1 / α⌉₊) + 1

theorem baseTiledMainConstructConstant_pos (ε α : ℝ) (c₀ : ℕ) :
    0 < baseTiledMainConstructConstant ε α c₀ := by
  unfold baseTiledMainConstructConstant
  omega

/-- **The query clause at the fixed exponent `c`.** The binary query count
`generalBaseTiledPackagedQueryCount` with the tiled width and the binary width times the
Lemma 2.11 walk length is at most `base^c · 2^{blockHeight m n}`.

The four factors (the tiling factor `8·2^{fieldExp}·(1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉)`, the balanced arity
`L`, the §8.2 bundle with its block code, and the walk length) are each a fixed power of the base,
and there is no `rep`, so their exponents add up to a constant rather than a multiple of `m`. -/
theorem baseTiled_queryClause {c m n slotUpper : ℕ} {ε γ δ : ℝ}
    (hm : 2 ≤ m) (hn : 0 < n) (hε0 : 0 < ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hslot : slotUpper ≤ generalWindowTiledCarrier m n (baseTiledFieldExponent m ε γ))
    (hc : 2 * (20 * (⌈1 / ε⌉₊ + 2 + 1) + (baseTiledDensityBits ε + 1 + 1)) +
      (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) + 25 ≤ c) :
    generalBaseTiledPackagedQueryCount m n (baseTiledFieldExponent m ε γ)
        (generalWindowTiledWidth (generalWindowTiledCarrier m n (baseTiledFieldExponent m ε γ))
          slotUpper (γ / 2 / 4) δ)
        ((⌈4 / (γ * δ)⌉₊ * (blockExpBundleBits m n (baseTiledFieldExponent m ε γ) +
            eccBlockLength (blockExpBundleBits m n (baseTiledFieldExponent m ε γ)))) *
          goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ
            (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
      generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n := by
  have hk₀ : ⌈1 / ε⌉₊ + 2 ≤ 4 ^ (⌈1 / ε⌉₊ + 2) := (Nat.lt_pow_self (by norm_num)).le
  have hE : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤
      4 ^ (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) := (Nat.lt_pow_self (by norm_num)).le
  have hfepow := pow_baseTiledFieldExponent_le_pow_base (m := m) (k := ⌈1 / ε⌉₊ + 2)
    hm (by omega) n hε0 hγ0 δ hk₀
  have hhead := baseTiledHead_le_pow_base (m := m) (n := n) hm hγ0 hγ1 hδ0 hδ1 hfepow
  have hwidth := baseTiledWidth_le_pow_base (m := m) (n := n)
    (e := baseTiledFieldExponent m ε γ) hm hn (by omega) hγ0 hγ1 hδ0 hδ1 hE hfepow
  have hwalk := goldreichWalkLengthBound_le_pow_nine (m := m) (n := n) hm hγ0 hγ1 hδ0 hδ1
  have hcarrier := generalBaseTiledCarrier_add_width_le (m := m) (n := n)
    (fieldExp := baseTiledFieldExponent m ε γ) (slotUpper := slotUpper) (η := γ / 2 / 4)
    (δ := δ) (by linarith) hδ0 hslot
  have hone : 1 ≤ generalMainConstructQueryBase m n γ δ :=
    one_le_generalMainConstructQueryBase hm n γ δ
  have hstep : (8 * 2 ^ baseTiledFieldExponent m ε γ *
        (1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊)) *
      ((⌈4 / (γ * δ)⌉₊ * (blockExpBundleBits m n (baseTiledFieldExponent m ε γ) +
          eccBlockLength (blockExpBundleBits m n (baseTiledFieldExponent m ε γ)))) *
        goldreichWalkLengthBound (1 - (1 - γ / 3) ^ 2 * δ) γ
          (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
      generalMainConstructFixedQueryConstant c m n γ δ := by
    refine le_trans (Nat.mul_le_mul hhead (Nat.mul_le_mul hwidth hwalk)) ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hone (by omega)
  calc generalBaseTiledPackagedQueryCount m n (baseTiledFieldExponent m ε γ) _ _
      ≤ (8 * 2 ^ baseTiledFieldExponent m ε γ *
          (1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊) *
            2 ^ blockHeight m n) * _ :=
        Nat.mul_le_mul_right _ hcarrier
    _ = ((8 * 2 ^ baseTiledFieldExponent m ε γ *
          (1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊)) * _) *
            2 ^ blockHeight m n := by ring
    _ ≤ generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n :=
        Nat.mul_le_mul_right _ hstep

/-! ### 5. The selection -/

set_option maxHeartbeats 4000000 in
/-- **Parameter selection for the tiled, dummy-free Main Construct.** There is `c > 0` such that for
all `n > 0`, `m ≥ 2` and `δ, γ ∈ (0, 1/2)` with `n^{1/m} ≥ m^{c·m}/(γδ)⁴` and `δ ≤ γ/c`, Circuit
Value has a PCPP verifier with proximity `δ`, soundness error `s = 1 - (1 - γ/3)²·δ`, robust
soundness `(1 - γ/3)²·δ` and a satisfiable local test for every input and random string. Writing
`K = generalMainConstructFixedQueryConstant c m n γ δ` (`= base^c`), the proof length is at most
`K^m·2^m·5(3n + 19)`, the randomness at most `10m·blockedRouteDimension m n` times the sixth power
of that, and the query count, with the width multiplied by the Lemma 2.11 walk length, at most
`K·2^{blockHeight m n}`.

The proof instantiates `exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL` at

* `ε = bsvwEpsilon α`, `fieldExp = baseTiledFieldExponent m ε γ`,
  `F = blockExpField m n fieldExp` (the enlarged field the density condition forces);
* `samplingDelta = generalWindowSamplingParam ε (γ/2) δ / 2`, with `γ` halved to pay for the
  balanced arity's factor `1/L`;
* `L = ⌈4/(γδ)⌉`, `bundleBits = blockExpBundleBits m n fieldExp`,
  `width = L·(bundleBits + eccBlockLength bundleBits)`;
* `w = generalWindowTiledWidth (7|F| + |H|) slotUpper (γ/2/4) δ` and tiling loss `(γ/2)·δ/48`;
* `s = 1 - (1 - γ/3)²·δ`. -/
theorem exists_generalBaseTiledMainConstructExpectedRobust_selection :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 4 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen fieldExp w width : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand) (s : ℝ),
            0 < width ∧ 0 ≤ s ∧ s < 1 ∧ s = 1 - (1 - γ / 3) ^ 2 * δ ∧
            proofLen ≤ generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                (2 ^ m * (5 * (3 * n + 19))) ∧
            @Fintype.card Rand randFintype ≤
                10 * m * blockedRouteDimension m n *
                  (generalMainConstructFixedQueryConstant c m n γ δ ^ m *
                    (2 ^ m * (5 * (3 * n + 19)))) ^ 6 ∧
            generalBaseTiledPackagedQueryCount m n fieldExp w
                (width * goldreichWalkLengthBound s γ (γ * ((1 - γ / 3) ^ 2 * δ) / 3)) ≤
              generalMainConstructFixedQueryConstant c m n γ δ * 2 ^ blockHeight m n ∧
            ∃ V : PCPPVerifier (CircuitValueInput n) n proofLen 1
                (generalBaseTiledPackagedQueryCount m n fieldExp w width) Rand
                (circuitValueLanguage n) δ s,
              (∀ (x : CircuitValueInput n) (R : Rand), Set.Nonempty
                {q : Fin (generalBaseTiledPackagedQueryCount m n fieldExp w width) →
                    Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R q}) ∧
                V.RobustSoundness ((1 - γ / 3) ^ 2 * δ) := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL
  have hε0 : 0 < bsvwEpsilon α := bsvwEpsilon_pos hα
  have hε100 : bsvwEpsilon α ≤ 1 / 100 := bsvwEpsilon_le_hundredth α
  have hεα : bsvwEpsilon α / 2 ^ 28 ≤ α := by
    have h := bsvwEpsilon_le_alpha_scaled α
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 28)]
    linarith
  obtain ⟨c₀, hc₀pos, hc₀⟩ := exists_generalBaseTiled_universalConstant (bsvwEpsilon α) hε0 hε100
  refine ⟨baseTiledMainConstructConstant (bsvwEpsilon α) α c₀,
    baseTiledMainConstructConstant_pos _ _ _, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize4 hδγ
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hsize := size_hypothesis_of_fourth hγ0 hγ1 hδ0 hδ1 hsize4
  have hγh0 : (0 : ℝ) < γ / 2 := by linarith
  have hγh1 : γ / 2 < 1 / 2 := by linarith
  have he : 0 < baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ :=
    baseTiledFieldExponent_pos _ _ _
  have he14 : 14 ≤ baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ := by
    have h1 := fourteen_le_blockWindowFieldExponent (d + 1) (bsvwEpsilon α)
    have h2 := blockWindowFieldExponent_le_baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ
    omega
  -- the sampling parameter
  have hu0 : 0 < generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ :=
    generalWindowSamplingParam_pos hε0 hγh0 hδ0
  have hu : generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ≤ γ / 2 * δ :=
    generalWindowSamplingParam_le_mul _ _ _
  have hu1 : generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ≤ 1 := by nlinarith
  have huA : (γ * δ) ^ 3 ≤
      ((8 * generalWindowSamplingScale (bsvwEpsilon α) : ℕ) : ℝ) *
        generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ ^ 3 := by
    have hscale := generalWindowSamplingParam_scale (ε := bsvwEpsilon α) hε0 hγh0 hγh1 hδ0 hδ1
    push_cast
    nlinarith [hscale]
  -- Claim 8.5's size bound and Claim 8.1's height, at the enlarged exponent
  have hsizeB := baseTiledSize_of_hypothesis (n := n) (m := d + 1)
    (A := 8 * generalWindowSamplingScale (bsvwEpsilon α)) (ε := bsvwEpsilon α)
    (u := generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ) hm
    (Nat.mul_pos (by norm_num) (generalWindowSamplingScale_pos _))
    (by unfold baseTiledMainConstructConstant; omega) hγ0 hγ1 hδ0 hδ1 huA hsize4
  have hheight : blockBsvwHeightThreshold (d + 1) α ≤
      blockHeight (d + 1) n + baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ :=
    blockBsvwHeight_of_hypothesis hm (by unfold baseTiledMainConstructConstant; omega)
      hγ0 hγ1 hδ0 hδ1 hsize
  -- the small-bias family of Alon–Goldreich–Håstad–Peralta
  have hfits := baseTiledSeedFits (n := n) (d := d) (ε := bsvwEpsilon α) (α := α) hd1 hε0 hα
    hγ0 hγ1 hδ0 hδ1 (by unfold baseTiledMainConstructConstant; omega) hsize4
  obtain ⟨Y, hYfin, hYne, direction, pivot, hdirY, _hpivot, hsmall, hcardY0⟩ :=
    exists_blockExpBsvw_canonicalLineSampler (k := d) (n := n)
      (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) (α := α)
      (u := generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ) he hα hu0 hfits
  have hcardY := blockExpBsvw_cardY_le hcardY0 hfits
  have hbb : 0 < blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) :=
    blockExpBundleBits_pos (Nat.succ_pos d) he n
  -- the line density
  have hline := blockExpField_lineDensity_of_size (d := d) (N := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) he hn hsizeB
  have hμ1 : 1 ≤ (n : ℝ) /
      (Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling (by positivity)
      (by linarith [generalWindowSamplingParam_le_one (ε := bsvwEpsilon α) hγh0 hγh1 hδ1])
      (by positivity) hline
  -- the field's cardinality, the proof-side query count and the tiling width
  have hFcard : Fintype.card (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) =
      2 ^ (blockHeight (d + 1) n + baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) :=
    blockExpField_card he (d + 1) n
  have hsd0 : (0 : ℝ) < generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2 := by positivity
  have hsd1 : generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2 ≤ 1 :=
    generalWindowSamplingParam_le_one hγh0 hγh1 hδ1
  have hslotle := slotUpper_le_tiledCarrier (n := d) (inputN := n)
    (fieldExp := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    hn hFcard hsd0 hsd1 hμ1
  have hCtpos : 0 < generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) := by
    have := Nat.two_pow_pos (blockHeight (d + 1) n)
    simp only [generalWindowTiledCarrier]
    omega
  have hCeq := baseTiledCarrier_eq (m := d + 1) (n := n)
    (fieldExp := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) _ hFcard
  have hwpos : 0 < generalWindowTiledWidth (generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (generalSamplingSlotUpper n d (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2)) (γ / 2 / 4) δ := by
    have hin : 0 < generalWindowInputWidth (generalWindowTiledCarrier (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) (γ / 2 / 4) :=
      generalWindowInputWidth_pos hCtpos (by linarith)
    unfold generalWindowTiledWidth
    omega
  -- the two density conditions
  have hfactor : 0 < spielmanRobustFactor (blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbb)
  have hexpDensity : baseTiledDensityExponent (bsvwEpsilon α) γ ≤
      baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ * (d + 1) :=
    baseTiledDensityExponent_le_mul (Nat.succ_pos d) _ _
  have hdA := baseTiled_hdensityAlg (n := d) (inputN := n)
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    hn hbb hFcard hsd0 hsd1 hμ1 hε0 hγ0 hexpDensity
  have hdB := baseTiled_hdensityArm (n := d) (inputN := n)
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    hn hbb hFcard hsd0 hsd1 hμ1 hε0 hε100 hγ0 hexpDensity
  -- the universal constant
  have hc₀le : δ ≤ γ / 2 / (c₀ : ℝ) := by
    have hnat : 2 * c₀ ≤ baseTiledMainConstructConstant (bsvwEpsilon α) α c₀ := by
      unfold baseTiledMainConstructConstant; omega
    have hcast : ((2 * c₀ : ℕ) : ℝ) ≤
        ((baseTiledMainConstructConstant (bsvwEpsilon α) α c₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2c₀ : (0 : ℝ) < ((2 * c₀ : ℕ) : ℝ) := by
      have : 0 < 2 * c₀ := by omega
      exact_mod_cast this
    have hmono : γ / ((baseTiledMainConstructConstant (bsvwEpsilon α) α c₀ : ℕ) : ℝ) ≤
        γ / ((2 * c₀ : ℕ) : ℝ) := div_le_div_of_nonneg_left hγ0.le h2c₀ hcast
    have hrw : γ / ((2 * c₀ : ℕ) : ℝ) = γ / 2 / (c₀ : ℝ) := by push_cast; ring
    linarith [hrw ▸ hmono]
  obtain ⟨cc, hcc0, hccAlg, hccArm, hccδ⟩ :=
    hc₀ (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      δ (γ / 2) hbb hc₀le
  -- the robustness threshold
  have hh : Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2) ≤
      Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) := by
    rw [card_binaryNameBlock, hFcard]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hthr := bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness
    (generalSamplingSlotUpper n d (blockExpField (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2))
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
    (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    (ε := bsvwEpsilon α) (c := cc)
    hh hγh0 hγh1 hδ0 (by linarith) hε0 hε100 hsd0 (by linarith) hfactor hcc0 hccAlg hccArm hccδ
    (by rw [card_binaryNameBlock]; exact hdA) (by rw [card_binaryNameBlock]; exact hdB)
  rw [hCeq] at hthr
  have hL : 0 < ⌈4 / (γ * δ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hthrBal := generalBaseTiledBalancedThreshold_ge_of_halved
    (generalWindowTiledWidth (generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (generalSamplingSlotUpper n d (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2)) (γ / 2 / 4) δ)
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
    (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    ⌈4 / (γ * δ)⌉₊
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    hγ0 hγ1 hδ0 le_rfl hthr
  -- the verifier
  obtain ⟨V, hVsound, hVlocal⟩ :=
    hVall ⌈4 / (γ * δ)⌉₊ hL _ hwpos
      (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) Y n
      (blockHeight (d + 1) n + baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) d
      (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (blockExpBsvwBias (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) α
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ))
      (bsvwEpsilon α) (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2) δ
      ((1 - γ / 3) ^ 2 * δ) (γ / 2 * δ / 48)
      (blockExpFieldBasis he (d + 1) n)
      (four_le_blockExp_fieldBits (by omega) (d + 1) n)
      (blockHeight_le_blockExp_fieldBits (d + 1) n _)
      (constantGateType_card_le_blockExpField_card (by omega) (d + 1) n)
      direction hdirY
      (le_of_eq (blockExp_generalWindow_hcardEq he (d + 1) n))
      (blockExp_generalWindow_hcardEq he (d + 1) n) hn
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
      (blockExpField_hFsize (Nat.succ_pos d) hε0 he
        (blockWindowFieldExponent_le_baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (two_le_two_pow_of_pos hbb) hbb hsd0 hsd1
      (generalWindowSamplingParam_lt_delta hγh1 hδ0) (by linarith)
      (blockExpField_samplingParam_atBsvw (Nat.succ_pos d) he hn hu0 hsizeB)
      (blockExpField_proofParam_atBsvw (Nat.succ_pos d) he hu0 hu1 hsizeB)
      (baseTiled_hslotw hγ0 hγ1 hδ0 hδ1)
      (baseTiled_hlossbound hγ0 hδ0 hCtpos)
      (baseTiled_hτ hγ1 hδ0 (by linarith))
      hthrBal
  -- the binary query count
  have hρ0 : (0 : ℝ) < (1 - γ / 3) ^ 2 * δ := expectedRobustness_pos hγ1 hδ0
  have hρ1 : (1 - γ / 3) ^ 2 * δ ≤ 1 := expectedRobustness_le_one hγ0 hγ1 hδ1
  have hQ := generalBaseTiledPackagedQueryCount_eq_balancedBinary (d + 1) n
    (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)
    (generalWindowTiledWidth (generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (generalSamplingSlotUpper n d (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2)) (γ / 2 / 4) δ)
    ⌈4 / (γ * δ)⌉₊
    (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    (blockExpField (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) hFcard
  -- the two size clauses: the proof length and the randomness
  have hk₀ : ⌈1 / bsvwEpsilon α⌉₊ + 2 ≤ 4 ^ (⌈1 / bsvwEpsilon α⌉₊ + 2) :=
    (Nat.lt_pow_self (by norm_num)).le
  have hEpow : 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion ≤
      4 ^ (1 + _root_.Codes.Spielman.spielmanECCFamily.expansion) := (Nat.lt_pow_self (by norm_num)).le
  have hfepow := pow_baseTiledFieldExponent_le_pow_base (m := d + 1)
    (k := ⌈1 / bsvwEpsilon α⌉₊ + 2) hm (by omega) n hε0 hγ0 δ hk₀
  have hwidthpow := baseTiledWidth_le_pow_base (m := d + 1) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) hm hn (by omega)
    hγ0 hγ1 hδ0 hδ1 hEpow hfepow
  have hbbpow := le_trans (Nat.le_mul_of_pos_left _ hL) hwidthpow
  have hYnat : Fintype.card Y ≤
      Fintype.card (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) ^ (d + 1) := by
    exact_mod_cast hcardY
  have hexpsum := exponent_sum_le (m := d + 1) (Nat.succ_pos d)
    (c := baseTiledMainConstructConstant (bsvwEpsilon α) α c₀)
    (k := 20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1) + (baseTiledDensityBits (bsvwEpsilon α) + 1 + 1))
    (kE := 1 + _root_.Codes.Spielman.spielmanECCFamily.expansion)
    (by unfold baseTiledMainConstructConstant; omega)
  have hexpmul : (20 * (⌈1 / bsvwEpsilon α⌉₊ + 2 + 1) +
        (baseTiledDensityBits (bsvwEpsilon α) + 1 + 1)) * (d + 1) ≤
      baseTiledMainConstructConstant (bsvwEpsilon α) α c₀ * (d + 1) :=
    Nat.mul_le_mul_right _ (by unfold baseTiledMainConstructConstant; omega)
  have hproofLen := baseTiled_proofLen_le (m := d + 1) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)
    (c := baseTiledMainConstructConstant (bsvwEpsilon α) α c₀)
    (bundleBits := blockExpBundleBits (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
    (Nat.succ_pos d) _ hFcard hfepow hbbpow hexpsum
  have hrandcard := baseTiled_randCard_le (d := d) (n := n)
    (e := baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)
    (c := baseTiledMainConstructConstant (bsvwEpsilon α) α c₀)
    (nonzeroDirectionPivot direction hdirY) hFcard hYnat hfepow hexpmul
    (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
  refine ⟨binaryProofLength
      (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (bundledProofLength (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) (d + 1)),
    baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ,
    generalWindowTiledWidth (generalWindowTiledCarrier (d + 1) n
      (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
      (generalSamplingSlotUpper n d (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))
        (generalWindowSamplingParam (bsvwEpsilon α) (γ / 2) δ / 2)) (γ / 2 / 4) δ,
    ⌈4 / (γ * δ)⌉₊ *
      (blockExpBundleBits (d + 1) n (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ) +
        eccBlockLength (blockExpBundleBits (d + 1) n
          (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ))),
    GeneralTestRandom (blockExpField (d + 1) n
        (baseTiledFieldExponent (d + 1) (bsvwEpsilon α) γ)) Y
      (5 * blockedRouteDimension (d + 1) n) d
      (Fintype.card (Fin (blockHeight (d + 1) n) → ZMod 2))
      (nonzeroDirectionPivot direction hdirY),
    inferInstance,
    nonempty_generalTestRandom _ (by
      have h1 := blockHeight_pos (Nat.succ_pos d) n
      have : 0 < blockedRouteDimension (d + 1) n := Nat.mul_pos (Nat.succ_pos d) h1
      omega),
    1 - (1 - γ / 3) ^ 2 * δ,
    Nat.mul_pos hL (by omega), by linarith, by linarith, rfl, hproofLen, hrandcard, ?_, ?_⟩
  · exact baseTiled_queryClause hm hn hε0 hγ0 hγ1 hδ0 hδ1 hslotle
      (by unfold baseTiledMainConstructConstant; omega)
  · rw [← hQ]
    exact ⟨V, hVlocal, hVsound⟩

end

end
end PCP.BGHSV04
