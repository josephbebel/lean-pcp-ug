import PCP.BGHSV04.General.Window.BalancedUniform

/-!
# Why the balanced arity width `L` is chosen after `γ` and `δ`

The balanced Sampling-window verifier theorems quantify the balanced-arity width `L` inside the
low-degree constant `α` (from the low-degree test analysis of Ben-Sasson–Sudan–Vadhan–Wigderson):
`exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL` is stated as

`∃ α, 0 < α ∧ ∀ L, 0 < L → ∀ rep, …`.

This file proves the arithmetic that forces this order. With `L` quantified before `α`, the
parameter selection of `exists_generalMainConstructExpectedRobust` would be circular, for the same
reason as with `rep` quantified before `α`:

* the Main Construct's universal constant `c` is chosen before `γ` and `δ`;
* `c ≥ 192/α`. The hypothesis `hcAlg` of `exists_rep_generalSamplingWindow_ge_expectedRobustness`
  reads `12 ≤ c·spielmanRobustFactor·(share·(ε/2^29)/8)` with `spielmanRobustFactor ≤ 1` and
  `share ≤ 1`, so `c ≥ 12·2^32/ε` (`windowConstant_ge_of_cAlg`); and the soundness hypothesis `hεα`
  reads `ε/2^28 ≤ α`, so `c ≥ 192/α` (`windowConstant_ge_of_alpha`). Hence `c` depends on `α`;
* with the order `∀ L, ∃ α`, `α` would depend on `L`;
* and `L` must depend on `γ·δ`: `balancedArityPrice_forces_L_ge` shows that the `1/L` subtracted by
  the balanced threshold `bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold` forces
  `L ≥ 1/(γ·δ)` whenever `RobustSoundness ((1 - γ/3)²·δ)` is obtained from a threshold bounded by
  the proximity parameter `δ`. The window threshold
  `bundledPhysicalGeneralWindowWeightedRobustThreshold` is such a threshold: it is a `min`
  whose last term is `(weight)·(δ - samplingDelta/324)·(1 - samplingDelta/2)` with a weight
  below `1`, so the hypothesis `hx : x ≤ δ` of the lemma holds for it.

So `c → α → L → (γ, δ) → c` would be a cycle, and no choice of `L` before `γ` and `δ` avoids it.

The order `∃ α, ∀ L` is available because `α` does not depend on `L`: the proof of
`exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL` takes it from the `L`-free
`exists_padGeneralWindow_soundness_constantAlpha` unchanged, as it does for `rep`. §4 lists the
`L`-uniform statements. §§1–3 contain the arithmetic, in particular
`generalWindowBalancedThreshold_ge_of_halved`, which pays the `1/L` out of the slack gained by
halving `γ`, at `L = ⌈4/(γδ)⌉`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! ### 1. The `1/L` price forces `L ≳ 1/(γ·δ)` -/

/-- The arithmetic core of the cycle: the balanced arity subtracts `t = 1/L` from a quantity `x`
that never exceeds the proximity parameter `δ`, and the result still has to clear
`(1 - γ/3)²·δ`.  Hence `t ≤ γ·δ`. -/
theorem balancedArityPrice_le {δ γ x t : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hx : x ≤ δ) (h : (1 - γ / 3) ^ 2 * δ ≤ x - t) : t ≤ γ * δ := by
  nlinarith [mul_pos hγ0 hδ0, mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le]

/-- **The balanced arity width cannot be chosen before `γ` and `δ`.**

If the balanced threshold `x - 1/L` is at least Theorem 3.1's expected robustness `(1 - γ/3)²·δ`
and `x ≤ δ`, then `L ≥ 1/(γ·δ)`. Since `γ` and `δ` are universally quantified inside the Main
Construct's `∃ c`, the constant `α`, and hence `c`, must not depend on `L`; this is the formal
content of the quantifier-order argument of the module docstring. -/
theorem balancedArityPrice_forces_L_ge {δ γ x : ℝ} {L : ℕ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hL : 0 < L) (hx : x ≤ δ)
    (h : (1 - γ / 3) ^ 2 * δ ≤ x - 1 / (L : ℝ)) : 1 / (γ * δ) ≤ (L : ℝ) := by
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep : 1 / (L : ℝ) ≤ γ * δ := balancedArityPrice_le hγ0 hδ0 hx h
  rw [div_le_iff₀ hLR] at hstep
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ * δ)]
  nlinarith [hstep]

/-! ### 2. The universal constant is forced to dominate `1/α` -/

/-- **`hcAlg` forces `c ≥ 12·2^32/ε`.** If `0 ≤ fac ≤ 1`, `share ≤ 1`, `c ≥ 0` and
`12 ≤ c·fac·(share·(ε/2^29)/8)`, then `12·2^32/ε ≤ c`. It applies with
`fac = spielmanRobustFactor` (at most `1` by `spielmanRobustFactor_le_one`) and `share` the
proof-side weight. -/
theorem windowConstant_ge_of_cAlg {c fac share ε : ℝ} (hfac0 : 0 ≤ fac) (hfac : fac ≤ 1)
    (hshare : share ≤ 1) (hε0 : 0 < ε) (hc0 : 0 ≤ c)
    (h : 12 ≤ c * fac * (share * (ε / 2 ^ 29) / 8)) :
    12 * 2 ^ 32 / ε ≤ c := by
  have hstep : c * fac * (share * (ε / 2 ^ 29) / 8) ≤ c * ε / 2 ^ 32 := by
    nlinarith [mul_nonneg hc0 hε0.le, mul_nonneg (mul_nonneg hc0 hfac0) hε0.le,
      mul_nonneg hc0 hfac0]
  rw [div_le_iff₀ hε0]
  nlinarith [h, hstep]

/-- **`hεα` turns `c ≥ 12·2^32/ε` into `c ≥ 192/α`.**

The low-degree hypothesis of the soundness theorem is `ε/2^28 ≤ α`, so `1/ε ≥ 1/(α·2^28)`. -/
theorem windowConstant_ge_of_alpha {c α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε)
    (hεα : ε / 2 ^ 28 ≤ α) (h : 12 * 2 ^ 32 / ε ≤ c) : 192 / α ≤ c := by
  have hεle : ε ≤ α * 2 ^ 28 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 28)] at hεα
    linarith
  have hmono : 192 / α ≤ 12 * 2 ^ 32 / ε := by
    rw [div_le_div_iff₀ hα hε0]
    nlinarith [hε0.le, hα.le]
  linarith

/-! ### 3. Paying the `1/L` price out of the `γ`-halving slack

`balancedArityPrice_forces_L_ge` says `L ≥ 1/(γδ)` is necessary. It is also sufficient, at
`L = ⌈4/(γδ)⌉`, provided the unbalanced threshold is taken at the halved soundness error `γ/2`:
`(1 - γ/6)²·δ` exceeds `(1 - γ/3)²·δ` by `(γ/3 - γ²/12)·δ ≥ (7γ/24)·δ > γδ/4 ≥ 1/L`. Halving `γ`
costs only a factor `2` in the `δ ≤ γ/(4c)` hypothesis of
`exists_rep_generalSamplingWindow_ge_expectedRobustness`, which the choice of `c` absorbs. -/

/-- The balanced arity width `L = ⌈4/(γδ)⌉` satisfies `1/L ≤ γδ/4`. -/
theorem one_div_balancedArityWidth_le {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ) :
    1 / (⌈4 / (γ * δ)⌉₊ : ℝ) ≤ γ * δ / 4 := by
  have hpos : (0 : ℝ) < 4 / (γ * δ) := by positivity
  have hceil : 4 / (γ * δ) ≤ (⌈4 / (γ * δ)⌉₊ : ℝ) := Nat.le_ceil _
  have hstep : 1 / (⌈4 / (γ * δ)⌉₊ : ℝ) ≤ 1 / (4 / (γ * δ)) :=
    one_div_le_one_div_of_le hpos hceil
  have hrw : 1 / (4 / (γ * δ)) = γ * δ / 4 := by
    field_simp
  linarith [hstep, hrw.le, hrw.ge]

/-- The slack between the expected robustness at soundness error `γ/2` and at `γ`: for
`0 < γ < 1/2` and `δ > 0`, `(1 - γ/3)²·δ + γδ/4 ≤ (1 - γ/6)²·δ`. -/
theorem expectedRobustness_halved_gap {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) :
    (1 - γ / 3) ^ 2 * δ + γ * δ / 4 ≤ (1 - (γ / 2) / 3) ^ 2 * δ := by
  nlinarith [mul_pos hγ0 hδ0, mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le]

/-- **The `1/L` price is affordable.**  If the unbalanced threshold clears the expected robustness
at the *halved* soundness error `γ/2`, then subtracting `1/L` for any `L ≥ ⌈4/(γδ)⌉` still clears it
at `γ`.  This is the arithmetic behind `L = Θ(1/(γδ))` in the parameter selection. -/
theorem balancedThreshold_ge_of_halved {x γ δ : ℝ} {L : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 < δ) (hL : ⌈4 / (γ * δ)⌉₊ ≤ L)
    (hx : (1 - (γ / 2) / 3) ^ 2 * δ ≤ x) :
    (1 - γ / 3) ^ 2 * δ ≤ x - 1 / (L : ℝ) := by
  have hceilpos : 0 < ⌈4 / (γ * δ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hLR : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hcast : ((⌈4 / (γ * δ)⌉₊ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hceilR : (0 : ℝ) < ((⌈4 / (γ * δ)⌉₊ : ℕ) : ℝ) := by exact_mod_cast hceilpos
  have hmono : 1 / (L : ℝ) ≤ 1 / (⌈4 / (γ * δ)⌉₊ : ℝ) := one_div_le_one_div_of_le hceilR hcast
  have hprice := one_div_balancedArityWidth_le hγ0 hδ0
  have hgap := expectedRobustness_halved_gap hγ0 hγ1 hδ0
  linarith

/-- **The balanced window threshold from the unbalanced one at `γ/2`.** If the window threshold
`bundledPhysicalGeneralWindowWeightedRobustThreshold` is at least `(1 - γ/6)²·δ` and
`L ≥ ⌈4/(γδ)⌉`, then the balanced threshold is at least `(1 - γ/3)²·δ`.

This is the hypothesis `hthreshold` of
`exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlpha`, obtained from the conclusion of
`exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow`
applied at soundness error `γ/2`. -/
theorem generalWindowBalancedThreshold_ge_of_halved
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hL : ⌈4 / (γ * δ)⌉₊ ≤ L)
    (hthr : (1 - (γ / 2) / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
        nodeCount bundleBits inputN n F ε samplingDelta δ) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep slotUpper inputRepeat
        proofRepeat nodeCount bundleBits inputN n L F ε samplingDelta δ := by
  rw [bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold_eq]
  exact balancedThreshold_ge_of_halved hγ0 hγ1 hδ0 hL hthr


/-! ### 4. The verifier theorems with `L` inside `∃ α`

The order `∃ α, ∀ L, ∀ rep` is used in
`exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL`,
`exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq` and
`exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL`. In these proofs `α` comes
from the `L`-free `exists_padGeneralWindow_soundness_constantAlpha`, and `L` appears only in
`balancedQueryCount … L` and in the `1/L` of the balanced threshold, both under the `∃ α`. The
fixed-`L` statements `exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlpha`,
`exists_blockPaddedGeneralWindowBalancedNamedVerifierAlpha_of_routeDimension_eq` and
`exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlpha` follow directly. -/

end

end
end PCP.BGHSV04
