import PCP.BGHSV04.General.ExactWeightedDispatch
import PCP.BGHSV04.General.Parameters.SamplingNumerics

/-!
# The exact-weighted general-`m` threshold cannot reach Theorem 3.1's expected robustness

`PCP.BGHSV04.General.FullCarrier.PCPP` builds the general-`m` `PCPPVerifier` and proves
`RobustSoundness rho` for every

```
rho ≤ bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
        bundleBits inputN n F ε samplingDelta inputFarDelta.
```

For this robustness to be useful, the threshold must reach Theorem 3.1's expected robustness
`(1 - γ/3)²·δ`.  `PCP.BGHSV04.General.Parameters.SamplingNumerics` proves this for the per-line
base threshold `bundledPhysicalGeneralBaseRobustThreshold`
(`exists_rep_blockMainConstructField_generalBaseRobustThreshold_atConstant`).  This file shows that
it fails for `bundledPhysicalGeneralExactWeightedRobustThreshold`, and that the failure lies in the
threshold itself, not in the proof.

**The obstruction.**  `bundledPhysicalGeneralExactWeightedRobustThreshold` normalizes every share by

```
M = bundledPhysicalGeneralFullQueryCountRep rep F h = (6|F| + h) + |F| + rep·|F|,
```

an upper bound on the number of query positions that does not depend on the random string
(`PCP.BGHSV04.General.FullCarrier.Basic`).  In it the `rep`-fold repeated Proximity input slot is
counted at its worst case `rep·|F|`, one whole line, while the mass of the input term is the
Sampling Lemma lower bound `rep·(1 - sd/648)·(K/|F|^{m-1})`.  The input share is therefore capped
by the global input density `μ = K/|F|^m`, whatever `rep` is:
`bundledPhysicalGeneralExactWeightedRobustThreshold_le_inputDensity` shows the whole threshold is at
most `μ · inputFarDelta`.

Repeating the input queries does not help: numerator and denominator both grow like `rep`, and
their ratio stays at most `μ`.  In the per-line base threshold, by contrast, the denominator is
`(7|F| + h) + rep·K_line` with `K_line` the actual slot size, so the input share tends to `1`, which
is what `exists_rep_shares_of_slotBounds` uses.

**Over the §6.2 field the gap is a factor of ten.**  `|F|^m` dominates the padded node count
`5(3n + 19) ≥ 15n` (`size_le_blockMainConstructField_card_pow`), so `μ ≤ 1/15`, while
`(1 - γ/3)² > 25/36` for `γ < 1/2`.  Hence
`blockMainConstructField_generalExactWeighted_lt_expectedRobustness`: over that field the threshold
is strictly below Theorem 3.1's expected robustness, for every `rep`, every weighting, and every
choice of the universal constant.

**Consequence.**  A `rho` that reaches Theorem 3.1's expected robustness needs a per-line count of
the query positions: `Nat.card (bundledPhysicalGeneralFullQuerySlotRep …)`, or the Sampling Lemma
upper window `(7|F| + h) + rep·(1 + sd/648)·(K/|F|^{m-1})`.  With such a count the threshold is
reached by `exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness`.

The soundness argument against the Sampling window is in

* `PCP.BGHSV04.General.Window.Threshold`: `bundledPhysicalGeneralWindowWeightedRobustThreshold` and
  `exists_rep_generalSamplingWindow_ge_expectedRobustness`, the positive counterpart of
  `blockMainConstructField_generalExactWeighted_lt_expectedRobustness` below;
* `PCP.BGHSV04.General.Window.PhysicalArm` and `PCP.BGHSV04.General.Window.InputArm`: the proof
  and input terms measured against the window;
* `PCP.BGHSV04.General.Window.Dispatch`, `PCP.BGHSV04.General.Window.Soundness` and
  `PCP.BGHSV04.General.Window.PCPP`: the case analysis, the soundness proof and the binary PCPP at
  the window threshold;
* `PCP.BGHSV04.General.Parameters.WindowNumerics`: the same over the §6.2 field.

The two main statements below are inequalities about the threshold with the fixed,
line-independent denominator `M`, with no admissibility hypothesis; they are why the window
threshold is needed.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### The input share is pinned at the global input density -/

/-- If `rep · |F| ≤ M`, the `rep`-fold input mass `rep · slotLower` divided by `M` is at most the
per-point density `slotLower / |F|`: numerator and denominator grow together, so the ratio never
exceeds one line's worth. -/
theorem repeated_slot_share_le_density {slotLower Fr M : ℝ} {rep : ℕ}
    (hFr : 0 < Fr) (hM : 0 < M) (hslot : 0 ≤ slotLower) (hMrep : (rep : ℝ) * Fr ≤ M) :
    (rep : ℝ) * slotLower / M ≤ slotLower / Fr := by
  rw [div_le_div_iff₀ hM hFr]
  nlinarith [mul_le_mul_of_nonneg_left hMrep hslot]

/-- The input term `A · (far - sd/324) · (1 - sd/3)` is at most `μ · far` once its share `A` is
at most the density `μ` (for `0 ≤ sd ≤ 1` and `far ≥ 0`). -/
theorem input_arm_le_density {A μ far sd : ℝ}
    (hA0 : 0 ≤ A) (hAμ : A ≤ μ) (hsd0 : 0 ≤ sd) (hsd1 : sd ≤ 1) (hfar : 0 ≤ far) :
    A * (far - sd / 324) * (1 - sd / 3) ≤ μ * far := by
  have h1 : (0 : ℝ) ≤ 1 - sd / 3 := by linarith
  have hμ0 : 0 ≤ μ := le_trans hA0 hAμ
  rcases le_or_gt (far - sd / 324) 0 with h | h
  · have hnp : A * (far - sd / 324) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 h
    nlinarith [mul_nonneg hμ0 hfar]
  · have hX : (0 : ℝ) ≤ A * (far - sd / 324) := mul_nonneg hA0 h.le
    have t1 : A * (far - sd / 324) * (1 - sd / 3) ≤ A * (far - sd / 324) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hX
    have t2 : A * (far - sd / 324) ≤ A * far :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have t3 : A * far ≤ μ * far := mul_le_mul_of_nonneg_right hAμ hfar
    linarith

/-- **The exact-weighted general-`m` threshold is capped by the global input density:** for
`proofRepeat > 0`, `0 ≤ samplingDelta ≤ 1` and `inputFarDelta ≥ 0`,
`bundledPhysicalGeneralExactWeightedRobustThreshold … ≤ μ · inputFarDelta` with
`μ = K/|F|^{n+1}` (here `K = inputN`).

The threshold is a nested `min` whose last term is the input term
`(inputRepeat/weightTotal) · (rep·slotLower/M) · (inputFarDelta - sd/324) · (1 - sd/3)`, with
`slotLower = (1 - sd/648) · K/|F|^n`.  Since `M ≥ rep·|F|`, the middle factor is at most
`K/|F|^{n+1} = μ`.

This holds for every `rep`: repeating the input queries does not raise the share, because `M`
counts each repetition as a whole line. -/
theorem bundledPhysicalGeneralExactWeightedRobustThreshold_le_inputDensity
    (rep inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta inputFarDelta : ℝ}
    (hProof : 0 < proofRepeat)
    (hsd0 : 0 ≤ samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hfar : 0 ≤ inputFarDelta) :
    bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
        bundleBits inputN n F ε samplingDelta inputFarDelta ≤
      ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1)) * inputFarDelta := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hFr1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hMnat : 0 < bundledPhysicalGeneralFullQueryCountRep rep F nodeCount := by
    have := Fintype.card_pos (α := F)
    simp only [bundledPhysicalGeneralFullQueryCountRep]
    omega
  have hM : (0 : ℝ) < (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) := by
    exact_mod_cast hMnat
  have hMrep : (rep : ℝ) * (Fintype.card F : ℝ) ≤
      (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) := by
    have hnat : rep * Fintype.card F ≤ bundledPhysicalGeneralFullQueryCountRep rep F nodeCount := by
      simp only [bundledPhysicalGeneralFullQueryCountRep]
      omega
    exact_mod_cast hnat
  have hW : (0 : ℝ) < (inputRepeat : ℝ) + (proofRepeat : ℝ) := by
    have hp : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
    have hI : (0 : ℝ) ≤ (inputRepeat : ℝ) := Nat.cast_nonneg _
    linarith
  have hsd3 : (0 : ℝ) ≤ 1 - samplingDelta / 3 := by linarith
  set μ : ℝ := (inputN : ℝ) / (Fintype.card F : ℝ) ^ n with hμdef
  have hμ0 : 0 ≤ μ := by rw [hμdef]; positivity
  set slotLower : ℝ := (1 - samplingDelta / 648) * μ with hslotDef
  have hslot0 : 0 ≤ slotLower := by
    rw [hslotDef]
    have h648 : (0 : ℝ) ≤ 1 - samplingDelta / 648 := by linarith
    positivity
  -- the input term, rewritten as `weightShare · slotShare · τ`
  set A : ℝ := (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
    ((rep : ℝ) * slotLower / (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ))
    with hAdef
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    have h1 : (0 : ℝ) ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) := by
      positivity
    have h2 : (0 : ℝ) ≤ (rep : ℝ) * slotLower /
        (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) := by positivity
    exact mul_nonneg h1 h2
  have hslotShare : (rep : ℝ) * slotLower /
      (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) ≤
      μ / (Fintype.card F : ℝ) := by
    refine le_trans (repeated_slot_share_le_density hFr hM hslot0 hMrep) ?_
    have hle : slotLower ≤ μ := by
      rw [hslotDef]
      nlinarith [hμ0, hsd0]
    gcongr
  have hAμ : A ≤ μ / (Fintype.card F : ℝ) := by
    rw [hAdef]
    have hshareW : (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) ≤ 1 := by
      rw [div_le_one hW]
      have : (0 : ℝ) ≤ (proofRepeat : ℝ) := Nat.cast_nonneg _
      linarith
    have hshareW0 : (0 : ℝ) ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) := by
      positivity
    have hnn : (0 : ℝ) ≤ μ / (Fintype.card F : ℝ) := by positivity
    nlinarith [hslotShare, hshareW, hshareW0, hnn]
  have hArmEq : (Fintype.card F : ℝ) /
        (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) /
        ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
        ((inputRepeat : ℝ) * ((rep : ℝ) * slotLower / (Fintype.card F : ℝ)) *
          (inputFarDelta - samplingDelta / 324)) =
      A * (inputFarDelta - samplingDelta / 324) := by
    rw [hAdef]
    field_simp
  have hdens : μ / (Fintype.card F : ℝ) = (inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) := by
    rw [hμdef, pow_succ]
    field_simp
  -- reduce the nested `min` to its input term
  unfold bundledPhysicalGeneralExactWeightedRobustThreshold
  dsimp only
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hsd3) ?_
  rw [hArmEq, ← hdens]
  exact input_arm_le_density hA0 hAμ hsd0 hsd1 hfar

/-! ### Over the §6.2 field the cap is `1/15` -/

/-- The global input density over `blockMainConstructField m n`, at the regime `K = n`, is at most
`1/15`: the field's `m`-th power dominates the padded node count `5(3n + 19) ≥ 15n`. -/
theorem blockMainConstructField_inputDensity_le {m N : ℕ} (hm : 0 < m) :
    (N : ℝ) / (Fintype.card (blockMainConstructField m N) : ℝ) ^ m ≤ 1 / 15 := by
  have hpowNat : 15 * N ≤ Fintype.card (blockMainConstructField m N) ^ m := by
    have := size_le_blockMainConstructField_card_pow (m := m) (N := N) hm
    omega
  have hpow : (15 : ℝ) * (N : ℝ) ≤ (Fintype.card (blockMainConstructField m N) : ℝ) ^ m := by
    have hcast : ((15 * N : ℕ) : ℝ) ≤ ((Fintype.card (blockMainConstructField m N) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hpowNat
    push_cast at hcast
    exact hcast
  have hden : (0 : ℝ) < (Fintype.card (blockMainConstructField m N) : ℝ) ^ m := by
    have hcard : (0 : ℝ) < (Fintype.card (blockMainConstructField m N) : ℝ) := by
      exact_mod_cast blockMainConstructField_card_pos m N
    positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0:ℝ) < 15)]
  linarith

/-- **The exact-weighted general-`m` threshold cannot reach Theorem 3.1's expected robustness over
the §6.2 field.**

Combining the density cap with `(1 - γ/3)² > 25/36` for `γ < 1/2`: for every repetition count,
every input/proof weighting, every `ε`, and every universal constant, the threshold that
`exists_bundledPhysicalGeneral_weightedBinaryPCPPVerifierRep` turns into `RobustSoundness rho` is
strictly below `(1 - γ/3)²·δ`.  The obstruction is the line-independent bound
`M = (7|F| + h) + rep·|F|`, which counts each repeated input query as a whole line; see the module
docstring.

It is stated at `inputN = N`, the regime in which the size parameter is also the number of embedded
input locations.  The cap `bundledPhysicalGeneralExactWeightedRobustThreshold_le_inputDensity` is
`μ · δ` for arbitrary `K`, and `μ = K/|F|^m` shrinks as `K` shrinks, so for shorter inputs the cap
is even smaller. -/
theorem blockMainConstructField_generalExactWeighted_lt_expectedRobustness
    (rep inputRepeat proofRepeat nodeCount bundleBits N d : ℕ)
    {ε samplingDelta δ γ : ℝ}
    (hProof : 0 < proofRepeat)
    (hsd0 : 0 ≤ samplingDelta) (hsd1 : samplingDelta ≤ 1)
    (hδ0 : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
        bundleBits N d (blockMainConstructField (d + 1) N) ε samplingDelta δ <
      (1 - γ / 3) ^ 2 * δ := by
  have hcap := bundledPhysicalGeneralExactWeightedRobustThreshold_le_inputDensity
    rep inputRepeat proofRepeat nodeCount bundleBits N d
    (blockMainConstructField (d + 1) N) (ε := ε) (samplingDelta := samplingDelta)
    (inputFarDelta := δ) hProof hsd0 hsd1 hδ0.le
  have hdens := blockMainConstructField_inputDensity_le (m := d + 1) (N := N) (Nat.succ_pos d)
  have hstep : (N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ (d + 1) * δ ≤
      1 / 15 * δ := mul_le_mul_of_nonneg_right hdens hδ0.le
  have hgap : 1 / 15 * δ < (1 - γ / 3) ^ 2 * δ := by
    have hsq : (1 : ℝ) / 15 < (1 - γ / 3) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hsq hδ0
  linarith

end

end
end PCP.BGHSV04
