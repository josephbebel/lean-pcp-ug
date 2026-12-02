import PCP.BGHSV04.General.DummyFree.Constant

/-!
# The weighted general-`m` window threshold needs `δ = O(γ²ε)`

`exists_generalMainConstructExpectedRobust` (module `PCP.BGHSV04.MainConstruct.General`) takes
Theorem 3.1's hypothesis in the form used at `m = 1`,

`δ ≤ γ / c` with `c` a constant,

and `exists_mainConstructExpectedRobust` is proved from that. The bound for the weighted general-`m`
window threshold cannot be: its hypothesis `hcAlg`,

`12 ≤ c · spielmanRobustFactor · (wP · (ε/2^29) / 8)`
(`exists_rep_generalSamplingWindow_ge_expectedRobustness`),

contains the proof share `wP` of the outer weighting, which `hweight : 1 - γ/24 ≤ inputShare`
forces below `γ/24`. With `spielmanRobustFactor ≤ 1` this gives `c ≥ 2304·2^29/(γ·ε)`
(`windowConstant_ge_of_share`), and the hypothesis `hδγ : δ ≤ γ/(4c)` then gives

`δ ≤ γ²·ε / (9216·2^29)`   (`window_delta_le_of_cAlg`).

This matches the constant of `PCP.BGHSV04.General.Window.Constant`,
`generalWindowAlgebraicRequirement γ ε = 4608·2^29/(γε) = (96/γ)·generalAlgebraicRequirementAt ε`.
So the `δ = O(γ²)` bound that `PCP.BGHSV04.Bundle.PCPP.RepObstruction` proves for the dummy-padded
§8.3 weighting, and that the dummy-free verifier of `PCP.BGHSV04.Binary.DummyFreeShare` avoids for
the base threshold, reappears for the weighted window threshold, because the `physicalScale` of
`bundledPhysicalGeneralWindowWeightedRobustThreshold` multiplies every algebraic term by
`proofRepeat/weightTotal`.

`exists_delta_gamma_outside_window` shows that for every universal constant `c₀` and every `ε > 0`
there are `(γ, δ)` satisfying Theorem 3.1's hypothesis `δ ≤ γ/c₀` but not the requirement of the
weighted window threshold, so no choice of `c₀` reconciles the two for that threshold.

## The dummy-free window threshold

The dummy-free window threshold does not have this bound: its algebraic terms are not scaled by the
outer weighting's proof share. The bound comes from the product structure `A·B` versus
`(1-A)(1-B)` of `PCP.BGHSV04.Bundle.PCPP.RepObstruction`: with the §8.3 weighting the two oracle
masses of the local view are `wI · (rep·slotLower/W)` and `wP · (Cr/W)`, so requiring the first to
be at least `1 - γ/6` forces both `wP ≤ γ/6` and `Cr/W ≤ γ/6`, two factors of `γ` on every
algebraic term. At `m = 1` the dummy-free verifier (`PCP.BGHSV04.Binary.DummyFreeShare`) avoids
this: there the two masses are `|I|/queryCount` and `|P|/queryCount`, which sum to one, so only one
factor of `γ` appears.

The window version of the dummy-free construction consists of:

* `PCP.BGHSV04.General.DummyFree.Threshold`: `bundledPhysicalGeneralWindowBaseRobustThreshold`,
  whose `hcAlg` is `12 ≤ c·spielmanRobustFactor·((ε/2^29)/8)` with no share, and
  `exists_rep_generalSamplingWindowBase_ge_expectedRobustness`;
* `PCP.BGHSV04.General.DummyFree.Constant`: `generalWindowBaseAlgebraicRequirement ε = 12·2^32/ε`,
  with no `1/γ`, and `exists_generalWindowBase_universalConstant`, the statement that
  `exists_delta_gamma_outside_window` refutes for the weighted threshold;
* `PCP.BGHSV04.General.DummyFree.PhysicalArm`, `.InputArm`, `.Dispatch` and `.Soundness`: the
  soundness bounds for the same five alternatives, for the symbol-query verifier without the outer
  weighting.

`generalWindowBase_repairs_exists_delta_gamma_outside_window` states the contrast. §1 and §2
concern `bundledPhysicalGeneralWindowWeightedRobustThreshold`.

The obstruction concerns the hypothesis `δ ≤ γ/c` of the stated theorem, not the construction.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The proof share forces the constant to `Ω(1/(γε))` -/

/-- **`hcAlg` with the proof share forces `c ≥ 2304·2^29/(γε)`.**

If `0 ≤ fac ≤ 1`, `wP ≤ γ/24`, `c ≥ 0` and `12 ≤ c·fac·(wP·(ε/2^29)/8)`, then
`2304·2^29/(γε) ≤ c`: the constant is inversely proportional to both `γ` and `ε`. -/
theorem windowConstant_ge_of_share {c fac wP γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hfac0 : 0 ≤ fac) (hfac : fac ≤ 1) (hwP : wP ≤ γ / 24) (hc0 : 0 ≤ c)
    (h : 12 ≤ c * fac * (wP * (ε / 2 ^ 29) / 8)) :
    2304 * 2 ^ 29 / (γ * ε) ≤ c := by
  have hfw : fac * wP ≤ γ / 24 := by nlinarith
  have hscale : (0 : ℝ) ≤ c * (ε / 2 ^ 29) / 8 := by positivity
  have hstep : c * fac * (wP * (ε / 2 ^ 29) / 8) ≤ c * (γ * ε) / (192 * 2 ^ 29) := by
    nlinarith [mul_le_mul_of_nonneg_left hfw hscale]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ * ε)]
  nlinarith [h, hstep]

/-- **Under `hcAlg`, `hδγ` is a quadratic constraint on `δ`**: with `wP ≤ γ/24`, `0 ≤ fac ≤ 1` and
`δ ≤ γ/(4c)`, `δ ≤ γ²·ε/(9216·2^29)`. -/
theorem window_delta_le_of_cAlg {c fac wP γ ε δ : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hfac0 : 0 ≤ fac) (hfac : fac ≤ 1) (hwP : wP ≤ γ / 24) (hc0 : 0 < c)
    (h : 12 ≤ c * fac * (wP * (ε / 2 ^ 29) / 8))
    (hδγ : δ ≤ γ / (4 * c)) :
    δ ≤ γ ^ 2 * ε / (9216 * 2 ^ 29) := by
  have hcge : 2304 * 2 ^ 29 / (γ * ε) ≤ c :=
    windowConstant_ge_of_share hγ0 hε0 hfac0 hfac hwP hc0.le h
  have hbound : γ / (4 * c) ≤ γ ^ 2 * ε / (9216 * 2 ^ 29) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2304 * 2 ^ 29 ≤ c * (γ * ε) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ * ε)] at hcge
      linarith
    nlinarith [hγ0.le, mul_pos hγ0 hε0]
  linarith

/-! ### 2. No universal constant repairs the mismatch -/

/-- **Theorem 3.1's `δ ≤ γ/c₀` does not imply `δ ≤ γ²ε/(9216·2^29)`.**

For every `c₀ > 0` and `ε > 0` there are `0 < γ < 1/2` and `0 < δ < 1/2` with `δ ≤ γ/c₀` but
`δ > γ²·ε/(9216·2^29)`, the conclusion of `window_delta_le_of_cAlg`. Take `δ = γ/c₀` with `γ`
small enough. -/
theorem exists_delta_gamma_outside_window {c₀ : ℕ} (hc₀ : 0 < c₀) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ γ δ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧ δ ≤ γ / (c₀ : ℝ) ∧
      ¬ δ ≤ γ ^ 2 * ε / (9216 * 2 ^ 29) := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hc₀one : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  set K : ℝ := 9216 * 2 ^ 29 with hK
  have hKpos : (0 : ℝ) < K := by rw [hK]; norm_num
  set γ : ℝ := min (1 / 4) (K / (2 * (c₀ : ℝ) * ε)) with hγdef
  have hγ0 : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ4 : γ ≤ 1 / 4 := min_le_left _ _
  have hγK : γ ≤ K / (2 * (c₀ : ℝ) * ε) := min_le_right _ _
  refine ⟨γ, γ / (c₀ : ℝ), hγ0, by linarith, by positivity, ?_, le_rfl, ?_⟩
  · have : γ / (c₀ : ℝ) ≤ γ := by
      rw [div_le_iff₀ hc₀R]
      nlinarith
    linarith
  · intro hcontra
    have hstrict : γ * ε * (2 * (c₀ : ℝ)) ≤ K := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c₀ : ℝ) * ε)] at hγK
      nlinarith
    have hkey : K ≤ γ * ε * (c₀ : ℝ) := by
      rw [div_le_div_iff₀ hc₀R (by positivity)] at hcontra
      nlinarith [hγ0.le, hε0.le]
    nlinarith [mul_pos (mul_pos hγ0 hε0) hc₀R]

/-! ### 3. The dummy-free window threshold escapes §2 -/

/-- **The dummy-free window threshold avoids the obstruction.**

For `0 < ε ≤ 1/100`: there is `c₀ > 0` such that every `δ ≤ γ/c₀` (with the listed Sampling
conditions) gives some `rep > 0` for which the dummy-free window threshold
`bundledPhysicalGeneralWindowBaseRobustThreshold` is at least `(1 - γ/3)²·δ`
(`exists_generalWindowBase_universalConstant`, with `c₀ = generalWindowBaseTheorem31Constant ε`,
which depends only on `ε`); and for every `c₀ > 0` there are `γ, δ` with
`δ ≤ γ/c₀` violating the weighted threshold's requirement `δ ≤ γ²·ε/(9216·2^29)`
(`exists_delta_gamma_outside_window`). The dummy-free requirement
`generalWindowBaseAlgebraicRequirement` has no factor `1/γ`, unlike
`generalWindowAlgebraicRequirement γ ε = (96/γ)·generalAlgebraicRequirementAt ε`. -/
theorem generalWindowBase_repairs_exists_delta_gamma_outside_window
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) :
    (∃ c₀ : ℕ, 0 < c₀ ∧
      ∀ (d N bundleBits : ℕ) (samplingDelta δ γ : ℝ),
        0 < N → 0 < bundleBits →
        10077696 ≤ samplingDelta ^ 3 *
          ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d) →
        0 < γ → γ < 1 / 2 → 0 < δ → δ ≤ 1 →
        0 < samplingDelta → samplingDelta ≤ 1 →
        samplingDelta ≤ γ * δ / 2 →
        samplingDelta ≤ 12 * ε / (7 * 2 ^ 29) →
        δ ≤ γ / (c₀ : ℝ) →
        ∃ rep : ℕ, 0 < rep ∧
          (1 - γ / 3) ^ 2 * δ ≤
            bundledPhysicalGeneralWindowBaseRobustThreshold rep
              (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
              (blockHeight (d + 1) N) bundleBits N d
              (blockMainConstructField (d + 1) N) ε samplingDelta δ) ∧
    ∀ c₀ : ℕ, 0 < c₀ → ∃ γ δ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      δ ≤ γ / (c₀ : ℝ) ∧ ¬ δ ≤ γ ^ 2 * ε / (9216 * 2 ^ 29) :=
  ⟨exists_generalWindowBase_universalConstant ε hε0 hε,
    fun _ hc₀ => exists_delta_gamma_outside_window hc₀ hε0⟩

end

end
end PCP.BGHSV04
