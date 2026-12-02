import PCP.BGHSV04.General.DummyFree.Constant
import PCP.BGHSV04.General.TiledDummyFree.Threshold

/-!
# The universal constant for the tiled dummy-free general-`m` verifier

Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*) assumes
`δ ≤ γ/c` for a universal constant `c`. `PCP.BGHSV04.General.DummyFree.Constant` shows that the
dummy-free verifier's algebraic requirement `generalWindowBaseAlgebraicRequirement ε = 12·2³²/ε`
involves no `1/γ`, so a hypothesis of that shape suffices there;
`exists_delta_gamma_outside_window` shows it does not suffice for the weighted verifier.

This file does the same for the tiled dummy-free verifier. Its two side conditions are the same
two with `288` in place of `12`: the tiled threshold needs `288·δ ≤ (γ/4)·factor·κ`
(`tiled_delta_small`) where the untiled one needs `12·δ ≤ (γ/2)·factor·κ`. So the constant is
`24` times the dummy-free one and the divisor in `hδγ` is `4` rather than `2`, a factor of `48` in
all, and still with no `1/γ` (`exists_generalBaseTiled_universalConstant`).

The density condition `hdensityAlg`/`hdensityArm` of
`bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness`, a condition on the input
density `slotUpper/Cr`, is not handled here; it is part of the parameter selection. Without the
weighting it is `O(γ·ε)` rather than `O(γ²·ε)`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The algebraic requirement for the tiled dummy-free verifier: `24` times the dummy-free one,
i.e. `288·2³²/ε`. It does not depend on `γ`. -/
def generalBaseTiledAlgebraicRequirement (ε : ℝ) : ℝ :=
  24 * generalWindowBaseAlgebraicRequirement ε

theorem generalBaseTiledAlgebraicRequirement_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalBaseTiledAlgebraicRequirement ε := by
  unfold generalBaseTiledAlgebraicRequirement
  have := generalWindowBaseAlgebraicRequirement_pos hε0
  linarith

/-- The universal constant for the tiled dummy-free verifier, depending only on `ε`: the
algebraic requirement divided by `spielmanRobustFactorLowerBound`, rounded up. -/
def generalBaseTiledMainConstructConstant (ε : ℝ) : ℕ :=
  ⌈generalBaseTiledAlgebraicRequirement ε / spielmanRobustFactorLowerBound⌉₊

theorem generalBaseTiledMainConstructConstant_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalBaseTiledMainConstructConstant ε := by
  unfold generalBaseTiledMainConstructConstant
  refine Nat.ceil_pos.2 ?_
  exact div_pos (generalBaseTiledAlgebraicRequirement_pos hε0) spielmanRobustFactorLowerBound_pos

theorem generalBaseTiledMainConstructConstant_cast_pos {ε : ℝ} (hε0 : 0 < ε) :
    (0 : ℝ) < (generalBaseTiledMainConstructConstant ε : ℝ) := by
  exact_mod_cast generalBaseTiledMainConstructConstant_pos hε0

/-- The constant times `spielmanRobustFactor a` is at least the algebraic requirement, for every
positive block size `a`. -/
theorem generalBaseTiledMainConstructConstant_mul_factor {ε : ℝ} {a : ℕ} (ha : 0 < a) :
    generalBaseTiledAlgebraicRequirement ε ≤
      (generalBaseTiledMainConstructConstant ε : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : generalBaseTiledAlgebraicRequirement ε / spielmanRobustFactorLowerBound ≤
      (generalBaseTiledMainConstructConstant ε : ℝ) := Nat.le_ceil _
  have h1 : generalBaseTiledAlgebraicRequirement ε ≤
      (generalBaseTiledMainConstructConstant ε : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hceil
    exact hceil
  have hcpos : (0 : ℝ) ≤ (generalBaseTiledMainConstructConstant ε : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-- **The `hcAlg` side condition.**  If `C · fac` is at least the tiled algebraic requirement,
then `288 ≤ C · fac · ((ε/2²⁹)/8)`. -/
theorem generalBaseTiled_cAlg {C fac ε : ℝ} (hε0 : 0 < ε)
    (h : generalBaseTiledAlgebraicRequirement ε ≤ C * fac) :
    (288 : ℝ) ≤ C * fac * ((ε / 2 ^ 29) / 8) := by
  have hbase : 24 * generalWindowBaseAlgebraicRequirement ε ≤ C * fac := by
    unfold generalBaseTiledAlgebraicRequirement at h
    exact h
  have hscale : (0 : ℝ) < ε / 2 ^ 32 := by positivity
  have hstep := mul_le_mul_of_nonneg_right hbase hscale.le
  have hrw : generalWindowBaseAlgebraicRequirement ε * (ε / 2 ^ 32) = 12 := by
    unfold generalWindowBaseAlgebraicRequirement generalAlgebraicRequirementAt
    field_simp
  have hgoal : C * fac * ((ε / 2 ^ 29) / 8) = C * fac * (ε / 2 ^ 32) := by
    rw [div_div]
    norm_num
  rw [hgoal]
  nlinarith [hstep, hrw]

/-- **The `hcArm` side condition.**  If `0 < ε ≤ 1/100` and `C · fac` is at least the tiled
algebraic requirement, then `288 ≤ C · fac / 32`. -/
theorem generalBaseTiled_cArm {C fac ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (h : generalBaseTiledAlgebraicRequirement ε ≤ C * fac) :
    (288 : ℝ) ≤ C * fac * (1 / 32 : ℝ) := by
  have hbig : (384 : ℝ) ≤ generalWindowBaseAlgebraicRequirement ε := by
    have := generalAlgebraicRequirementAt_ge_arm hε0 hε
    unfold generalWindowBaseAlgebraicRequirement
    linarith
  have hbase : 24 * generalWindowBaseAlgebraicRequirement ε ≤ C * fac := by
    unfold generalBaseTiledAlgebraicRequirement at h
    exact h
  have : (9216 : ℝ) ≤ C * fac := by linarith
  linarith

/-- The constant `c` at which Theorem 3.1's hypothesis `δ ≤ γ/c` is read for the tiled
dummy-free verifier: `4 · generalBaseTiledMainConstructConstant ε`, depending only on `ε`. -/
def generalBaseTiledTheorem31Constant (ε : ℝ) : ℕ :=
  4 * generalBaseTiledMainConstructConstant ε

theorem generalBaseTiledTheorem31Constant_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalBaseTiledTheorem31Constant ε := by
  unfold generalBaseTiledTheorem31Constant
  have := generalBaseTiledMainConstructConstant_pos hε0
  omega

/-- **Theorem 3.1's hypothesis gives `hδγ`.**  `δ ≤ γ / generalBaseTiledTheorem31Constant ε`,
a hypothesis of Theorem 3.1's shape at a constant independent of `γ`, is the hypothesis `hδγ` of
`bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness`. Contrast
`exists_delta_gamma_outside_window`, which shows no such constant exists for the weighted
verifier. -/
theorem generalBaseTiled_hδγ_of_theorem31 {ε δ γ : ℝ}
    (h : δ ≤ γ / ((generalBaseTiledTheorem31Constant ε : ℕ) : ℝ)) :
    δ ≤ γ / (4 * (generalBaseTiledMainConstructConstant ε : ℝ)) := by
  unfold generalBaseTiledTheorem31Constant at h
  push_cast at h
  exact h

/-- **The side conditions at a `γ`-free universal constant.**  For every `0 < ε ≤ 1/100` there
is `c₀ > 0` depending only on `ε` such that for every `bundleBits > 0`, Theorem 3.1's hypothesis
`δ ≤ γ/c₀` yields some `c > 0` satisfying `hcAlg`, `hcArm` and `hδγ` of
`bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness`. The density condition of
that theorem is not covered. -/
theorem exists_generalBaseTiled_universalConstant :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
      ∃ c₀ : ℕ, 0 < c₀ ∧
        ∀ (bundleBits : ℕ) (δ γ : ℝ), 0 < bundleBits →
          δ ≤ γ / (c₀ : ℝ) →
          ∃ c : ℝ, 0 < c ∧
            (288 : ℝ) ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8) ∧
            (288 : ℝ) ≤ c * spielmanRobustFactor bundleBits * ((1 : ℝ) / 32) ∧
            δ ≤ γ / (4 * c) := by
  intro ε hε0 hε
  refine ⟨generalBaseTiledTheorem31Constant ε, generalBaseTiledTheorem31Constant_pos hε0, ?_⟩
  intro bundleBits δ γ hbundle hδ
  refine ⟨(generalBaseTiledMainConstructConstant ε : ℝ),
    generalBaseTiledMainConstructConstant_cast_pos hε0, ?_, ?_,
    generalBaseTiled_hδγ_of_theorem31 hδ⟩
  · exact generalBaseTiled_cAlg hε0 (generalBaseTiledMainConstructConstant_mul_factor hbundle)
  · exact generalBaseTiled_cArm hε0 hε (generalBaseTiledMainConstructConstant_mul_factor hbundle)

end

end
end PCP.BGHSV04
