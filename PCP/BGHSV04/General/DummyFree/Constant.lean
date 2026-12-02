import PCP.BGHSV04.General.DummyFree.Threshold
import PCP.BGHSV04.General.Window.Constant

/-!
# The universal constant of the dummy-free Sampling-window construction

In the weighted window construction of `PCP.BGHSV04.General.Window.Constant` the universal
constant depends on `γ`: `generalWindowAlgebraicRequirement γ ε = (96/γ) ·
generalAlgebraicRequirementAt ε`, because the side condition `hcAlg` of the weighted threshold
carries the proof share `wP ≤ γ/24` of the weighting.  Substituting that constant into the
hypothesis `hδγ : δ ≤ γ/(4c)` gives `δ = O(γ²·ε)` (`window_delta_le_of_cAlg`), one factor of `γ`
short of Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan.

For the threshold without the weighting layer ("dummy-free",
`bundledPhysicalGeneralWindowBaseRobustThreshold`) there is no proof share: `hcAlg` is
`12 ≤ c · spielmanRobustFactor · ((ε/2^29)/8)`, so the requirement is

`generalWindowBaseAlgebraicRequirement ε = 2 · generalAlgebraicRequirementAt ε = 12 · 2^32/ε`,

independent of `γ`, and Theorem 3.1's hypothesis `δ ≤ γ/c` suffices (as `δ ≤ γ/(2c)`, i.e. at the
universal constant `2c`).  `exists_generalWindowBase_universalConstant` states this; compare
`exists_delta_gamma_outside_window` for the weighted threshold.

The low-degree parameter may also be derived from the constant `α` of the low-degree test of
Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW) via `bsvwEpsilon`
(`exists_rep_blockMainConstructField_generalWindowBase_atBsvw`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The threshold bound over the §6.2 field -/

set_option maxHeartbeats 1000000 in
/-- **The dummy-free window threshold reaches Theorem 3.1's expected robustness over the §6.2
field.**  Under the sampling hypotheses, the side conditions `hcAlg`, `hcArm` on `c` and
`δ ≤ γ/(2c)`, there is `rep > 0` with `(1 - γ/3)² δ ≤
bundledPhysicalGeneralWindowBaseRobustThreshold rep …`.  The analogue of
`exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness` without the
weighting, hence without `hweight`, `inputRepeat` and `proofRepeat`. -/
theorem exists_rep_blockMainConstructField_generalWindowBase_ge_expectedRobustness
    {d N bundleBits : ℕ} {ε samplingDelta δ γ c : ℝ}
    (hN : 0 < N)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / (2 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          (blockHeight (d + 1) N) bundleBits N d
          (blockMainConstructField (d + 1) N) ε samplingDelta δ := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) := by
    exact_mod_cast blockMainConstructField_card_pos (d + 1) N
  have hμ0 : (0 : ℝ) ≤ (N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d := by
    positivity
  have hμ1 : 1 ≤ (N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling hsampling0 hsampling1 hμ0 hline
  have hμC : (1 + samplingDelta / 648) *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d) ≤
      ((bundledPhysicalGeneralQueryCount (blockMainConstructField (d + 1) N)
        (blockHeight (d + 1) N) +
        Fintype.card (blockMainConstructField (d + 1) N) : ℕ) : ℝ) :=
    slotC_of_card_pow_le_general (hsd0 := hsampling0.le) (hsd1 := by linarith)
      (blockMainConstructField_slotC_bound (Nat.succ_pos d) (by omega))
  exact exists_rep_generalSamplingWindowBase_ge_expectedRobustness
    (blockHeight (d + 1) N) bundleBits N d (blockMainConstructField (d + 1) N)
    (blockHeight_le_blockMainConstructField_card (d + 1) N) hμ1 hμC
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hfactor hc0 hcAlg hcArm hδγ

/-! ### 2. The `γ`-independent universal constant -/

/-- **The algebraic requirement of the dummy-free window construction**, `12 · 2^32/ε`.

Twice `generalAlgebraicRequirementAt ε = 12 · 2^31/ε`: the Low-Degree term of the window is
charged at `ε/2^29` rather than `ε/2^28`, because half of it is given up to the deviation loss.
Unlike `generalWindowAlgebraicRequirement`, it has no factor `1/γ`. -/
def generalWindowBaseAlgebraicRequirement (ε : ℝ) : ℝ := 2 * generalAlgebraicRequirementAt ε

theorem generalWindowBaseAlgebraicRequirement_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalWindowBaseAlgebraicRequirement ε := by
  unfold generalWindowBaseAlgebraicRequirement
  have := generalAlgebraicRequirementAt_pos hε0
  linarith

/-- **The universal constant of the dummy-free window construction**:
`⌈generalWindowBaseAlgebraicRequirement ε / spielmanRobustFactorLowerBound⌉`, a natural number
depending only on `ε`. -/
def generalWindowBaseMainConstructConstant (ε : ℝ) : ℕ :=
  ⌈generalWindowBaseAlgebraicRequirement ε / spielmanRobustFactorLowerBound⌉₊

theorem generalWindowBaseMainConstructConstant_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalWindowBaseMainConstructConstant ε := by
  unfold generalWindowBaseMainConstructConstant
  refine Nat.ceil_pos.2 ?_
  exact div_pos (generalWindowBaseAlgebraicRequirement_pos hε0) spielmanRobustFactorLowerBound_pos

theorem generalWindowBaseMainConstructConstant_cast_pos {ε : ℝ} (hε0 : 0 < ε) :
    (0 : ℝ) < (generalWindowBaseMainConstructConstant ε : ℝ) := by
  exact_mod_cast generalWindowBaseMainConstructConstant_pos hε0

/-- For every block size `a > 0`, the dummy-free window constant times `spielmanRobustFactor a`
is at least the algebraic requirement. -/
theorem generalWindowBaseMainConstructConstant_mul_factor {ε : ℝ} {a : ℕ} (ha : 0 < a) :
    generalWindowBaseAlgebraicRequirement ε ≤
      (generalWindowBaseMainConstructConstant ε : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : generalWindowBaseAlgebraicRequirement ε / spielmanRobustFactorLowerBound ≤
      (generalWindowBaseMainConstructConstant ε : ℝ) := Nat.le_ceil _
  have h1 : generalWindowBaseAlgebraicRequirement ε ≤
      (generalWindowBaseMainConstructConstant ε : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hceil
    exact hceil
  have hcpos : (0 : ℝ) ≤ (generalWindowBaseMainConstructConstant ε : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-- **The dummy-free `hcAlg` side condition**: from `generalWindowBaseAlgebraicRequirement ε ≤
C · fac`, `12 ≤ C · fac · ((ε/2^29)/8)`. -/
theorem generalWindowBase_cAlg {C fac ε : ℝ} (hε0 : 0 < ε)
    (h : generalWindowBaseAlgebraicRequirement ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * ((ε / 2 ^ 29) / 8) := by
  have hscale : (0 : ℝ) < ε / 2 ^ 32 := by positivity
  have hstep := mul_le_mul_of_nonneg_right h hscale.le
  have hrw : generalWindowBaseAlgebraicRequirement ε * (ε / 2 ^ 32) = 12 := by
    unfold generalWindowBaseAlgebraicRequirement generalAlgebraicRequirementAt
    field_simp
  have hgoal : C * fac * ((ε / 2 ^ 29) / 8) = C * fac * (ε / 2 ^ 32) := by
    rw [div_div]
    norm_num
  rw [hgoal]
  linarith [hstep, hrw.le, hrw.ge]

/-- **The dummy-free `hcArm` side condition**: for `0 < ε ≤ 1/100`, from
`generalWindowBaseAlgebraicRequirement ε ≤ C · fac`, `12 ≤ C · fac · (1/32)`. -/
theorem generalWindowBase_cArm {C fac ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (h : generalWindowBaseAlgebraicRequirement ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (1 / 32 : ℝ) := by
  have hbig : (384 : ℝ) ≤ generalWindowBaseAlgebraicRequirement ε := by
    have := generalAlgebraicRequirementAt_ge_arm hε0 hε
    unfold generalWindowBaseAlgebraicRequirement
    linarith
  have : (384 : ℝ) ≤ C * fac := le_trans hbig h
  linarith

/-! ### 3. The dummy-free window threshold with every constant fixed -/

set_option maxHeartbeats 4000000 in
/-- **The dummy-free window threshold reaches Theorem 3.1's expected robustness at the fixed
constant.**

The analogue of `exists_rep_blockMainConstructField_generalWindow_atConstant`, with
`c = generalWindowBaseMainConstructConstant ε`.  The difference is in `hδγ`: there it is
`δ ≤ γ/(4 · generalWindowMainConstructConstant γ ε)`, and that constant has a factor `1/γ`, so the
hypothesis amounts to `δ = O(γ²ε)`; here it is `δ ≤ γ/(2 · generalWindowBaseMainConstructConstant
ε)` with a `γ`-independent constant, which is Theorem 3.1's own `δ ≤ γ/c`. -/
theorem exists_rep_blockMainConstructField_generalWindowBase_atConstant
    {d N bundleBits : ℕ} {ε samplingDelta δ γ : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hδγ : δ ≤ γ / (2 * (generalWindowBaseMainConstructConstant ε : ℝ))) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          (blockHeight (d + 1) N) bundleBits N d
          (blockMainConstructField (d + 1) N) ε samplingDelta δ := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalWindowBaseMainConstructConstant ε : ℝ) :=
    generalWindowBaseMainConstructConstant_cast_pos hε0
  have hreq := generalWindowBaseMainConstructConstant_mul_factor (ε := ε) hbundle
  exact exists_rep_blockMainConstructField_generalWindowBase_ge_expectedRobustness
    hN hline hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling1 hsampling hsdε hfactor hc0
    (generalWindowBase_cAlg hε0 hreq) (generalWindowBase_cArm hε0 hε hreq) hδγ

/-- The constant `c` at which Theorem 3.1's hypothesis `δ ≤ γ/c` is read for the dummy-free window
construction: `2 · generalWindowBaseMainConstructConstant ε`, a natural number depending only on
`ε`. -/
def generalWindowBaseTheorem31Constant (ε : ℝ) : ℕ :=
  2 * generalWindowBaseMainConstructConstant ε

theorem generalWindowBaseTheorem31Constant_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < generalWindowBaseTheorem31Constant ε := by
  unfold generalWindowBaseTheorem31Constant
  have := generalWindowBaseMainConstructConstant_pos hε0
  omega

/-- **Theorem 3.1's hypothesis suffices for the dummy-free window construction.**

`δ ≤ γ / generalWindowBaseTheorem31Constant ε`, a hypothesis of the shape of Theorem 3.1 at a
constant independent of `γ`, implies `δ ≤ γ / (2 · generalWindowBaseMainConstructConstant ε)`.
For the weighted threshold no such `γ`-independent constant exists
(`exists_delta_gamma_outside_window`). -/
theorem generalWindowBase_hδγ_of_theorem31 {ε δ γ : ℝ}
    (h : δ ≤ γ / ((generalWindowBaseTheorem31Constant ε : ℕ) : ℝ)) :
    δ ≤ γ / (2 * (generalWindowBaseMainConstructConstant ε : ℝ)) := by
  unfold generalWindowBaseTheorem31Constant at h
  push_cast at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **The dummy-free window construction under Theorem 3.1's hypothesis.**

For every `0 < ε ≤ 1/100` there is a constant `c₀ > 0`, independent of `γ` and `δ`, such that
Theorem 3.1's hypothesis `δ ≤ γ/c₀`, together with the sampling side conditions, gives a
repetition count `rep > 0` at which `(1 - γ/3)² δ ≤
bundledPhysicalGeneralWindowBaseRobustThreshold rep …`.

By `exists_delta_gamma_outside_window`, the corresponding statement for
`bundledPhysicalGeneralWindowWeightedRobustThreshold` fails for every `c₀`. -/
theorem exists_generalWindowBase_universalConstant :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
      ∃ c₀ : ℕ, 0 < c₀ ∧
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
                (blockMainConstructField (d + 1) N) ε samplingDelta δ := by
  intro ε hε0 hε
  refine ⟨generalWindowBaseTheorem31Constant ε, generalWindowBaseTheorem31Constant_pos hε0, ?_⟩
  intro d N bundleBits samplingDelta δ γ hN hbundle hline hγ0 hγ1 hδ0 hδ1 hsampling0 hsampling1
    hsampling hsdε hδγ
  exact exists_rep_blockMainConstructField_generalWindowBase_atConstant hN hbundle hline
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling1 hsampling hsdε
    (generalWindowBase_hδγ_of_theorem31 hδγ)

set_option maxHeartbeats 4000000 in
/-- **The dummy-free window threshold at the low-degree parameter `bsvwEpsilon α`.**

The analogue of `exists_rep_blockMainConstructField_generalWindow_atBsvw`: the low-degree
parameter is `ε = bsvwEpsilon α`, derived from the constant `α > 0` of the
Ben-Sasson–Sudan–Vadhan–Wigderson low-degree test, rather than fixed at `1/100`.  The constant in
`hδγ` is `generalWindowBaseMainConstructConstant (bsvwEpsilon α)`, a function of `α` alone. -/
theorem exists_rep_blockMainConstructField_generalWindowBase_atBsvw
    {d N bundleBits : ℕ} {α samplingDelta δ γ : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits) (hα : 0 < α)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * bsvwEpsilon α / (7 * 2 ^ 29))
    (hδγ : δ ≤ γ / (2 * (generalWindowBaseMainConstructConstant (bsvwEpsilon α) : ℝ))) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          (blockHeight (d + 1) N) bundleBits N d
          (blockMainConstructField (d + 1) N) (bsvwEpsilon α) samplingDelta δ :=
  exists_rep_blockMainConstructField_generalWindowBase_atConstant hN hbundle hline hγ0 hγ1 hδ0 hδ1
    (bsvwEpsilon_pos hα) (bsvwEpsilon_le_hundredth α) hsampling0 hsampling1 hsampling hsdε hδγ

end

end
end PCP.BGHSV04
