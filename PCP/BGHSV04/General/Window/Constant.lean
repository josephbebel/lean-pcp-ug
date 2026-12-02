import PCP.BGHSV04.General.Parameters.Alpha
import PCP.BGHSV04.General.Parameters.WindowNumerics

/-!
# The universal constant for the Sampling-window threshold

`PCP.BGHSV04.General.Parameters.WindowNumerics` leaves the universal constant `c` of
`exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness` as a parameter,
because the four algebraic terms ("arms") of the window threshold carry an extra factor

`wP = proofRepeat / (inputRepeat + proofRepeat)`,

the proof side's weight. For the threshold without the window the algebraic requirement is
`12 ≤ c · spielmanRobustFactor · ((ε/2^28)/8)` (`generalMainConstructConstantAt`, in
`PCP.BGHSV04.General.Parameters.Alpha`); for the window threshold it is
`12 ≤ c · spielmanRobustFactor · (wP · (ε/2^29)/8)`.

`wP` is bounded on both sides:

* above by the hypothesis `hweight : 1 - γ/24 ≤ inputRepeat/(inputRepeat + proofRepeat)`, i.e.
  `wP ≤ γ/24`: the weighting must favour the input, since the input arm is multiplied by `1 - wP`
  and must reach `1 - γ/6`;
* below by `hcAlg` itself, which needs `wP ≥ 96 · 2^29/(c · spielmanRobustFactor · ε)`.

So the constant must grow by a factor `Θ(1/γ)`. §1 fixes an explicit admissible weighting,
`proofRepeat = 1` and `inputRepeat = ⌈24/γ⌉₊ - 1`, so that `wP = 1/⌈24/γ⌉₊ ∈ [γ/48, γ/24]`. §2
defines the constant that satisfies `hcAlg` and `hcArm` at that weighting:
`generalWindowAlgebraicRequirement γ ε = (96/γ) · generalAlgebraicRequirementAt ε`, a factor `48/γ`
for `wP ≥ γ/48`, doubled to absorb the rounding of `24/γ` to an integer repetition count. §3
substitutes both into the window threshold bound.

`generalWindowMainConstructConstant` is therefore a second, larger universal constant beside
`generalMainConstructConstantAt`, as `generalMainConstructConstant` is a second constant beside
`mainConstructConstant` (`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement` shows
that `mainConstructConstant` is too small at general `m`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. An explicit admissible input-heavy weighting -/

/-- The total repetition count of the explicit weighting: `⌈24/γ⌉₊` repeated queries, exactly
one of which is a proof-side query. -/
def generalWindowRepeatDen (γ : ℝ) : ℕ := ⌈24 / γ⌉₊

/-- The input-side repetition count of the explicit weighting, `⌈24/γ⌉₊ - 1`. -/
def generalWindowInputRepeat (γ : ℝ) : ℕ := generalWindowRepeatDen γ - 1

/-- The proof-side repetition count of the explicit weighting, `1`. -/
def generalWindowProofRepeat : ℕ := 1

theorem generalWindowProofRepeat_pos : 0 < generalWindowProofRepeat := by
  unfold generalWindowProofRepeat
  norm_num

theorem generalWindowRepeatDen_ge_two {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    2 ≤ generalWindowRepeatDen γ := by
  have hbig : (2 : ℝ) ≤ 24 / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hceil : (24 : ℝ) / γ ≤ (generalWindowRepeatDen γ : ℝ) := Nat.le_ceil _
  have : (2 : ℝ) ≤ (generalWindowRepeatDen γ : ℝ) := le_trans hbig hceil
  exact_mod_cast this

theorem generalWindowRepeatDen_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (0 : ℝ) < (generalWindowRepeatDen γ : ℝ) := by
  have h := generalWindowRepeatDen_ge_two hγ0 hγ1
  have : (0 : ℕ) < generalWindowRepeatDen γ := by omega
  exact_mod_cast this

theorem generalWindowInputRepeat_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    0 < generalWindowInputRepeat γ := by
  have h := generalWindowRepeatDen_ge_two hγ0 hγ1
  unfold generalWindowInputRepeat
  omega

/-- The two repetition counts add up to `⌈24/γ⌉₊`. -/
theorem generalWindowRepeat_sum {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ((generalWindowInputRepeat γ : ℕ) : ℝ) + ((generalWindowProofRepeat : ℕ) : ℝ) =
      (generalWindowRepeatDen γ : ℝ) := by
  have h := generalWindowRepeatDen_ge_two hγ0 hγ1
  have hnat : generalWindowInputRepeat γ + generalWindowProofRepeat =
      generalWindowRepeatDen γ := by
    unfold generalWindowInputRepeat generalWindowProofRepeat
    omega
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hnat

/-- `24/γ ≤ ⌈24/γ⌉₊`, which gives the upper bound on the proof share. -/
theorem generalWindowRepeatDen_ge {γ : ℝ} :
    (24 : ℝ) / γ ≤ (generalWindowRepeatDen γ : ℝ) := Nat.le_ceil _

/-- `⌈24/γ⌉₊ ≤ 48/γ` for `0 < γ < 1/2`, which gives the lower bound on the proof share: rounding
up to an integer costs at most a factor two, because `24/γ ≥ 1`. -/
theorem generalWindowRepeatDen_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (generalWindowRepeatDen γ : ℝ) ≤ 48 / γ := by
  have hone : (1 : ℝ) ≤ 24 / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hlt : (generalWindowRepeatDen γ : ℝ) < 24 / γ + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hsplit : (48 : ℝ) / γ = 24 / γ + 24 / γ := by
    ring
  linarith

/-- `1/K ≤ γ/24` whenever `24/γ ≤ K`. -/
theorem one_div_le_of_ge_div {γ K : ℝ} (hγ0 : 0 < γ) (hK : 24 / γ ≤ K) :
    1 / K ≤ γ / 24 := by
  have hpos : (0 : ℝ) < 24 / γ := by positivity
  have hstep : 1 / K ≤ 1 / (24 / γ) := one_div_le_one_div_of_le hpos hK
  have hrw : (1 : ℝ) / (24 / γ) = γ / 24 := by
    field_simp
  linarith [hstep, hrw.le, hrw.ge]

/-- `γ/48 ≤ 1/K` whenever `0 < K ≤ 48/γ`. -/
theorem div_le_one_div_of_le_div {γ K : ℝ} (hγ0 : 0 < γ) (hK0 : 0 < K) (hK : K ≤ 48 / γ) :
    γ / 48 ≤ 1 / K := by
  have hstep : 1 / (48 / γ) ≤ 1 / K := one_div_le_one_div_of_le hK0 hK
  have hrw : (1 : ℝ) / (48 / γ) = γ / 48 := by
    field_simp
  linarith [hstep, hrw.le, hrw.ge]

/-- The proof share of the explicit weighting is `1/⌈24/γ⌉₊`. -/
theorem generalWindowProofShare_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ((generalWindowProofRepeat : ℕ) : ℝ) /
        (((generalWindowInputRepeat γ : ℕ) : ℝ) + ((generalWindowProofRepeat : ℕ) : ℝ)) =
      1 / (generalWindowRepeatDen γ : ℝ) := by
  rw [generalWindowRepeat_sum hγ0 hγ1]
  norm_num [generalWindowProofRepeat]

/-- **The hypothesis `hweight` at the explicit weighting.** The proof share `1/⌈24/γ⌉₊` is at
most `γ/24`, so the input share is at least `1 - γ/24`. -/
theorem generalWindow_hweight {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    1 - γ / 24 ≤ ((generalWindowInputRepeat γ : ℕ) : ℝ) /
      (((generalWindowInputRepeat γ : ℕ) : ℝ) + ((generalWindowProofRepeat : ℕ) : ℝ)) := by
  have hsum := generalWindowRepeat_sum hγ0 hγ1
  have hden := generalWindowRepeatDen_pos hγ0 hγ1
  have hshare : 1 / (generalWindowRepeatDen γ : ℝ) ≤ γ / 24 :=
    one_div_le_of_ge_div hγ0 generalWindowRepeatDen_ge
  have hI : ((generalWindowInputRepeat γ : ℕ) : ℝ) = (generalWindowRepeatDen γ : ℝ) - 1 := by
    have hone : ((generalWindowProofRepeat : ℕ) : ℝ) = 1 := by
      norm_num [generalWindowProofRepeat]
    rw [hone] at hsum
    linarith
  have hsplit : ((generalWindowInputRepeat γ : ℕ) : ℝ) /
      (((generalWindowInputRepeat γ : ℕ) : ℝ) + ((generalWindowProofRepeat : ℕ) : ℝ)) =
      1 - 1 / (generalWindowRepeatDen γ : ℝ) := by
    rw [hsum, hI]
    field_simp
  rw [hsplit]
  linarith

/-- **The lower bound on the proof share at the explicit weighting**: it is at least `γ/48`. This
is what `generalWindow_cAlg` and `generalWindow_cArm` need, and the reason the universal constant
grows by `Θ(1/γ)`. -/
theorem generalWindow_proofShare_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    γ / 48 ≤ ((generalWindowProofRepeat : ℕ) : ℝ) /
      (((generalWindowInputRepeat γ : ℕ) : ℝ) + ((generalWindowProofRepeat : ℕ) : ℝ)) := by
  rw [generalWindowProofShare_eq hγ0 hγ1]
  exact div_le_one_div_of_le_div hγ0 (generalWindowRepeatDen_pos hγ0 hγ1)
    (generalWindowRepeatDen_le hγ0 hγ1)

/-! ### 2. The window universal constant -/

/-- **The algebraic requirement for the window threshold**, `4608 · 2^29/(γ ε)`.

This is `96/γ` times `generalAlgebraicRequirementAt ε = 12 · 2^31/ε`: a factor `48/γ` for the
extra `wP` in `hcAlg`, doubled because `wP` is realized as `1/⌈24/γ⌉₊`, which may be as small as
`γ/48`. -/
def generalWindowAlgebraicRequirement (γ ε : ℝ) : ℝ := 4608 * 2 ^ 29 / (γ * ε)

theorem generalWindowAlgebraicRequirement_pos {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) :
    0 < generalWindowAlgebraicRequirement γ ε := by
  unfold generalWindowAlgebraicRequirement
  positivity

/-- The window requirement is `96/γ` times the requirement `generalAlgebraicRequirementAt ε`. -/
theorem generalWindowAlgebraicRequirement_eq_scaled {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) :
    generalWindowAlgebraicRequirement γ ε = 96 / γ * generalAlgebraicRequirementAt ε := by
  unfold generalWindowAlgebraicRequirement generalAlgebraicRequirementAt
  field_simp
  ring

/-- **The universal constant for the window threshold**: the window requirement divided by
`spielmanRobustFactorLowerBound`, rounded up. -/
def generalWindowMainConstructConstant (γ ε : ℝ) : ℕ :=
  ⌈generalWindowAlgebraicRequirement γ ε / spielmanRobustFactorLowerBound⌉₊

theorem generalWindowMainConstructConstant_pos {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) :
    0 < generalWindowMainConstructConstant γ ε := by
  unfold generalWindowMainConstructConstant
  refine Nat.ceil_pos.2 ?_
  exact div_pos (generalWindowAlgebraicRequirement_pos hγ0 hε0) spielmanRobustFactorLowerBound_pos

theorem generalWindowMainConstructConstant_cast_pos {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) :
    (0 : ℝ) < (generalWindowMainConstructConstant γ ε : ℝ) := by
  exact_mod_cast generalWindowMainConstructConstant_pos hγ0 hε0

/-- The window constant times `spielmanRobustFactor a` is at least the window requirement, for
every `a > 0`. The analogue of `generalMainConstructConstantAt_mul_factor`. -/
theorem generalWindowMainConstructConstant_mul_factor {γ ε : ℝ} {a : ℕ} (ha : 0 < a) :
    generalWindowAlgebraicRequirement γ ε ≤
      (generalWindowMainConstructConstant γ ε : ℝ) * spielmanRobustFactor a := by
  have hlb : 0 < spielmanRobustFactorLowerBound := spielmanRobustFactorLowerBound_pos
  have hfac : spielmanRobustFactorLowerBound ≤ spielmanRobustFactor a :=
    spielmanRobustFactorLowerBound_le ha
  have hceil : generalWindowAlgebraicRequirement γ ε / spielmanRobustFactorLowerBound ≤
      (generalWindowMainConstructConstant γ ε : ℝ) := Nat.le_ceil _
  have h1 : generalWindowAlgebraicRequirement γ ε ≤
      (generalWindowMainConstructConstant γ ε : ℝ) * spielmanRobustFactorLowerBound := by
    rw [div_le_iff₀ hlb] at hceil
    exact hceil
  have hcpos : (0 : ℝ) ≤ (generalWindowMainConstructConstant γ ε : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfac hcpos]

/-- The window requirement times `(γ/48)·(ε/2^29)/8` is exactly `12`. -/
theorem generalWindowAlgebraicRequirement_scale {γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) :
    generalWindowAlgebraicRequirement γ ε * (γ / 48 * (ε / 2 ^ 29) / 8) = 12 := by
  unfold generalWindowAlgebraicRequirement
  field_simp
  ring

/-- **The side condition `hcAlg` of the window threshold.**

`12 ≤ C · fac · (wP · (ε/2^29)/8)` for every proof share `wP ≥ γ/48`, once `C · fac` is at least
the window requirement. -/
theorem generalWindow_cAlg {C fac wP γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε)
    (hwP : γ / 48 ≤ wP)
    (h : generalWindowAlgebraicRequirement γ ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (wP * (ε / 2 ^ 29) / 8) := by
  have hreqpos : 0 < generalWindowAlgebraicRequirement γ ε :=
    generalWindowAlgebraicRequirement_pos hγ0 hε0
  have hCfac : (0 : ℝ) ≤ C * fac := le_trans hreqpos.le h
  have hscalepos : (0 : ℝ) < γ / 48 * (ε / 2 ^ 29) / 8 := by positivity
  have hstep : generalWindowAlgebraicRequirement γ ε * (γ / 48 * (ε / 2 ^ 29) / 8) ≤
      C * fac * (γ / 48 * (ε / 2 ^ 29) / 8) :=
    mul_le_mul_of_nonneg_right h hscalepos.le
  have hmono : C * fac * (γ / 48 * (ε / 2 ^ 29) / 8) ≤ C * fac * (wP * (ε / 2 ^ 29) / 8) := by
    refine mul_le_mul_of_nonneg_left ?_ hCfac
    have hfacpos : (0 : ℝ) < (ε / 2 ^ 29) / 8 := by positivity
    have := mul_le_mul_of_nonneg_right hwP hfacpos.le
    calc γ / 48 * (ε / 2 ^ 29) / 8 = γ / 48 * ((ε / 2 ^ 29) / 8) := by ring
      _ ≤ wP * ((ε / 2 ^ 29) / 8) := this
      _ = wP * (ε / 2 ^ 29) / 8 := by ring
  have hval := generalWindowAlgebraicRequirement_scale hγ0 hε0
  linarith [hstep, hmono, hval.le, hval.ge]

/-- For `0 < ε ≤ 1/100`, `12 ≤ 3 · 2^29/ε`; this is the factor the window requirement leaves in
`hcArm` at `wP ≥ γ/48`. -/
theorem generalWindowArm_scale {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) :
    (12 : ℝ) ≤ 3 * 2 ^ 29 / ε := by
  rw [le_div_iff₀ hε0]
  nlinarith

/-- **The side condition `hcArm` of the window threshold**, for every proof share `wP ≥ γ/48`
once `C · fac` is at least the window requirement and `ε ≤ 1/100`. -/
theorem generalWindow_cArm {C fac wP γ ε : ℝ} (hγ0 : 0 < γ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hwP : γ / 48 ≤ wP)
    (h : generalWindowAlgebraicRequirement γ ε ≤ C * fac) :
    (12 : ℝ) ≤ C * fac * (wP / 32) := by
  have hreqpos : 0 < generalWindowAlgebraicRequirement γ ε :=
    generalWindowAlgebraicRequirement_pos hγ0 hε0
  have hCfac : (0 : ℝ) ≤ C * fac := le_trans hreqpos.le h
  have hscalepos : (0 : ℝ) < γ / 48 / 32 := by positivity
  have hstep : generalWindowAlgebraicRequirement γ ε * (γ / 48 / 32) ≤
      C * fac * (γ / 48 / 32) := mul_le_mul_of_nonneg_right h hscalepos.le
  have hmono : C * fac * (γ / 48 / 32) ≤ C * fac * (wP / 32) := by
    refine mul_le_mul_of_nonneg_left ?_ hCfac
    linarith
  have hval : generalWindowAlgebraicRequirement γ ε * (γ / 48 / 32) = 3 * 2 ^ 29 / ε := by
    unfold generalWindowAlgebraicRequirement
    field_simp
    ring
  have harm := generalWindowArm_scale hε0 hε
  linarith [hstep, hmono, hval.le, hval.ge]

/-! ### 3. The window threshold with every constant fixed -/

set_option maxHeartbeats 4000000 in
/-- **The window threshold reaches Theorem 3.1's expected robustness, with every constant fixed.**

`exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness` with the explicit
weighting of §1 and the constant of §2 substituted: there is `rep > 0` such that the window
threshold at `inputRepeat = generalWindowInputRepeat γ`, `proofRepeat = 1` is at least
`(1 - γ/3)²·δ`. Of the constant-dependent hypotheses only `δ ≤ γ/(4c)` remains, at
`c = generalWindowMainConstructConstant γ ε`. -/
theorem exists_rep_blockMainConstructField_generalWindow_atConstant
    {d N bundleBits : ℕ} {ε samplingDelta δ γ : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hδγ : δ ≤ γ / (4 * (generalWindowMainConstructConstant γ ε : ℝ))) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          (generalWindowInputRepeat γ) generalWindowProofRepeat (blockHeight (d + 1) N)
          bundleBits N d (blockMainConstructField (d + 1) N) ε samplingDelta δ := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalWindowMainConstructConstant γ ε : ℝ) :=
    generalWindowMainConstructConstant_cast_pos hγ0 hε0
  have hreq := generalWindowMainConstructConstant_mul_factor (γ := γ) (ε := ε) hbundle
  have hshare := generalWindow_proofShare_ge hγ0 hγ1
  exact exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness
    hN generalWindowProofRepeat_pos hline hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling1
    hsampling hsdε (generalWindow_hweight hγ0 hγ1) hfactor hc0
    (generalWindow_cAlg hγ0 hε0 hshare hreq) (generalWindow_cArm hγ0 hε0 hε hshare hreq) hδγ

set_option maxHeartbeats 4000000 in
/-- **The window threshold at the low-degree parameter derived from `α`.**

The case `ε = bsvwEpsilon α` of `exists_rep_blockMainConstructField_generalWindow_atConstant`,
where `α` is the low-degree test constant of Ben-Sasson–Sudan–Vadhan–Wigderson. Fixing `ε = 1/100`
instead is not possible when `α` is small (`hundredth_lowDegree_not_le`). -/
theorem exists_rep_blockMainConstructField_generalWindow_atBsvw
    {d N bundleBits : ℕ} {α samplingDelta δ γ : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits) (hα : 0 < α)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * bsvwEpsilon α / (7 * 2 ^ 29))
    (hδγ : δ ≤ γ / (4 * (generalWindowMainConstructConstant γ (bsvwEpsilon α) : ℝ))) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          (generalWindowInputRepeat γ) generalWindowProofRepeat (blockHeight (d + 1) N)
          bundleBits N d (blockMainConstructField (d + 1) N) (bsvwEpsilon α) samplingDelta δ :=
  exists_rep_blockMainConstructField_generalWindow_atConstant hN hbundle hline hγ0 hγ1 hδ0 hδ1
    (bsvwEpsilon_pos hα) (bsvwEpsilon_le_hundredth α) hsampling0 hsampling1 hsampling hsdε hδγ

end

end
end PCP.BGHSV04
