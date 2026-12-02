import PCP.BGHSV04.General.Parameters.SamplingNumerics
import PCP.BGHSV04.General.Window.Threshold

/-!
# The window threshold over the §6.2 field

`PCP.BGHSV04.General.Parameters.SamplingNumerics` discharges every density hypothesis of the
per-line base threshold over `blockMainConstructField m n`.  The same two facts discharge the two
density hypotheses of the compiled window threshold
(`exists_rep_generalSamplingWindow_ge_expectedRobustness`):

* `blockMainConstructField_slotC_bound`: the number of embedded input locations is at most
  `3·|F|^m`, hence the upper end of the Sampling window is at most the proof-side position count;
  and
* the Sampling Lemma line-density bound `10077696 ≤ samplingDelta³ · K/|F|^{m-1}`, which in
  particular forces `K/|F|^{m-1} ≥ 1` (`lineDensity_ge_one_of_sampling`).

The second is the short-input requirement in its sharpest form: the general-`m` density condition
fails for `K = o(n^{(m-1)/m})`, whatever the local view.  It is invisible at `m = 1`, where a
canonical line is the whole domain.

The universal constant does not come for free.  The window threshold's four algebraic terms have an
extra factor `proofRepeat/(inputRepeat + proofRepeat) ≤ γ/24`, the cost of the input-heavy outer
weighting the input term needs, and the Low-Degree term is halved by the deviation loss.  So
`generalMainConstructConstant` does not satisfy `hcAlg` here and `c` is left as a parameter; an
application must supply a constant roughly `48/γ` times larger.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The Sampling Lemma line-density bound `10077696 ≤ sd³·μ` with `0 < sd ≤ 1` forces `μ ≥ 1`: at
least one input location per canonical line in expectation. -/
theorem lineDensity_ge_one_of_sampling {sd μ : ℝ} (hsd0 : 0 < sd) (hsd1 : sd ≤ 1)
    (hμ0 : 0 ≤ μ) (hline : 10077696 ≤ sd ^ 3 * μ) :
    1 ≤ μ := by
  have hcube : sd ^ 3 ≤ 1 := by
    calc sd ^ 3 ≤ 1 ^ 3 := by
          exact pow_le_pow_left₀ hsd0.le hsd1 3
      _ = 1 := by norm_num
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The compiled window threshold reaches Theorem 3.1's expected robustness over the §6.2
field:** there is `rep > 0` with
`(1 - γ/3)² · δ ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep …`.

`exists_rep_generalSamplingWindow_ge_expectedRobustness` specialized to
`blockMainConstructField`, with the number of input locations equal to the size parameter `N`.  It
contrasts with `blockMainConstructField_generalExactWeighted_lt_expectedRobustness`: over the same
field and in the same regime, the window threshold reaches `(1 - γ/3)² · δ` at a suitable
repetition count, while the threshold built on the line-independent local-view bound is strictly
below it for every repetition count and every weighting.

The hypotheses are the field-level ones of the base threshold, plus two for the window: `hsdε`
(the deviation loss must not use up the Low-Degree term) and `hweight` (the outer weighting must be
input-heavy). -/
theorem exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness
    {d N bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta δ γ c : ℝ}
    (hN : 0 < N) (hProof : 0 < proofRepeat)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockMainConstructField (d + 1) N) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hweight : 1 - γ / 24 ≤
      (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))
    (hδγ : δ ≤ γ / (4 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockMainConstructField (d + 1) N) samplingDelta)
          inputRepeat proofRepeat (blockHeight (d + 1) N) bundleBits N d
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
  exact exists_rep_generalSamplingWindow_ge_expectedRobustness inputRepeat proofRepeat
    (blockHeight (d + 1) N) bundleBits N d (blockMainConstructField (d + 1) N)
    (blockHeight_le_blockMainConstructField_card (d + 1) N) hProof hμ1 hμC
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hweight hfactor hc0 hcAlg hcArm hδγ

end

end
end PCP.BGHSV04
