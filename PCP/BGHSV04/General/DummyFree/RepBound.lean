import PCP.BGHSV04.General.DummyFree.Constant
import PCP.BGHSV04.General.Window.RepBound

/-!
# Choice of the repetition count without dummy padding, over the enlarged field

Part of the parameter selection for the general-`m` Main Construct of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*
(`exists_generalMainConstructExpectedRobust`), for the verifier without dummy padding. Two facts
are needed that are not stated elsewhere:

* the bound `baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384·|F|/γ` on the query count of
  the local view (`PCP.BGHSV04.General.Window.RepBound` proves it only for the *weighted*
  threshold);
* the threshold bound over the enlarged field `blockWindowMainConstructField (d+1) N ε`, on which
  `blockWindowMainConstructField_hFsize` shows the window verifier can be run
  (`PCP.BGHSV04.General.DummyFree.Constant` states it over the §6.2 field
  `blockMainConstructField (d+1) N`).

This file proves both together: four `exists_rep_…Base…_bounded` statements, each of which
chooses a repetition count `rep > 0` satisfying both the query-count bound and
`(1 - γ/3)² · δ ≤ bundledPhysicalGeneralWindowBaseRobustThreshold …`, the later ones over
`blockExpField (d+1) N e` for an arbitrary extra field exponent `e`, so that the enlarged field is
an instance. `PCP.BGHSV04.General.Parameters.EnlargedNumerics` does the same for the weighted
verifier.

Without dummy padding `exists_rep_baseShares` is applied at `γ/2` (the weighted verifier needs
`γ/4`), so the proof share is at least `γ/24` and the query count is at most `192·|F|/γ`. It is
stated here as the weaker `≤ 384·|F|/γ`, the form `rep_le_of_honestWidth` takes.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option maxHeartbeats 1600000 in
/-- **`exists_rep_generalWindowBase_ge_expectedRobustness` with the query-count bound.**

The same repetition count and the same threshold bound `(1 - γ/3)² · δ ≤ …`, together with
`baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384·|F|/γ`. The extra conjunct is
`baseGeneralQueryCardDen_le_field_of_proofShare` applied to the `γ/24` proof share given by
`exists_rep_baseShares` at `γ/2`. -/
theorem exists_rep_generalWindowBase_ge_expectedRobustness_bounded
    (slotUpper nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hKu : 0 < slotUpper)
    (hKuC : slotUpper ≤ bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hloss : generalWindowDeviationLoss nodeCount F samplingDelta ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29))
    (hslot : (1 - γ / 12) * (slotUpper : ℝ) ≤
      (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / (2 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384 * (Fintype.card F : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits
          inputN n F ε samplingDelta δ := by
  have hC : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  obtain ⟨rep, hrep, hin, hpf⟩ :=
    exists_rep_baseShares (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
      (K := slotUpper) hC hKu hKuC (γ := γ / 2) (by linarith) (by linarith)
  have hcast := baseGeneralQueryCardDen_eq_add rep slotUpper nodeCount F
  have hWpos : (0 : ℝ) < baseGeneralQueryCardDen rep slotUpper nodeCount F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F +
        rep * slotUpper := by omega
    exact_mod_cast hpos
  refine ⟨rep, hrep, ?_,
    bundledPhysicalGeneralWindowBaseRobustThreshold_ge_expectedRobustness rep slotUpper
      nodeCount bundleBits inputN n F hh hγ0 hγ1 hδ0 hδ1 hε0 hε
      hsampling0 hsampling hloss ?_ ?_ hfactor hc0 hcAlg hcArm hδγ⟩
  · -- the query-count bound
    refine le_trans (baseGeneralQueryCardDen_le_field_of_proofShare rep slotUpper nodeCount F hh
      (γ := γ / 2) (by linarith) (by rw [hcast]; linarith [hpf])) ?_
    rw [div_le_div_iff₀ (by linarith) hγ0]
    have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    nlinarith [hFr, hγ0]
  · -- the input share
    have hB : 1 - γ / 12 ≤
        (rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F := by
      rw [hcast]
      linarith [hin]
    have hstep : (1 - γ / 12) *
          ((rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F) ≤
        (rep : ℝ) * ((1 - samplingDelta / 648) *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
          baseGeneralQueryCardDen rep slotUpper nodeCount F := by
      have hnn : 0 ≤ (rep : ℝ) *
          ((1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) -
            (1 - γ / 12) * (slotUpper : ℝ)) /
          baseGeneralQueryCardDen rep slotUpper nodeCount F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hWpos.le
      have heq : (rep : ℝ) * ((1 - samplingDelta / 648) *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F -
          (1 - γ / 12) *
            ((rep : ℝ) * (slotUpper : ℝ) /
              baseGeneralQueryCardDen rep slotUpper nodeCount F) =
          (rep : ℝ) *
            ((1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) -
              (1 - γ / 12) * (slotUpper : ℝ)) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F := by
        field_simp
      linarith
    have hdouble := windowBase_double_share (γ := γ) (b := 1 - γ / 12)
      (s := (rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F)
      hγ0 hγ1 le_rfl hB
    linarith
  · -- the proof share
    rw [hcast]
    show γ / 24 ≤ ((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ) /
      (((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (slotUpper : ℝ))
    linarith [hpf]

set_option maxHeartbeats 1600000 in
/-- **`exists_rep_generalSamplingWindowBase_ge_expectedRobustness` with the query-count bound:**
the statement of `exists_rep_generalWindowBase_ge_expectedRobustness_bounded` at the slot bound
`slotUpper = generalSamplingSlotUpper inputN n F samplingDelta` given by the Sampling Lemma. -/
theorem exists_rep_generalSamplingWindowBase_ge_expectedRobustness_bounded
    (nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hμ1 : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hμC : (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      ((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / (2 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep (generalSamplingSlotUpper inputN n F samplingDelta) nodeCount F ≤
          384 * (Fintype.card F : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          nodeCount bundleBits inputN n F ε samplingDelta δ := by
  have hsdγ : samplingDelta ≤ γ / 2 := by nlinarith
  have hslack := generalSamplingSlotUpper_slack inputN n F hγ0 hγ1 hsampling0.le hsdγ
    (by linarith)
  have hSnn : (0 : ℝ) ≤ (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) :=
    Nat.cast_nonneg _
  refine exists_rep_generalWindowBase_ge_expectedRobustness_bounded
    (generalSamplingSlotUpper inputN n F samplingDelta) nodeCount bundleBits inputN n F hh
    (generalSamplingSlotUpper_pos inputN n F hsampling0.le hμ1)
    (generalSamplingSlotUpper_le inputN n nodeCount F hμC)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    (generalWindowDeviationLoss_le nodeCount F hh hsampling0.le hsdε) ?_
    hfactor hc0 hcAlg hcArm hδγ
  nlinarith [hslack, hSnn]

set_option maxHeartbeats 1000000 in
/-- **The threshold without dummy padding at an arbitrary extra field exponent, with the
query-count bound**, over `blockExpField (d + 1) N e` and at the node count
`2 ^ blockHeight (d + 1) N` used by the window PCPP.

This is the analogue of
`exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow_bounded` for the bare
verifier, and extends `PCP.BGHSV04.General.DummyFree.Constant` (stated over
`blockMainConstructField`) to every extra field exponent `e > 0`. -/
theorem exists_rep_blockExpField_generalWindowBase_twoPow_bounded
    {d e N bundleBits : ℕ} {ε samplingDelta δ γ c : ℝ}
    (he : 0 < e) (hN : 0 < N)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d))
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
      baseGeneralQueryCardDen rep
          (generalSamplingSlotUpper N d (blockExpField (d + 1) N e) samplingDelta)
          (2 ^ blockHeight (d + 1) N) (blockExpField (d + 1) N e) ≤
        384 * (Fintype.card (blockExpField (d + 1) N e) : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockExpField (d + 1) N e) samplingDelta)
          (2 ^ blockHeight (d + 1) N) bundleBits N d
          (blockExpField (d + 1) N e) ε samplingDelta δ := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField (d + 1) N e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos (d + 1) N e
  have hμ0 : (0 : ℝ) ≤ (N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d := by
    positivity
  have hμ1 : 1 ≤ (N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling hsampling0 hsampling1 hμ0 hline
  have hμCbase : (1 + samplingDelta / 648) *
      ((N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d) ≤
      ((bundledPhysicalGeneralQueryCount (blockExpField (d + 1) N e) (blockHeight (d + 1) N) +
        Fintype.card (blockExpField (d + 1) N e) : ℕ) : ℝ) :=
    slotC_of_card_pow_le_general (hsd0 := hsampling0.le) (hsd1 := by linarith)
      (blockExpField_slotC_bound (Nat.succ_pos d) he (by omega))
  exact exists_rep_generalSamplingWindowBase_ge_expectedRobustness_bounded
    (2 ^ blockHeight (d + 1) N) bundleBits N d (blockExpField (d + 1) N e)
    (two_pow_blockHeight_le_blockExpField_card he (d + 1) N) hμ1
    (slotC_le_of_nodeCount_le Nat.lt_two_pow_self.le hμCbase)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hfactor hc0 hcAlg hcArm hδγ

set_option maxHeartbeats 1000000 in
/-- **The threshold without dummy padding over the enlarged field
`blockWindowMainConstructField (d + 1) N ε`, with the query-count bound.**

The analogue of `exists_rep_blockWindowMainConstructField_generalWindowWeighted_twoPow_bounded`
for the bare verifier: the outer weighting, and with it `hweight`, `inputRepeat` and
`proofRepeat`, is absent, `hcAlg` and `hcArm` contain no share factor, and `hδγ` is `δ ≤ γ/(2c)`
rather than `δ ≤ γ/(4c)`. -/
theorem exists_rep_blockWindowMainConstructField_generalWindowBase_twoPow_bounded
    {d N bundleBits : ℕ} {ε u δ γ c : ℝ}
    (hN : 0 < N)
    (hsize : (blockExpSizeConstant (d + 1) (blockWindowFieldExponent (d + 1) ε) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hu0 : 0 < u) (hu : u ≤ γ * δ)
    (hsdε : u / 2 ≤ 12 * ε / (7 * 2 ^ 29))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / (2 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          (2 ^ blockHeight (d + 1) N) (blockWindowMainConstructField (d + 1) N ε) ≤
        384 * (Fintype.card (blockWindowMainConstructField (d + 1) N ε) : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          (2 ^ blockHeight (d + 1) N) bundleBits N d
          (blockWindowMainConstructField (d + 1) N ε) ε (u / 2) δ :=
  exists_rep_blockExpField_generalWindowBase_twoPow_bounded
    (blockWindowFieldExponent_pos (d + 1) ε) hN
    (blockExpField_lineDensity_of_size (blockWindowFieldExponent_pos (d + 1) ε) hN hsize)
    hγ0 hγ1 hδ0 hδ1 hε0 hε (by linarith) (by linarith) (by linarith) hsdε
    hfactor hc0 hcAlg hcArm hδγ

/-! ### The same, with the universal constant fixed -/

set_option maxHeartbeats 4000000 in
/-- **The threshold without dummy padding over the enlarged field, at the universal constant
`c = generalWindowBaseMainConstructConstant ε`** (independent of `γ`).

`exists_rep_blockMainConstructField_generalWindowBase_atConstant` extended to
`blockWindowMainConstructField (d + 1) N ε`, at the node count `2 ^ blockHeight (d + 1) N` used by
the window PCPP, with the query-count bound. This is the statement the parameter selection
instantiates. -/
theorem exists_rep_blockWindowMainConstructField_generalWindowBase_atConstant_bounded
    {d N bundleBits : ℕ} {ε u δ γ : ℝ}
    (hN : 0 < N) (hbundle : 0 < bundleBits)
    (hsize : (blockExpSizeConstant (d + 1) (blockWindowFieldExponent (d + 1) ε) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hu0 : 0 < u) (hu : u ≤ γ * δ)
    (hsdε : u / 2 ≤ 12 * ε / (7 * 2 ^ 29))
    (hδγ : δ ≤ γ / (2 * (generalWindowBaseMainConstructConstant ε : ℝ))) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          (2 ^ blockHeight (d + 1) N) (blockWindowMainConstructField (d + 1) N ε) ≤
        384 * (Fintype.card (blockWindowMainConstructField (d + 1) N ε) : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          (2 ^ blockHeight (d + 1) N) bundleBits N d
          (blockWindowMainConstructField (d + 1) N ε) ε (u / 2) δ := by
  have hfactor : 0 < spielmanRobustFactor bundleBits :=
    lt_of_lt_of_le spielmanRobustFactorLowerBound_pos (spielmanRobustFactorLowerBound_le hbundle)
  have hc0 : (0 : ℝ) < (generalWindowBaseMainConstructConstant ε : ℝ) :=
    generalWindowBaseMainConstructConstant_cast_pos hε0
  have hreq := generalWindowBaseMainConstructConstant_mul_factor (ε := ε) hbundle
  exact exists_rep_blockWindowMainConstructField_generalWindowBase_twoPow_bounded hN hsize
    hγ0 hγ1 hδ0 hδ1 hε0 hε hu0 hu hsdε hfactor hc0
    (generalWindowBase_cAlg hε0 hreq) (generalWindowBase_cArm hε0 hε hreq) hδγ

end

end
end PCP.BGHSV04
