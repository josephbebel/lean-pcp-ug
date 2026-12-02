import PCP.BGHSV04.General.Window.RepetitionWidth
import PCP.BGHSV04.General.Parameters.EnlargedNumerics

/-!
# The window repetition count, with a bound on its size

In the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*,
`exists_rep_generalWindowWeighted_ge_expectedRobustness` and the three theorems that specialize it
down to `exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow`
produce a repetition count `rep` with no bound on its size.  That suffices for the robustness
clause of `exists_generalMainConstructExpectedRobust`, but not for its query clause, which bounds
`(8 + rep)·2^{fieldExp}·width` by `generalMainConstructQueryConstant c m n γ δ`.

The bound is available where `rep` is chosen.  `exists_rep_baseShares` picks
`rep = ⌈6·C/(γ'·K)⌉₊`, and `baseGeneralQueryCardDen_le_field_of_proofShare` turns the `γ'/12`
proof share of that choice into `C + rep·K ≤ 96·|F|/γ'`, with `K` absent from the statement.  This
file adds that conclusion, at `γ' = γ/4`, to each of the four theorems, so that the last of them
also gives

`baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384·|F|/γ`,

hence `rep·slotUpper ≤ 384·|F|/γ`.  The repetition count and the threshold conclusion are those of
the four unbounded statements.  Here `baseGeneralQueryCardDen` is the *honest width*, the number of
positions the verifier reads (see `PCP.BGHSV04.General.Window.RepetitionWidth`).

The dilution `|F|/slotUpper = Θ(|F|^m/inputN) = Θ(2^{fieldExp·m})` that separates the honest width
from the recorded query count `bundledPhysicalGeneralFullQueryCountRep` is
`packaged_ge_dilution_mul_honest`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option maxHeartbeats 1600000 in
/-- **`exists_rep_generalWindowWeighted_ge_expectedRobustness`, with the width bound.**

The same repetition count and threshold conclusion, plus `C + rep·slotUpper ≤ 384·|F|/γ`.  The
extra conjunct is `baseGeneralQueryCardDen_le_field_of_proofShare` applied to the `γ/48` proof share
of the chosen `rep`, as in `exists_rep_generalWindow_honestWidth`. -/
theorem exists_rep_generalWindowWeighted_ge_expectedRobustness_bounded
    (slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hKu : 0 < slotUpper)
    (hKuC : slotUpper ≤ bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hloss : generalWindowDeviationLoss nodeCount F samplingDelta ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29))
    (hslot : (1 - γ / 24) * (slotUpper : ℝ) ≤
      (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n))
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
      baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384 * (Fintype.card F : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
          nodeCount bundleBits inputN n F ε samplingDelta δ := by
  have hC : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  obtain ⟨rep, hrep, hin, hpf⟩ :=
    exists_rep_baseShares (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
      (K := slotUpper) hC hKu hKuC (γ := γ / 4) (by linarith) (by linarith)
  have hcast := baseGeneralQueryCardDen_eq_add rep slotUpper nodeCount F
  have hWpos : (0 : ℝ) < baseGeneralQueryCardDen rep slotUpper nodeCount F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F +
        rep * slotUpper := by omega
    exact_mod_cast hpos
  refine ⟨rep, hrep, ?_,
    bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness rep slotUpper
      inputRepeat proofRepeat nodeCount bundleBits inputN n F hh hProof hγ0 hγ1 hδ0 hδ1 hε0 hε
      hsampling0 hsampling hloss ?_ ?_ hfactor hc0 hcAlg hcArm hδγ⟩
  · -- the width bound
    refine le_trans (baseGeneralQueryCardDen_le_field_of_proofShare rep slotUpper nodeCount F hh
      (γ := γ / 4) (by linarith) (by rw [hcast]; linarith [hpf])) ?_
    rw [div_le_div_iff₀ (by linarith) hγ0]
    have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
    nlinarith [hFr, hγ0]
  · -- the input share
    have hB : 1 - γ / 24 ≤
        (rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F := by
      rw [hcast]
      linarith [hin]
    have hstep : (1 - γ / 24) *
          ((rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F) ≤
        (rep : ℝ) * ((1 - samplingDelta / 648) *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
          baseGeneralQueryCardDen rep slotUpper nodeCount F := by
      have hnn : 0 ≤ (rep : ℝ) *
          ((1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) -
            (1 - γ / 24) * (slotUpper : ℝ)) /
          baseGeneralQueryCardDen rep slotUpper nodeCount F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hWpos.le
      have heq : (rep : ℝ) * ((1 - samplingDelta / 648) *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F -
          (1 - γ / 24) *
            ((rep : ℝ) * (slotUpper : ℝ) /
              baseGeneralQueryCardDen rep slotUpper nodeCount F) =
          (rep : ℝ) *
            ((1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) -
              (1 - γ / 24) * (slotUpper : ℝ)) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F := by
        field_simp
      linarith
    have htriple := window_triple_share (γ := γ) (a := (inputRepeat : ℝ) /
        ((inputRepeat : ℝ) + (proofRepeat : ℝ))) (b := 1 - γ / 24)
      (s := (rep : ℝ) * (slotUpper : ℝ) / baseGeneralQueryCardDen rep slotUpper nodeCount F)
      hγ0 hγ1 hweight le_rfl hB
    have hAnn : (0 : ℝ) ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) := by
      linarith [hweight, hγ1, hγ0]
    have hfinal : (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
          (1 - γ / 24) *
          ((rep : ℝ) * (slotUpper : ℝ) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F) ≤
        (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
          ((rep : ℝ) * ((1 - samplingDelta / 648) *
              ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
            baseGeneralQueryCardDen rep slotUpper nodeCount F) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep hAnn
    linarith
  · -- the proof share
    rw [hcast]
    show γ / 48 ≤ ((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ) /
      (((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (slotUpper : ℝ))
    linarith [hpf]

set_option maxHeartbeats 1600000 in
/-- **`exists_rep_generalSamplingWindow_ge_expectedRobustness`, with the width bound
`baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384·|F|/γ`.** -/
theorem exists_rep_generalSamplingWindow_ge_expectedRobustness_bounded
    (inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hμ1 : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
    (hμC : (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      ((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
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
      baseGeneralQueryCardDen rep (generalSamplingSlotUpper inputN n F samplingDelta) nodeCount F ≤
          384 * (Fintype.card F : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          nodeCount bundleBits inputN n F ε samplingDelta δ := by
  refine exists_rep_generalWindowWeighted_ge_expectedRobustness_bounded
    (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat nodeCount
    bundleBits inputN n F hh hProof
    (generalSamplingSlotUpper_pos inputN n F hsampling0.le hμ1)
    (generalSamplingSlotUpper_le inputN n nodeCount F hμC)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    (generalWindowDeviationLoss_le nodeCount F hh hsampling0.le hsdε)
    (generalSamplingSlotUpper_slack inputN n F hγ0 hγ1 hsampling0.le ?_ (by linarith))
    hweight hfactor hc0 hcAlg hcArm hδγ
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **`exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow`, with the width
bound `baseGeneralQueryCardDen rep slotUpper nodeCount F ≤ 384·|F|/γ`.** -/
theorem exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow_bounded
    {d e N bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta δ γ c : ℝ}
    (he : 0 < e) (hN : 0 < N) (hProof : 0 < proofRepeat)
    (hline : 10077696 ≤ samplingDelta ^ 3 *
      ((N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29))
    (hweight : 1 - γ / 24 ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))
    (hδγ : δ ≤ γ / (4 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep
          (generalSamplingSlotUpper N d (blockExpField (d + 1) N e) samplingDelta)
          (2 ^ blockHeight (d + 1) N) (blockExpField (d + 1) N e) ≤
        384 * (Fintype.card (blockExpField (d + 1) N e) : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockExpField (d + 1) N e) samplingDelta)
          inputRepeat proofRepeat (2 ^ blockHeight (d + 1) N) bundleBits N d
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
  exact exists_rep_generalSamplingWindow_ge_expectedRobustness_bounded inputRepeat proofRepeat
    (2 ^ blockHeight (d + 1) N) bundleBits N d (blockExpField (d + 1) N e)
    (two_pow_blockHeight_le_blockExpField_card he (d + 1) N) hProof hμ1
    (slotC_le_of_nodeCount_le Nat.lt_two_pow_self.le hμCbase)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hweight hfactor hc0 hcAlg hcArm hδγ

set_option maxHeartbeats 1000000 in
/-- **`exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow`,
with the width bound.**

Over `blockWindowMainConstructField (d + 1) N ε`, there is `rep > 0` satisfying the threshold
conclusion of that theorem and `baseGeneralQueryCardDen rep slotUpper (2^{blockHeight}) F ≤
384·|F|/γ`, the bound the query clause of `exists_generalMainConstructExpectedRobust` needs. -/
theorem exists_rep_blockWindowMainConstructField_generalWindowWeighted_twoPow_bounded
    {d N bundleBits inputRepeat proofRepeat : ℕ}
    {ε u δ γ c : ℝ}
    (hN : 0 < N) (hProof : 0 < proofRepeat)
    (hsize : (blockExpSizeConstant (d + 1) (blockWindowFieldExponent (d + 1) ε) : ℝ) ≤
      u ^ 3 * ((2 ^ blockHeight (d + 1) N : ℕ) : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hu0 : 0 < u) (hu : u ≤ γ * δ)
    (hsdε : u / 2 ≤ 12 * ε / (7 * 2 ^ 29))
    (hweight : 1 - γ / 24 ≤ (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))
    (hδγ : δ ≤ γ / (4 * c)) :
    ∃ rep : ℕ, 0 < rep ∧
      baseGeneralQueryCardDen rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          (2 ^ blockHeight (d + 1) N) (blockWindowMainConstructField (d + 1) N ε) ≤
        384 * (Fintype.card (blockWindowMainConstructField (d + 1) N ε) : ℝ) / γ ∧
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          inputRepeat proofRepeat (2 ^ blockHeight (d + 1) N) bundleBits N d
          (blockWindowMainConstructField (d + 1) N ε) ε (u / 2) δ :=
  exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow_bounded
    (blockWindowFieldExponent_pos (d + 1) ε) hN hProof
    (blockExpField_lineDensity_of_size (blockWindowFieldExponent_pos (d + 1) ε) hN hsize)
    hγ0 hγ1 hδ0 hδ1 hε0 hε (by linarith) (by linarith) (by linarith) hsdε hweight
    hfactor hc0 hcAlg hcArm hδγ

/-! ### From the width bound to a bound on `rep` -/

/-- `baseGeneralQueryCardDen rep K h F = C + rep·K` dominates `rep·K`, so a bound `B` on it gives
`rep ≤ B/K` when `K > 0`. -/
theorem rep_le_of_baseGeneralQueryCardDen_le {rep K h : ℕ} {F : Type} [Field F] [Fintype F]
    {B : ℝ} (hK : 0 < K)
    (hwidth : baseGeneralQueryCardDen rep K h F ≤ B) :
    (rep : ℝ) ≤ B / (K : ℝ) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsplit := baseGeneralQueryCardDen_eq_add rep K h F
  have hCnn : (0 : ℝ) ≤ ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  rw [le_div_iff₀ hKR]
  rw [hsplit] at hwidth
  linarith

end

end
end PCP.BGHSV04
