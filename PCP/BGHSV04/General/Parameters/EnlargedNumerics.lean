import PCP.BGHSV04.General.Parameters.SamplingCondition
import PCP.BGHSV04.General.Parameters.EnlargedField
import PCP.BGHSV04.General.Parameters.WindowNumerics

/-!
# The compiled window threshold over the enlarged field

`PCP.BGHSV04.General.Parameters.WindowNumerics` shows that the compiled window threshold
`bundledPhysicalGeneralWindowWeightedRobustThreshold` reaches Theorem 3.1's expected robustness
`(1 - γ/3)²·δ` over the §6.2 field.  Since
`blockMainConstructField_generalWindow_rootZero_infeasible` rules that field out for the window
verifier, the same statement is needed over `blockWindowMainConstructField m n ε`.

The proof there uses the field only through `card_pos`, the bound `hh : blockHeight ≤ |F|`, and
`slotC`, all three of which `PCP.BGHSV04.General.Parameters.FieldAtExponent` supplies at an
arbitrary extra exponent.  So `exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness`
is stated at exponent `e`, and the enlarged field is an instance:
`exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness` also derives
the density hypothesis `hline` from the exponent-generic size hypothesis of
`PCP.BGHSV04.General.Parameters.SamplingCondition`, at `samplingDelta = u/2`.

The last section restates both results at the node count `2 ^ blockHeight (d + 1) N` that the
window PCPP uses (the `_twoPow` theorems).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open DHK
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **The compiled window threshold at an arbitrary extra field exponent.**  Over
`blockExpField (d + 1) N e`, under the density condition `hline` and the constant conditions,
there is a repetition count `rep > 0` with
`(1 - γ/3)²·δ ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep …`.

Exponent-generic form of
`exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness`. -/
theorem exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness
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
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockExpField (d + 1) N e) samplingDelta)
          inputRepeat proofRepeat (blockHeight (d + 1) N) bundleBits N d
          (blockExpField (d + 1) N e) ε samplingDelta δ := by
  have hFpos : (0 : ℝ) < (Fintype.card (blockExpField (d + 1) N e) : ℝ) := by
    exact_mod_cast blockExpField_card_pos (d + 1) N e
  have hμ0 : (0 : ℝ) ≤ (N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d := by
    positivity
  have hμ1 : 1 ≤ (N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d :=
    lineDensity_ge_one_of_sampling hsampling0 hsampling1 hμ0 hline
  have hμC : (1 + samplingDelta / 648) *
      ((N : ℝ) / (Fintype.card (blockExpField (d + 1) N e) : ℝ) ^ d) ≤
      ((bundledPhysicalGeneralQueryCount (blockExpField (d + 1) N e) (blockHeight (d + 1) N) +
        Fintype.card (blockExpField (d + 1) N e) : ℕ) : ℝ) :=
    slotC_of_card_pow_le_general (hsd0 := hsampling0.le) (hsd1 := by linarith)
      (blockExpField_slotC_bound (Nat.succ_pos d) he (by omega))
  exact exists_rep_generalSamplingWindow_ge_expectedRobustness inputRepeat proofRepeat
    (blockHeight (d + 1) N) bundleBits N d (blockExpField (d + 1) N e)
    (blockHeight_le_blockExpField_card he (d + 1) N) hProof hμ1 hμC
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hweight hfactor hc0 hcAlg hcArm hδγ

set_option maxHeartbeats 1000000 in
/-- **The compiled window threshold over the enlarged field, from Theorem 3.1's size hypothesis.**

The conclusion of
`exists_rep_blockMainConstructField_generalWindowWeighted_ge_expectedRobustness` (some `rep > 0`
makes the threshold at least `(1 - γ/3)²·δ`), over the field on which
`blockWindowMainConstructField_hFsize` shows the window verifier can be run, with
`samplingDelta = u/2`, and with `hline` replaced by the size hypothesis
`blockExpSizeConstant (d+1) (blockWindowFieldExponent (d+1) ε) ≤ u³ · 2^{blockHeight (d+1) N}`. -/
theorem exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness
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
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          inputRepeat proofRepeat (blockHeight (d + 1) N) bundleBits N d
          (blockWindowMainConstructField (d + 1) N ε) ε (u / 2) δ :=
  exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness
    (blockWindowFieldExponent_pos (d + 1) ε) hN hProof
    (blockExpField_lineDensity_of_size (blockWindowFieldExponent_pos (d + 1) ε) hN hsize)
    hγ0 hγ1 hδ0 hδ1 hε0 hε (by linarith) (by linarith) (by linarith) hsdε hweight
    hfactor hc0 hcAlg hcArm hδγ

/-! ### The same thresholds at the PCPP's own node count `2 ^ blockHeight`

The window PCPP's threshold argument is `nodeCount = Fintype.card (Fin h → ZMod 2) = 2 ^ h`, while
the two theorems above are stated at `nodeCount = blockHeight (d + 1) N = h`.  Both hypotheses of
`exists_rep_generalSamplingWindow_ge_expectedRobustness` that mention `nodeCount` still hold after
the change: `hh` becomes the cardinality bound `2 ^ h ≤ |F| = 2 ^ (h + e)`, and `hμC` only gets
weaker, because `bundledPhysicalGeneralQueryCount F h = 6|F| + h` is monotone in `h`. -/

/-- The window PCPP writes its node count as `Fintype.card (Fin h → ZMod 2)`; this is `2 ^ h`. -/
theorem card_binaryNameBlock (h : ℕ) : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
  simp

/-- `2 ^ blockHeight m n ≤ |blockExpField m n e|`: the *cardinality* form of
`blockHeight_le_blockExpField_card`, which is what the window PCPP's `nodeCount` needs. -/
theorem two_pow_blockHeight_le_blockExpField_card {e : ℕ} (he : 0 < e) (m n : ℕ) :
    2 ^ blockHeight m n ≤ Fintype.card (blockExpField m n e) := by
  rw [blockExpField_card he]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The Sampling-Lemma slot bound `hμC` is monotone in the node count, since
`bundledPhysicalGeneralQueryCount F h = 6|F| + h`. -/
theorem slotC_le_of_nodeCount_le {F : Type*} [Fintype F] {h h' : ℕ} (hle : h ≤ h') {x : ℝ}
    (hx : x ≤ ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ)) :
    x ≤ ((bundledPhysicalGeneralQueryCount F h' + Fintype.card F : ℕ) : ℝ) := by
  refine hx.trans ?_
  have hmono : bundledPhysicalGeneralQueryCount F h ≤ bundledPhysicalGeneralQueryCount F h' := by
    simp only [bundledPhysicalGeneralQueryCount_eq]
    omega
  exact_mod_cast Nat.add_le_add_right hmono _

set_option maxHeartbeats 1000000 in
/-- `exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness` at the node count the
window PCPP uses, `2 ^ blockHeight (d + 1) N`. -/
theorem exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow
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
  exact exists_rep_generalSamplingWindow_ge_expectedRobustness inputRepeat proofRepeat
    (2 ^ blockHeight (d + 1) N) bundleBits N d (blockExpField (d + 1) N e)
    (two_pow_blockHeight_le_blockExpField_card he (d + 1) N) hProof hμ1
    (slotC_le_of_nodeCount_le Nat.lt_two_pow_self.le hμCbase)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hsdε hweight hfactor hc0 hcAlg hcArm hδγ

set_option maxHeartbeats 1000000 in
/-- **The compiled window threshold over the enlarged field, at the PCPP's node count.**

`exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness` at the node
count the window PCPP's `hthreshold` is stated with, namely
`Fintype.card (Fin (blockHeight (d + 1) N) → ZMod 2) = 2 ^ blockHeight (d + 1) N`, under the same
hypotheses (see the section comment above). -/
theorem exists_rep_blockWindowMainConstructField_generalWindowWeighted_ge_expectedRobustness_twoPow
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
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper N d (blockWindowMainConstructField (d + 1) N ε) (u / 2))
          inputRepeat proofRepeat (2 ^ blockHeight (d + 1) N) bundleBits N d
          (blockWindowMainConstructField (d + 1) N ε) ε (u / 2) δ :=
  exists_rep_blockExpField_generalWindowWeighted_ge_expectedRobustness_twoPow
    (blockWindowFieldExponent_pos (d + 1) ε) hN hProof
    (blockExpField_lineDensity_of_size (blockWindowFieldExponent_pos (d + 1) ε) hN hsize)
    hγ0 hγ1 hδ0 hδ1 hε0 hε (by linarith) (by linarith) (by linarith) hsdε hweight
    hfactor hc0 hcAlg hcArm hδγ

end

end
end PCP.BGHSV04
