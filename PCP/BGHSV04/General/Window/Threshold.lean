import PCP.BGHSV04.General.Parameters.ConstantAbsorption

/-!
# The general-`m` robust-soundness threshold normalized by the Sampling window

This file is part of the formalization of the Main Construct (Theorem 3.1) of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*.  The robust-soundness threshold
of the general-`m` verifier is a minimum of six terms: four for the algebraic alternatives of
Lemma 8.8 (the low-degree term `ε/2^28` and three others), one for the proof oracle and one for
the input oracle.

`blockMainConstructField_generalExactWeighted_lt_expectedRobustness` shows that the threshold
`bundledPhysicalGeneralExactWeightedRobustThreshold` cannot reach Theorem 3.1's expected robustness
`(1 - γ/3)² · δ`: its denominator

```
M = bundledPhysicalGeneralFullQueryCountRep rep F h = (6|F| + h) + |F| + rep · |F|
```

counts each repeated Proximity input query as a whole line, while the input term's mass is only
the Sampling-Lemma bound `rep · (1 - sd/648) · (K/|F|^{m-1})`.  The input share is therefore at
most the global input density `μ = K/|F|^m ≤ 1/15`, whatever `rep` is.

This file redoes the arithmetic with the per-line denominator already used in
`exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness`, the Sampling
window

```
W = (6|F| + h) + |F| + rep · Ku,   Ku = ⌊(1 + sd/648) · (K/|F|^{m-1})⌋
```

which is `baseGeneralQueryCardDen rep Ku h F`.  Three things change relative to
`bundledPhysicalGeneralExactWeightedRobustThreshold`:

* the denominator is `W`, not `M`, so the input share `rep·slotLower/W` tends to `1` as `rep`
  grows;
* the input and proof terms are multiplied by `1 - samplingDelta/2` instead of
  `1 - samplingDelta/3`, because the good event now also includes the Sampling upper tail;
* the four algebraic terms lose the additive `generalWindowDeviationLoss`.  `W` bounds the local
  view only on lines whose input-slot count obeys the Sampling upper tail, an event of probability
  `1 - sd/12`; on the other lines the mass of the four algebraic alternatives is given up.  The
  input term loses nothing extra, because it is already restricted to a good event.

With this normalization the threshold does reach `(1 - γ/3)² · δ`
(`exists_rep_generalWindowWeighted_ge_expectedRobustness`, and
`exists_rep_generalSamplingWindow_ge_expectedRobustness` at the slot bound
`generalSamplingSlotUpper`).  Two of the conditions it needs are structural:

* the input/proof weighting must favour the input, `proofRepeat/(inputRepeat + proofRepeat)
  ≤ γ/24`, because the input term is multiplied by `inputRepeat/(inputRepeat + proofRepeat)` and
  its share has to reach `1 - γ/6`; and
* `samplingDelta` must be small compared with the low-degree term (`hloss`), so that the deviation
  loss is at most half of the `ε/2^28` term.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### The Sampling window and the threshold -/

/-- The Sampling window's upper input-slot count `⌊(1 + samplingDelta/648) · (inputN/|F|^n)⌋`: the
largest number of input locations on a canonical line outside the upper deviation event of
`eventProb_proximityInputSlot_natCard_gt_le_of_smallBias`. -/
def generalSamplingSlotUpper (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    (samplingDelta : ℝ) : ℕ :=
  ⌊(1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)⌋₊

/-- The mass `(samplingDelta / 12) · bundledPhysicalGeneralQueryCount F nodeCount` that the four
algebraic alternatives give up on the exceptional lines of the Sampling Lemma: the probability
`samplingDelta / 12` of those lines times the largest possible proof-side mass. -/
def generalWindowDeviationLoss (nodeCount : ℕ) (F : Type) [Field F] [Fintype F]
    (samplingDelta : ℝ) : ℝ :=
  samplingDelta / 12 * (bundledPhysicalGeneralQueryCount F nodeCount : ℝ)

/-- **The general-`m` robust-soundness threshold, normalized by the Sampling window.**

It has the form of `bundledPhysicalGeneralExactWeightedRobustThreshold`, with the denominator
`bundledPhysicalGeneralFullQueryCountRep` replaced by the window
`baseGeneralQueryCardDen rep slotUpper nodeCount F`, the four algebraic terms reduced by
`generalWindowDeviationLoss`, and the input/proof term multiplied by `1 - samplingDelta/2` instead
of `1 - samplingDelta/3`. -/
def bundledPhysicalGeneralWindowWeightedRobustThreshold
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  let M : ℝ := baseGeneralQueryCardDen rep slotUpper nodeCount F
  let weightTotal : ℝ := inputRepeat + proofRepeat
  let physicalScale : ℝ :=
    spielmanRobustFactor bundleBits * ((proofRepeat : ℝ) / M / weightTotal)
  let loss : ℝ := generalWindowDeviationLoss nodeCount F samplingDelta
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  let slotRatio : ℝ := (rep : ℝ) * slotLower / Fintype.card F
  let proofLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal *
      ((inputRepeat : ℝ) * slotRatio * (inputFarDelta - samplingDelta / 324))
  min
    (physicalScale * ((Fintype.card F : ℝ) * (ε / 2 ^ 28) - loss))
    (min
      (physicalScale * ((Fintype.card F : ℝ) * (1 - 9 * ε) - loss))
      (min
        (physicalScale * ((Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) - loss))
        (min
          (physicalScale * ((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) - loss))
          (min (spielmanRobustFactor bundleBits * proofLower) inputLower *
            (1 - samplingDelta / 2)))))

/-! ### Arithmetic lemmas -/

/-- If the loss is at most `Fr·ε/2^29` and `κ ≥ ε/2^28`, then `Fr·κ - loss ≥ Fr·ε/2^29`: each
algebraic term keeps at least half of the low-degree term after the deviation loss. -/
theorem windowEndpoint_ge {Fr loss ε κ : ℝ} (hFr : 0 ≤ Fr)
    (hloss : loss ≤ Fr * (ε / 2 ^ 29)) (hκ : ε / 2 ^ 28 ≤ κ) :
    Fr * (ε / 2 ^ 29) ≤ Fr * κ - loss := by
  have h : Fr * (ε / 2 ^ 28) ≤ Fr * κ := mul_le_mul_of_nonneg_left hκ hFr
  have h2 : Fr * (ε / 2 ^ 28) = 2 * (Fr * (ε / 2 ^ 29)) := by ring
  linarith

/-- The expected robustness at `γ/4` dominates the one at `γ`. -/
theorem expectedRobustness_le_quarter {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ0 : 0 ≤ δ) :
    (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 12) ^ 2 * δ := by
  have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
  have h2 : 1 - γ / 3 ≤ 1 - γ / 12 := by linarith
  have h3 : (1 - γ / 3) ^ 2 ≤ (1 - γ / 12) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 hδ0

/-- The lower bound for the four algebraic terms after the loss has been absorbed, using that the
proof-side ratio `Cr/Wr` is at most `8` times the field ratio `Fr/Wr`. -/
theorem windowPhysicalArm_ge {factor Fr Cr Wr wP e : ℝ}
    (hfactor : 0 ≤ factor) (hWr : 0 < Wr) (hCr : Cr ≤ 8 * Fr)
    (hwP : 0 ≤ wP) (he : 0 ≤ e) :
    factor * (Cr / Wr * (wP * e / 8)) ≤ factor * (wP * (Fr / Wr) * e) := by
  refine mul_le_mul_of_nonneg_left ?_ hfactor
  have hWne : Wr ≠ 0 := ne_of_gt hWr
  have hsplit : wP * (Fr / Wr) * e - Cr / Wr * (wP * e / 8) =
      (wP * e * (8 * Fr - Cr)) / (8 * Wr) := by
    field_simp
  have hnn : 0 ≤ (wP * e * (8 * Fr - Cr)) / (8 * Wr) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hwP he) (by linarith)
    · positivity
  linarith

/-- `1/2 ≤ 1 - samplingDelta/2` when `samplingDelta ≤ γδ/2` with `0 < γ < 1/2` and
`0 < δ ≤ 1`. -/
theorem window_sampling_half {samplingDelta γ δ : ℝ}
    (hγ1 : γ < 1 / 2) (hγ0 : 0 < γ) (hδ1 : δ ≤ 1) (hδ0 : 0 < δ)
    (hsampling : samplingDelta ≤ γ * δ / 2) :
    (1 : ℝ) / 2 ≤ 1 - samplingDelta / 2 := by
  nlinarith

/-- **The input term with factor `1 - samplingDelta/2`.**

`baseInputArm_ge_expectedRobustness` is stated with the factor `1 - samplingDelta/3` of the case
`m = 1`.  With the window normalization the good event also includes the Sampling upper tail, so
the factor is `1 - 5·samplingDelta/12`; this version uses the smaller factor
`1 - samplingDelta/2`. -/
theorem baseInputArm_ge_expectedRobustness_half {share δ samplingDelta γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hshare : 1 - γ / 6 ≤ share)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2) :
    (1 - γ / 3) ^ 2 * δ ≤ share * (δ - samplingDelta / 324) * (1 - samplingDelta / 2) := by
  have hshare0 : 0 < share := by linarith
  have hlow : (1 - γ / 6) * (δ - γ * δ / 648) * (1 - γ * δ / 4) ≤
      share * (δ - samplingDelta / 324) * (1 - samplingDelta / 2) := by
    have h1 : δ - γ * δ / 648 ≤ δ - samplingDelta / 324 := by nlinarith
    have h2 : 1 - γ * δ / 4 ≤ 1 - samplingDelta / 2 := by linarith
    have h1pos : 0 < δ - γ * δ / 648 := by nlinarith
    have h2pos : 0 < 1 - γ * δ / 4 := by nlinarith
    have hstep : (1 - γ / 6) * (δ - γ * δ / 648) ≤ share * (δ - samplingDelta / 324) :=
      mul_le_mul hshare h1 h1pos.le hshare0.le
    exact mul_le_mul hstep h2 h2pos.le (by nlinarith)
  refine le_trans ?_ hlow
  nlinarith [sq_nonneg γ, sq_nonneg (γ * δ), mul_pos hγ0 hδ0,
    mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hγ0.le) hδ0.le) hδ0.le]

/-- Three shares each above `1 - γ/24` multiply to at least `1 - γ/6`. -/
theorem window_triple_share {γ a b s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (ha : 1 - γ / 24 ≤ a) (hb : 1 - γ / 24 ≤ b) (hs : 1 - γ / 24 ≤ s) :
    1 - γ / 6 ≤ a * b * s := by
  have hx : (0 : ℝ) < 1 - γ / 24 := by linarith
  have h1 : (1 - γ / 24) * (1 - γ / 24) ≤ a * b :=
    mul_le_mul ha hb (by linarith) (by linarith)
  have h2 : (1 - γ / 24) * (1 - γ / 24) * (1 - γ / 24) ≤ a * b * s :=
    mul_le_mul h1 hs (by linarith) (by nlinarith)
  nlinarith [h2, sq_nonneg γ, mul_pos hγ0 hγ0]

set_option maxHeartbeats 1600000 in
/-- **The window threshold reaches Theorem 3.1's expected robustness.**

In contrast to `blockMainConstructField_generalExactWeighted_lt_expectedRobustness`, with the
Sampling-window normalization the threshold is at least `(1 - γ/3)² · δ`.  Two hypotheses carry
the difference:

* `hinputShare`: the input share, `inputRepeat/(inputRepeat + proofRepeat)` times
  `rep · slotLower / W`, is at least `1 - γ/6`.  With the denominator `M` this is impossible (the
  share is at most the global density `μ ≤ 1/15`); with `W` it tends to `1` as `rep` grows,
  provided the weighting favours the input.
* `hloss`: the deviation loss is at most half of the low-degree term.

The constant `c` absorbs an extra factor `proofRepeat/(inputRepeat + proofRepeat)` on the four
algebraic terms (`hcAlg`, `hcArm`), which is the cost of that weighting. -/
theorem bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness
    (rep slotUpper inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hloss : generalWindowDeviationLoss nodeCount F samplingDelta ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29))
    (hinputShare : 1 - γ / 6 ≤
      (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
        ((rep : ℝ) * ((1 - samplingDelta / 648) *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
          baseGeneralQueryCardDen rep slotUpper nodeCount F))
    (hproofShare : γ / 48 ≤
      baseGeneralProofCardDen nodeCount F /
        baseGeneralQueryCardDen rep slotUpper nodeCount F)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))
    (hδγ : δ ≤ γ / (4 * c)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowWeightedRobustThreshold rep slotUpper inputRepeat proofRepeat
        nodeCount bundleBits inputN n F ε samplingDelta δ := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hWr : (0 : ℝ) < baseGeneralQueryCardDen rep slotUpper nodeCount F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F +
        rep * slotUpper := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hC8 := baseGeneralProofCardDen_le_eight nodeCount F hh
  have hProofR : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
  have hInputR : (0 : ℝ) ≤ (inputRepeat : ℝ) := Nat.cast_nonneg _
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set Wr : ℝ := baseGeneralQueryCardDen rep slotUpper nodeCount F with hWrDef
  set Cr : ℝ := baseGeneralProofCardDen nodeCount F with hCrDef
  set Fr : ℝ := (Fintype.card F : ℝ) with hFrDef
  set wt : ℝ := (inputRepeat : ℝ) + (proofRepeat : ℝ) with hwtDef
  have hwt : 0 < wt := by rw [hwtDef]; linarith
  set wP : ℝ := (proofRepeat : ℝ) / wt with hwPDef
  have hwP : 0 < wP := by rw [hwPDef]; positivity
  set loss : ℝ := generalWindowDeviationLoss nodeCount F samplingDelta with hlossDef
  have hscale : (proofRepeat : ℝ) / Wr / wt = wP / Wr := by
    rw [hwPDef]
    field_simp
  -- the four algebraic terms
  have halg : ∀ κ : ℝ, ε / 2 ^ 28 ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤ factor * (wP / Wr) * (Fr * κ - loss) := by
    intro κ hκ
    have hbase := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := Cr / Wr) (δ := δ) (γ := γ / 4) (factor := factor)
      (κ := wP * (ε / 2 ^ 29) / 8) (c := c)
      (by linarith) (by linarith) hδ0 hfactor (by positivity)
      (by linarith) hc0 hcAlg (by rw [div_div]; exact hδγ)
    have harm := windowPhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (wP := wP) (e := ε / 2 ^ 29) hfactor.le hWr hC8 hwP.le (by positivity)
    have hend : Fr * (ε / 2 ^ 29) ≤ Fr * κ - loss :=
      windowEndpoint_ge hFr.le hloss hκ
    have hmono : factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) ≤
        factor * (wP / Wr) * (Fr * κ - loss) := by
      refine mul_le_mul_of_nonneg_left hend ?_
      have : (0 : ℝ) ≤ wP / Wr := by positivity
      exact mul_nonneg hfactor.le this
    have hquarter : (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 4 / 3) ^ 2 * δ := by
      have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
      have h2 : 1 - γ / 3 ≤ 1 - γ / 4 / 3 := by linarith
      have h3 : (1 - γ / 3) ^ 2 ≤ (1 - γ / 4 / 3) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 hδ0.le
    have hring : factor * (wP * (Fr / Wr) * (ε / 2 ^ 29)) =
        factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) := by ring
    calc (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 4 / 3) ^ 2 * δ := hquarter
      _ ≤ factor * (Cr / Wr * (wP * (ε / 2 ^ 29) / 8)) := hbase
      _ ≤ factor * (wP * (Fr / Wr) * (ε / 2 ^ 29)) := harm
      _ = factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) := hring
      _ ≤ factor * (wP / Wr) * (Fr * κ - loss) := hmono
  unfold bundledPhysicalGeneralWindowWeightedRobustThreshold
  dsimp only
  rw [hscale]
  refine le_min (halg _ le_rfl) (le_min (halg _ (by linarith))
    (le_min ?_ (le_min (halg _ (by linarith)) ?_)))
  · -- the zero-propagation term, after cancelling the pair cardinality
    have hpair : (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) = Fr * (1 - 19 * ε) := by
      rw [hFrDef]
      simp [Fintype.card_prod]
      ring
    rw [hpair]
    exact halg _ (by linarith)
  · -- the input term
    have hsdHalf : (1 : ℝ) / 2 ≤ 1 - samplingDelta / 2 :=
      window_sampling_half hγ1 hγ0 hδ1 hδ0 hsampling
    set slotLower : ℝ := (1 - samplingDelta / 648) * ((inputN : ℝ) / Fr ^ n) with hslotDef
    set share : ℝ := (inputRepeat : ℝ) / wt * ((rep : ℝ) * slotLower / Wr) with hshareDef
    have hinputEq : Fr / Wr / wt *
        ((inputRepeat : ℝ) * ((rep : ℝ) * slotLower / Fr) * (δ - samplingDelta / 324)) =
        share * (δ - samplingDelta / 324) := by
      rw [hshareDef]
      field_simp
    have hproofEq : Fr / Wr / wt * ((proofRepeat : ℝ) / 2) = wP * (Fr / Wr) / 2 := by
      rw [hwPDef]
      field_simp
    have harm2 : (1 - γ / 3) ^ 2 * δ ≤
        share * (δ - samplingDelta / 324) * (1 - samplingDelta / 2) :=
      baseInputArm_ge_expectedRobustness_half hγ0 hγ1 hδ0 hδ1 hinputShare hsampling0 hsampling
    have hbase := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := Cr / Wr) (δ := δ) (γ := γ / 4) (factor := factor)
      (κ := wP / 32) (c := c)
      (by linarith) (by linarith) hδ0 hfactor (by positivity)
      (by linarith) hc0 hcArm (by rw [div_div]; exact hδγ)
    have hquarter : (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 4 / 3) ^ 2 * δ := by
      have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
      have h2 : 1 - γ / 3 ≤ 1 - γ / 4 / 3 := by linarith
      have h3 : (1 - γ / 3) ^ 2 ≤ (1 - γ / 4 / 3) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 hδ0.le
    have harmProof := windowPhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (wP := wP) (e := (1 : ℝ) / 4) hfactor.le hWr hC8 hwP.le (by norm_num)
    have hcancel : Cr / Wr * (wP * ((1 : ℝ) / 4) / 8) = Cr / Wr * (wP / 32) := by ring
    have hhalf : factor * (wP * (Fr / Wr) * ((1 : ℝ) / 4)) =
        factor * (wP * (Fr / Wr) / 2) * (1 / 2 : ℝ) := by ring
    have harm1double : (1 - γ / 3) ^ 2 * δ ≤
        factor * (wP * (Fr / Wr) / 2) * (1 / 2 : ℝ) := by
      rw [← hhalf]
      refine hquarter.trans (hbase.trans ?_)
      rw [← hcancel]
      exact harmProof
    have hnn : 0 ≤ factor * (wP * (Fr / Wr) / 2) := by
      have : (0 : ℝ) ≤ wP * (Fr / Wr) / 2 := by positivity
      exact mul_nonneg hfactor.le this
    have harm1 : (1 - γ / 3) ^ 2 * δ ≤
        factor * (Fr / Wr / wt * ((proofRepeat : ℝ) / 2)) * (1 - samplingDelta / 2) := by
      rw [hproofEq]
      exact harm1double.trans (mul_le_mul_of_nonneg_left hsdHalf hnn)
    rw [hinputEq]
    rcases le_total (factor * (Fr / Wr / wt * ((proofRepeat : ℝ) / 2)))
        (share * (δ - samplingDelta / 324)) with hle | hle
    · rw [min_eq_left hle]
      exact harm1
    · rw [min_eq_right hle]
      exact harm2

/-- The window denominator, split into its proof side and its repeated input slot. -/
theorem baseGeneralQueryCardDen_eq_add (rep K h : ℕ) (F : Type) [Field F] [Fintype F] :
    baseGeneralQueryCardDen rep K h F =
      ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (K : ℝ) := by
  show ((bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K : ℕ) : ℝ) = _
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- **A repetition count for the general-`m` verifier at which the window threshold reaches the
expected robustness.**

There is `rep > 0` with `(1 - γ/3)² · δ ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold`.
`exists_rep_baseShares` at `γ/4` picks one repetition count at which the two shares are
`1 - γ/24` (input side) and `γ/48` (proof side).  Together with the input-heavy weighting
`hweight` and the slack `hslot` (the Sampling window's lower endpoint is at least `1 - γ/24` times
its upper endpoint), `bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness`
applies.

By `blockMainConstructField_generalExactWeighted_lt_expectedRobustness`, with the denominator
`bundledPhysicalGeneralFullQueryCountRep` no repetition count works, for any weighting. -/
theorem exists_rep_generalWindowWeighted_ge_expectedRobustness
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
  refine ⟨rep, hrep,
    bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness rep slotUpper
      inputRepeat proofRepeat nodeCount bundleBits inputN n F hh hProof hγ0 hγ1 hδ0 hδ1 hε0 hε
      hsampling0 hsampling hloss ?_ ?_ hfactor hc0 hcAlg hcArm hδγ⟩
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

/-! ### The two window hypotheses at the slot bound `generalSamplingSlotUpper` -/

/-- The deviation loss is at most `|F|·ε/2^29`, half of the low-degree term, when
`nodeCount ≤ |F|` and `samplingDelta ≤ 12ε/(7·2^29)`. -/
theorem generalWindowDeviationLoss_le (nodeCount : ℕ) (F : Type) [Field F] [Fintype F]
    {ε samplingDelta : ℝ} (hh : nodeCount ≤ Fintype.card F) (hsd0 : 0 ≤ samplingDelta)
    (hsdε : samplingDelta ≤ 12 * ε / (7 * 2 ^ 29)) :
    generalWindowDeviationLoss nodeCount F samplingDelta ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29) := by
  have hcount : (bundledPhysicalGeneralQueryCount F nodeCount : ℝ) ≤
      7 * (Fintype.card F : ℝ) := by
    have hnat : bundledPhysicalGeneralQueryCount F nodeCount ≤ 7 * Fintype.card F := by
      rw [bundledPhysicalGeneralQueryCount_eq]
      omega
    exact_mod_cast hnat
  have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hstep1 : samplingDelta / 12 * (bundledPhysicalGeneralQueryCount F nodeCount : ℝ) ≤
      samplingDelta / 12 * (7 * (Fintype.card F : ℝ)) :=
    mul_le_mul_of_nonneg_left hcount (by linarith)
  have hstep2 : samplingDelta / 12 * (7 * (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29) := by
    have hmul := mul_le_mul_of_nonneg_right hsdε (by positivity : (0 : ℝ) ≤ 7 * (Fintype.card F : ℝ) / 12)
    nlinarith [hmul]
  unfold generalWindowDeviationLoss
  linarith

/-- The Sampling window's lower endpoint is at least `1 - γ/24` times its upper endpoint, because
`samplingDelta` is at most `γ/2`.  This is `hslot` for `generalSamplingSlotUpper`. -/
theorem generalSamplingSlotUpper_slack (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hsd0 : 0 ≤ samplingDelta)
    (hsdγ : samplingDelta ≤ γ / 2)
    (hμ : 0 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    (1 - γ / 24) * (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) ≤
      (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) := by
  set μ : ℝ := (inputN : ℝ) / (Fintype.card F : ℝ) ^ n with hμdef
  have hfloor : ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      (1 + samplingDelta / 648) * μ := by
    unfold generalSamplingSlotUpper
    exact Nat.floor_le (by positivity)
  have hmul : (1 - γ / 24) * ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) ≤
      (1 - γ / 24) * ((1 + samplingDelta / 648) * μ) :=
    mul_le_mul_of_nonneg_left hfloor (by linarith)
  have hgap : (1 - γ / 24) * ((1 + samplingDelta / 648) * μ) ≤
      (1 - samplingDelta / 648) * μ := by
    have hcoef : 0 ≤ γ / 24 + γ * (samplingDelta / 648) / 24 - 2 * (samplingDelta / 648) := by
      nlinarith
    nlinarith [mul_nonneg hμ hcoef]
  linarith

/-- The window slot bound is positive as soon as a canonical line carries at least one input
location on average. -/
theorem generalSamplingSlotUpper_pos (inputN n : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ} (hsd0 : 0 ≤ samplingDelta)
    (hμ : 1 ≤ (inputN : ℝ) / (Fintype.card F : ℝ) ^ n) :
    0 < generalSamplingSlotUpper inputN n F samplingDelta := by
  unfold generalSamplingSlotUpper
  refine Nat.floor_pos.mpr ?_
  nlinarith

/-- The window slot bound is at most the proof-side count `bundledPhysicalGeneralQueryCount F
nodeCount + |F|` whenever the Sampling window's upper endpoint is. -/
theorem generalSamplingSlotUpper_le (inputN n nodeCount : ℕ) (F : Type) [Field F] [Fintype F]
    {samplingDelta : ℝ}
    (hμC : (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      ((bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F : ℕ) : ℝ)) :
    generalSamplingSlotUpper inputN n F samplingDelta ≤
      bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F := by
  unfold generalSamplingSlotUpper
  exact Nat.floor_le_of_le hμC

set_option maxHeartbeats 1600000 in
/-- **A repetition count at which the window threshold reaches Theorem 3.1's expected
robustness.**

This is `exists_rep_generalWindowWeighted_ge_expectedRobustness` at the slot bound
`generalSamplingSlotUpper`, with its two window hypotheses proved.  The two conditions that the
case `m = 1` does not have are

* `hsdε : samplingDelta ≤ 12·ε/(7·2^29)`, so that the deviation loss is at most half of the
  low-degree term; and
* `hμ1 : 1 ≤ K/|F|^{m-1}`: a canonical line carries at least one input location on average.  This
  fails for short inputs, `K = o(n^{(m-1)/m})`, and the Sampling Lemma's hypothesis `hparam`
  strengthens it to `K/|F|^{m-1} ≥ 5038848/samplingDelta³`. -/
theorem exists_rep_generalSamplingWindow_ge_expectedRobustness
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
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          nodeCount bundleBits inputN n F ε samplingDelta δ := by
  refine exists_rep_generalWindowWeighted_ge_expectedRobustness
    (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat nodeCount
    bundleBits inputN n F hh hProof
    (generalSamplingSlotUpper_pos inputN n F hsampling0.le hμ1)
    (generalSamplingSlotUpper_le inputN n nodeCount F hμC)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    (generalWindowDeviationLoss_le nodeCount F hh hsampling0.le hsdε)
    (generalSamplingSlotUpper_slack inputN n F hγ0 hγ1 hsampling0.le ?_ (by linarith))
    hweight hfactor hc0 hcAlg hcArm hδγ
  nlinarith

end

end
end PCP.BGHSV04
