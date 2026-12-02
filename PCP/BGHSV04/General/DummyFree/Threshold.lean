import PCP.BGHSV04.General.Window.Threshold

/-!
# The general-`m` window threshold without dummy padding

Part of the soundness analysis of the general-`m` Main Construct (Theorem 3.1) of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to
Coding*.

`PCP.BGHSV04.General.Window.QuadraticDelta` shows that the window threshold of
`PCP.BGHSV04.General.Window.Threshold` reaches the expected robustness of Theorem 3.1 only when
`δ = O(γ²·ε)`. Its four algebraic terms are scaled by the proof share
`wP = proofRepeat/(inputRepeat + proofRepeat)` of the outer §8.3 weighting, which `hweight` caps
at `γ/24`, while the input term is scaled by the product `wI · (rep·slotLower/W)` of two
separately bounded shares. For the product to be at least `1 - γ/6`, both factors must be, hence
`wP ≤ γ/6` and `Cr/W ≤ γ/6`, so every algebraic term is `O(γ²)`. This is the `A·B` versus
`(1-A)(1-B)` obstruction of `PCP.BGHSV04.Bundle.PCPP.RepObstruction` at the level of the window.

For `m = 1`, `PCP.BGHSV04.Binary.DummyFreeShare` avoids this by measuring the two oracle masses
against the bare local view, without dummy padding. There they are `|I|/queryCount` and
`|P|/queryCount`, which sum to one, so a single parameter, the repetition count `rep` of
`exists_rep_baseShares`, puts the input share above `1 - γ/6` and the proof share above `γ/12`
simultaneously, and only one factor of `γ` is lost. This file is the general-`m` analogue: the same
local-view bound `W = (6|F| + h) + |F| + rep·slotUpper` and the same deviation loss, with no outer
weighting.

The difference shows in the side conditions. The weighted threshold requires

`12 ≤ c · spielmanRobustFactor · (wP · (ε/2^29)/8)`,

which with `wP ≤ γ/24` forces `c = Ω(1/(γε))` and hence `δ = O(γ²ε)`. The threshold here requires

`12 ≤ c · spielmanRobustFactor · ((ε/2^29)/8)`,

so `c` is a constant depending only on `ε`, and the condition `δ ≤ γ/(2c)` of Theorem 3.1 is kept
as stated. `PCP.BGHSV04.General.DummyFree.Constant` fixes that constant.

## Main results

* `bundledPhysicalGeneralWindowBaseRobustThreshold`: the threshold.
* `bundledPhysicalGeneralWindowBaseRobustThreshold_ge_expectedRobustness`: it is at least
  `(1 - γ/3)² · δ` under share hypotheses.
* `exists_rep_generalWindowBase_ge_expectedRobustness`,
  `exists_rep_generalSamplingWindowBase_ge_expectedRobustness`: a repetition count satisfying
  those share hypotheses exists.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### The threshold -/

/-- **The general-`m` robustness threshold without dummy padding, on the Sampling window.**

Let `M = baseGeneralQueryCardDen rep slotUpper nodeCount F` (the local-view bound
`bundledPhysicalGeneralQueryCount F nodeCount + |F| + rep·slotUpper`), `s = spielmanRobustFactor
bundleBits / M` and `loss = generalWindowDeviationLoss nodeCount F samplingDelta`. The threshold is
the minimum of the four algebraic terms `s · (|F|·ε/2^28 - loss)`, `s · (|F|·(1 - 9ε) - loss)`,
`s · (2|F|·(1 - 19ε)/2 - loss)`, `s · (|F|·(1 - 41ε)/5 - loss)` and the input term
`min (spielmanRobustFactor bundleBits · |F|/(2M)) (rep·slotLower/M · (inputFarDelta -
samplingDelta/324)) · (1 - samplingDelta/2)`, where
`slotLower = (1 - samplingDelta/648) · inputN/|F|^n`.

This is `bundledPhysicalGeneralWindowWeightedRobustThreshold` without the outer §8.3 weighting:
the algebraic scale is `spielmanRobustFactor · (1/M)` rather than
`spielmanRobustFactor · (proofRepeat/M/(inputRepeat + proofRepeat))`, and the input term has
`rep · slotLower / M` rather than `wI · (rep · slotLower / M)`. -/
def bundledPhysicalGeneralWindowBaseRobustThreshold
    (rep slotUpper nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  let M : ℝ := baseGeneralQueryCardDen rep slotUpper nodeCount F
  let physicalScale : ℝ := spielmanRobustFactor bundleBits * (1 / M)
  let loss : ℝ := generalWindowDeviationLoss nodeCount F samplingDelta
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  let proofLower : ℝ := (Fintype.card F : ℝ) / M / 2
  let inputLower : ℝ :=
    (rep : ℝ) * slotLower / M * (inputFarDelta - samplingDelta / 324)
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

/-! ### The algebraic terms, at proof share `1` -/

/-- **The algebraic term without dummy padding.** `windowPhysicalArm_ge` at `wP = 1`: if
`Cr ≤ 8·Fr`, `0 < Wr`, `0 ≤ factor` and `0 ≤ e`, then
`factor · (Cr/Wr · (e/8)) ≤ factor · (1/Wr) · (Fr · e)`. -/
theorem windowBasePhysicalArm_ge {factor Fr Cr Wr e : ℝ}
    (hfactor : 0 ≤ factor) (hWr : 0 < Wr) (hCr : Cr ≤ 8 * Fr) (he : 0 ≤ e) :
    factor * (Cr / Wr * (e / 8)) ≤ factor * (1 / Wr) * (Fr * e) := by
  have hWne : Wr ≠ 0 := ne_of_gt hWr
  have hsplit : factor * (1 / Wr) * (Fr * e) - factor * (Cr / Wr * (e / 8)) =
      factor * (e * (8 * Fr - Cr)) / (8 * Wr) := by
    field_simp
  have hnn : 0 ≤ factor * (e * (8 * Fr - Cr)) / (8 * Wr) := by
    apply div_nonneg
    · exact mul_nonneg hfactor (mul_nonneg he (by linarith))
    · positivity
  linarith

/-- The expected robustness at `γ/2` dominates the one at `γ`. -/
theorem expectedRobustness_le_half {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 ≤ δ) :
    (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 2 / 3) ^ 2 * δ := by
  have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
  have h2 : 1 - γ / 3 ≤ 1 - γ / 2 / 3 := by linarith
  have h3 : (1 - γ / 3) ^ 2 ≤ (1 - γ / 2 / 3) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 hδ0

/-! ### The threshold reaches the expected robustness of Theorem 3.1 -/

set_option maxHeartbeats 1600000 in
/-- **The threshold without dummy padding, at `inputFarDelta = δ`, is at least `(1 - γ/3)² · δ`.**

Assume `0 < γ < 1/2`, `0 < δ ≤ 1`, `0 < ε ≤ 1/100`, `0 < samplingDelta ≤ γδ/2`, the input share
`rep · slotLower / W` is at least `1 - γ/6`, the proof share `Cr/W` is at least `γ/24`, the
deviation loss is at most `|F|·ε/2^29`, and `δ ≤ γ/(2c)` for a `c > 0` with
`12 ≤ c·factor·((ε/2^29)/8)` and `12 ≤ c·factor·(1/32)`. This is the analogue of
`bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness` without the outer
weighting. The two side conditions compare as follows:

* weighted: `12 ≤ c·factor·(wP·(ε/2^29)/8)` and `12 ≤ c·factor·(wP/32)`, with `wP ≤ γ/24`;
* here: `12 ≤ c·factor·((ε/2^29)/8)` and `12 ≤ c·factor·(1/32)`.

The factor `γ` that the weighted version takes from the constant `c` comes here from the proof
share `hproofShare : γ/24 ≤ Cr/W`, as in the `m = 1` case
(`bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness`). -/
theorem bundledPhysicalGeneralWindowBaseRobustThreshold_ge_expectedRobustness
    (rep slotUpper nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hloss : generalWindowDeviationLoss nodeCount F samplingDelta ≤
      (Fintype.card F : ℝ) * (ε / 2 ^ 29))
    (hinputShare : 1 - γ / 6 ≤
      (rep : ℝ) * ((1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)) /
        baseGeneralQueryCardDen rep slotUpper nodeCount F)
    (hproofShare : γ / 24 ≤
      baseGeneralProofCardDen nodeCount F /
        baseGeneralQueryCardDen rep slotUpper nodeCount F)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / (2 * c)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits
        inputN n F ε samplingDelta δ := by
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hWr : (0 : ℝ) < baseGeneralQueryCardDen rep slotUpper nodeCount F := by
    have hpos : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F +
        rep * slotUpper := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast hpos
  have hC8 := baseGeneralProofCardDen_le_eight nodeCount F hh
  have hδhalf : δ ≤ γ / 2 / c := by rw [div_div]; exact hδγ
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set Wr : ℝ := baseGeneralQueryCardDen rep slotUpper nodeCount F with hWrDef
  set Cr : ℝ := baseGeneralProofCardDen nodeCount F with hCrDef
  set Fr : ℝ := (Fintype.card F : ℝ) with hFrDef
  set loss : ℝ := generalWindowDeviationLoss nodeCount F samplingDelta with hlossDef
  have hhalf := expectedRobustness_le_half hγ0 hγ1 hδ0.le
  -- the four algebraic terms
  have halg : ∀ κ : ℝ, ε / 2 ^ 28 ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤ factor * (1 / Wr) * (Fr * κ - loss) := by
    intro κ hκ
    have hbase := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := Cr / Wr) (δ := δ) (γ := γ / 2) (factor := factor)
      (κ := (ε / 2 ^ 29) / 8) (c := c)
      (by linarith) (by linarith) hδ0 hfactor (by positivity)
      (by linarith) hc0 hcAlg hδhalf
    have harm := windowBasePhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (e := ε / 2 ^ 29) hfactor.le hWr hC8 (by positivity)
    have hend : Fr * (ε / 2 ^ 29) ≤ Fr * κ - loss :=
      windowEndpoint_ge hFr.le hloss hκ
    have hmono : factor * (1 / Wr) * (Fr * (ε / 2 ^ 29)) ≤
        factor * (1 / Wr) * (Fr * κ - loss) := by
      refine mul_le_mul_of_nonneg_left hend ?_
      have : (0 : ℝ) ≤ 1 / Wr := by positivity
      exact mul_nonneg hfactor.le this
    calc (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 2 / 3) ^ 2 * δ := hhalf
      _ ≤ factor * (Cr / Wr * ((ε / 2 ^ 29) / 8)) := hbase
      _ ≤ factor * (1 / Wr) * (Fr * (ε / 2 ^ 29)) := harm
      _ ≤ factor * (1 / Wr) * (Fr * κ - loss) := hmono
  unfold bundledPhysicalGeneralWindowBaseRobustThreshold
  dsimp only
  refine le_min (halg _ le_rfl) (le_min (halg _ (by linarith))
    (le_min ?_ (le_min (halg _ (by linarith)) ?_)))
  · -- the zero-propagation term, after cancelling the cardinality of `Fin 2 × F`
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
    set share : ℝ := (rep : ℝ) * slotLower / Wr with hshareDef
    have harm2 : (1 - γ / 3) ^ 2 * δ ≤
        share * (δ - samplingDelta / 324) * (1 - samplingDelta / 2) :=
      baseInputArm_ge_expectedRobustness_half hγ0 hγ1 hδ0 hδ1 hinputShare hsampling0 hsampling
    have hbase := baseProofBranch_ge_expectedRobustness_of_delta_le
      (share := Cr / Wr) (δ := δ) (γ := γ / 2) (factor := factor)
      (κ := (1 : ℝ) / 32) (c := c)
      (by linarith) (by linarith) hδ0 hfactor (by norm_num)
      (by linarith) hc0 hcArm hδhalf
    have harmProof := windowBasePhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr)
      (Wr := Wr) (e := (1 : ℝ) / 4) hfactor.le hWr hC8 (by norm_num)
    have hcancel : Cr / Wr * (((1 : ℝ) / 4) / 8) = Cr / Wr * ((1 : ℝ) / 32) := by ring
    have hquarter : factor * (1 / Wr) * (Fr * ((1 : ℝ) / 4)) =
        factor * (Fr / Wr / 2) * (1 / 2 : ℝ) := by ring
    have harm1double : (1 - γ / 3) ^ 2 * δ ≤ factor * (Fr / Wr / 2) * (1 / 2 : ℝ) := by
      rw [← hquarter]
      refine hhalf.trans (hbase.trans ?_)
      rw [← hcancel]
      exact harmProof
    have hnn : 0 ≤ factor * (Fr / Wr / 2) := by
      have : (0 : ℝ) ≤ Fr / Wr / 2 := by positivity
      exact mul_nonneg hfactor.le this
    have harm1 : (1 - γ / 3) ^ 2 * δ ≤ factor * (Fr / Wr / 2) * (1 - samplingDelta / 2) :=
      harm1double.trans (mul_le_mul_of_nonneg_left hsdHalf hnn)
    rcases le_total (factor * (Fr / Wr / 2)) (share * (δ - samplingDelta / 324)) with hle | hle
    · rw [min_eq_left hle]
      exact harm1
    · rw [min_eq_right hle]
      exact harm2

/-- Two shares each at least `1 - γ/12` have product at least `1 - γ/6`. The analogue of
`window_triple_share` without the outer weighting, where only two shares are combined. -/
theorem windowBase_double_share {γ b s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hb : 1 - γ / 12 ≤ b) (hs : 1 - γ / 12 ≤ s) :
    1 - γ / 6 ≤ b * s := by
  have hx : (0 : ℝ) < 1 - γ / 12 := by linarith
  have h1 : (1 - γ / 12) * (1 - γ / 12) ≤ b * s :=
    mul_le_mul hb hs (by linarith) (by linarith)
  nlinarith [h1, sq_nonneg γ]

set_option maxHeartbeats 1600000 in
/-- **A repetition count for which the threshold without dummy padding is at least
`(1 - γ/3)² · δ`.**

`exists_rep_baseShares` at `γ/2` gives a repetition count `rep > 0` at which the two
complementary shares of the local view are at least `1 - γ/12` (input) and `γ/24` (proof).
Together with the slack `hslot` of the window this gives
`(1 - γ/3)² · δ ≤ bundledPhysicalGeneralWindowBaseRobustThreshold rep …`. The side conditions
`hcAlg` and `hcArm` contain no share, so the constant `c` they require does not depend on `γ`.
By contrast, `exists_rep_generalWindowWeighted_ge_expectedRobustness` needs a third share (the
outer weighting) and loses a second factor of `γ`. -/
theorem exists_rep_generalWindowBase_ge_expectedRobustness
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
  refine ⟨rep, hrep,
    bundledPhysicalGeneralWindowBaseRobustThreshold_ge_expectedRobustness rep slotUpper
      nodeCount bundleBits inputN n F hh hγ0 hγ1 hδ0 hδ1 hε0 hε
      hsampling0 hsampling hloss ?_ ?_ hfactor hc0 hcAlg hcArm hδγ⟩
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
/-- **Existence of a repetition count for the window threshold without dummy padding, at the
Sampling Lemma slot bound.**

`exists_rep_generalWindowBase_ge_expectedRobustness` with `slotUpper` taken to be
`generalSamplingSlotUpper inputN n F samplingDelta`, so that its two window hypotheses are
discharged; the analogue of `exists_rep_generalSamplingWindow_ge_expectedRobustness`. The
hypotheses are those of the weighted version without `inputRepeat`, `proofRepeat` and `hweight`,
and `hcAlg`, `hcArm` contain no share, so `δ ≤ γ/(2c)` holds with a constant `c` independent
of `γ`. -/
theorem exists_rep_generalSamplingWindowBase_ge_expectedRobustness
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
      (1 - γ / 3) ^ 2 * δ ≤
        bundledPhysicalGeneralWindowBaseRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          nodeCount bundleBits inputN n F ε samplingDelta δ := by
  have hsdγ : samplingDelta ≤ γ / 2 := by nlinarith
  have hslack := generalSamplingSlotUpper_slack inputN n F hγ0 hγ1 hsampling0.le hsdγ
    (by linarith)
  have hSnn : (0 : ℝ) ≤ (generalSamplingSlotUpper inputN n F samplingDelta : ℝ) :=
    Nat.cast_nonneg _
  refine exists_rep_generalWindowBase_ge_expectedRobustness
    (generalSamplingSlotUpper inputN n F samplingDelta) nodeCount bundleBits inputN n F hh
    (generalSamplingSlotUpper_pos inputN n F hsampling0.le hμ1)
    (generalSamplingSlotUpper_le inputN n nodeCount F hμC)
    hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    (generalWindowDeviationLoss_le nodeCount F hh hsampling0.le hsdε) ?_
    hfactor hc0 hcAlg hcArm hδγ
  nlinarith [hslack, hSnn]

end

end
end PCP.BGHSV04
