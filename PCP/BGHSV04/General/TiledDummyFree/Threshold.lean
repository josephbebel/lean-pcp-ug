import PCP.BGHSV04.General.TiledWindow.Threshold
import PCP.BGHSV04.General.DummyFree.Threshold

/-!
# The robustness threshold of the tiled, dummy-free general-`m` verifier

This file defines `bundledPhysicalGeneralBaseTiledRobustThreshold`, the lower bound on the expected
robustness that the soundness proof (Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) gives for the tiled,
dummy-free verifier, and shows that it is at least Theorem 3.1's expected robustness
`(1 - γ/3)²·δ`. The threshold is a minimum of five terms ("arms"): four algebraic terms and a
last term that is the smaller of a proof part and an input part.

The tiled threshold with the §8.3 weighting, `bundledPhysicalGeneralTiledWeightedRobustThreshold`,
scales the four algebraic terms by the proof share `wP = proofRepeat/(inputRepeat + proofRepeat)`,
which its hypothesis `hweight` caps at `γ/24` because the input term needs a share `1 - γ/6` of the
same weighting. Its density condition

`12 ≤ Cr/(24·slotUpper) · (γ/4) · factor · (wP·(ε/2^29)/8)`

therefore forces `slotUpper/Cr = O(γ²·ε)` (`tiledPhysicalArm_ge_of_density`), and its `hcAlg`
forces `c = Ω(1/(γε))` and hence `δ = O(γ²ε)`.

Here there is no weighting: the hypotheses contain no `hweight`, the input share is `w/(Cr + w)`,
determined by the width alone (`generalWindowTiledWidth_inputShare`), and the proof share is the
complementary `Cr/(Cr + w)`. So `wP` disappears from every side condition:

* `hcAlg` becomes `288 ≤ c·factor·((ε/2^29)/8)`, so `c` depends only on `ε` and the condition
  `δ ≤ γ/(4c)` of Theorem 3.1 suffices, rather than `δ = O(γ²ε)`;
* the density condition becomes `12 ≤ Cr/(24·slotUpper)·(γ/4)·factor·((ε/2^29)/8)`, i.e.
  `slotUpper/Cr = O(γ·ε)`, one factor of `γ` weaker than the `O(γ²·ε)` of the weighted threshold.

The two features of tiling remain: there is no deviation loss (the proof-side query set has the
same size on every line), and the tiling loss of the input term is `γ·δ/48`, which
`tiledInputArm_ge_expectedRobustness_half` absorbs.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- **The robustness threshold of the tiled, dummy-free general-`m` verifier.** With
`M = (7|F| + nodeCount) + w` the tiled query count (`bundledPhysicalGeneralFullQueryCountTiled`),
`factor = spielmanRobustFactor bundleBits` and `physicalScale = factor / M`, it is the minimum of
the four algebraic terms `physicalScale·|F|·(ε/2^28)`, `physicalScale·|F|·(1 - 9ε)`,
`physicalScale·2|F|·(1 - 19ε)/2`, `physicalScale·|F|·(1 - 41ε)/5` and of
`min(factor·|F|/(2M), (|F|/M)·(w/|F|)·(inputFarDelta - samplingDelta/324 - tilingLoss))
·(1 - samplingDelta/2)`.

This is `bundledPhysicalGeneralTiledWeightedRobustThreshold` without the outer §8.3 weighting: the
input part of the last term carries the width share `w/M` of the query count, and no separate
proof/input weights appear. -/
def bundledPhysicalGeneralBaseTiledRobustThreshold
    (w nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta tilingLoss : ℝ) : ℝ :=
  let M : ℝ := ((bundledPhysicalGeneralFullQueryCountTiled w F nodeCount : ℕ) : ℝ)
  let physicalScale : ℝ := spielmanRobustFactor bundleBits * (1 / M)
  let slotRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ := (Fintype.card F : ℝ) / M * (1 / 2 : ℝ)
  let inputLower : ℝ := (Fintype.card F : ℝ) / M *
    (slotRatio * (inputFarDelta - samplingDelta / 324 - tilingLoss))
  min
    (physicalScale * ((Fintype.card F : ℝ) * (ε / 2 ^ 28)))
    (min
      (physicalScale * ((Fintype.card F : ℝ) * (1 - 9 * ε)))
      (min
        (physicalScale * ((Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)))
        (min
          (physicalScale * ((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)))
          (min (spielmanRobustFactor bundleBits * proofLower) inputLower *
            (1 - samplingDelta / 2)))))

/-! ### The two parts of the last term -/

/-- **The proof part of the last term.** If `samplingDelta ≤ γδ/2`, `Cr ≤ 8·Fr` and
`(1 - γ/3)²·δ ≤ factor·(Cr/Wr)/32`, then `(1 - γ/3)²·δ ≤ factor·(Fr/Wr)/2·(1 - samplingDelta/2)`.
The proof applies `windowBasePhysicalArm_ge` at `e = 1/4` and then `1/2 ≤ 1 - samplingDelta/2`. -/
theorem baseTiledProofArm_ge {factor Fr Cr Wr δ γ samplingDelta : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 ≤ factor) (hFr : 0 ≤ Fr) (hWr : 0 < Wr) (hC8 : Cr ≤ 8 * Fr)
    (harmArm : (1 - γ / 3) ^ 2 * δ ≤ factor * (Cr / Wr * ((1 : ℝ) / 32))) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (Fr / Wr * (1 / 2 : ℝ)) * (1 - samplingDelta / 2) := by
  have hsdHalf : (1 : ℝ) / 2 ≤ 1 - samplingDelta / 2 :=
    window_sampling_half hγ1 hγ0 hδ1 hδ0 hsampling
  have harmProof := windowBasePhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
    (e := (1 : ℝ) / 4) hfactor hWr hC8 (by norm_num)
  have hcancel : Cr / Wr * (((1 : ℝ) / 4) / 8) = Cr / Wr * ((1 : ℝ) / 32) := by ring
  have hquarter : factor * (1 / Wr) * (Fr * ((1 : ℝ) / 4)) =
      factor * (Fr / Wr * (1 / 2 : ℝ)) * (1 / 2 : ℝ) := by ring
  have harm1double : (1 - γ / 3) ^ 2 * δ ≤ factor * (Fr / Wr * (1 / 2 : ℝ)) * (1 / 2 : ℝ) := by
    rw [← hquarter]
    refine harmArm.trans ?_
    rw [← hcancel]
    exact harmProof
  have hnn : 0 ≤ factor * (Fr / Wr * (1 / 2 : ℝ)) := by
    have : (0 : ℝ) ≤ Fr / Wr * (1 / 2 : ℝ) := by positivity
    exact mul_nonneg hfactor this
  exact harm1double.trans (mul_le_mul_of_nonneg_left hsdHalf hnn)

/-- **The input part of the last term.** If `0 < samplingDelta ≤ γδ/2` and the width share
satisfies `1 - γ/24 ≤ Wc/Wr`, then
`(1 - γ/3)²·δ ≤ (Fr/Wr)·((Wc/Fr)·(δ - samplingDelta/324 - γδ/48))·(1 - samplingDelta/2)`. The
field cardinality `Fr` cancels, leaving the width share `Wc/Wr`, and the tiling loss `γδ/48` is
absorbed by `tiledInputArm_ge_expectedRobustness_half`. -/
theorem baseTiledInputArm_ge {Fr Wc Wr δ γ samplingDelta : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hFr : Fr ≠ 0) (hWr : Wr ≠ 0)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hwidthShare : 1 - γ / 24 ≤ Wc / Wr) :
    (1 - γ / 3) ^ 2 * δ ≤
      Fr / Wr * (Wc / Fr * (δ - samplingDelta / 324 - γ * δ / 48)) *
        (1 - samplingDelta / 2) := by
  have heq : Fr / Wr * (Wc / Fr * (δ - samplingDelta / 324 - γ * δ / 48)) =
      Wc / Wr * (δ - samplingDelta / 324 - γ * δ / 48) := by
    field_simp
  rw [heq]
  have hshare : 1 - γ / 6 ≤ Wc / Wr := by linarith
  have hη : γ * δ / 8 ≤ generalWindowTilingEta γ δ := by
    unfold generalWindowTilingEta
    nlinarith [mul_pos hγ0 hδ0]
  have hmain := tiledInputArm_ge_expectedRobustness_half (share := Wc / Wr) (δ := δ)
    (samplingDelta := samplingDelta) (γ := γ) (η := γ * δ / 8) hγ0 hγ1 hδ0 hδ1
    hshare hsampling0 hsampling hη
  have hloss : γ * δ / 8 / 6 = γ * δ / 48 := by ring
  rw [hloss] at hmain
  exact hmain

/-! ### The threshold is at least the expected robustness -/

set_option maxHeartbeats 1600000 in
/-- **The threshold is at least `(1 - γ/3)²·δ`, given bounds on two algebraic terms.** At the width
`w = generalWindowTiledWidth C slotUpper (γ/4) δ` with
`C = bundledPhysicalGeneralQueryCount F nodeCount + |F|`, tiling loss `γδ/48` and
`inputFarDelta = δ`, writing `Cr = baseGeneralProofCardDen nodeCount F`, the hypotheses
`harmAlg` and `harmArm` bound `(1 - γ/3)²·δ` by `factor·Cr/(Cr + w)` times `(ε/2^29)/8` and `1/32`
respectively; the conclusion is
`(1 - γ/3)²·δ ≤ bundledPhysicalGeneralBaseTiledRobustThreshold w …`.

This is `bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_of_arms` without the factor `wP` in
`harmAlg`/`harmArm` and without `hweight`: the input share comes from the width alone. -/
theorem bundledPhysicalGeneralBaseTiledRobustThreshold_ge_of_arms
    (slotUpper nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (harmAlg : (1 - γ / 3) ^ 2 * δ ≤ spielmanRobustFactor bundleBits *
      (baseGeneralProofCardDen nodeCount F /
          (baseGeneralProofCardDen nodeCount F +
            ((generalWindowTiledWidth
              (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
              slotUpper (γ / 4) δ : ℕ) : ℝ)) * ((ε / 2 ^ 29) / 8)))
    (harmArm : (1 - γ / 3) ^ 2 * δ ≤ spielmanRobustFactor bundleBits *
      (baseGeneralProofCardDen nodeCount F /
          (baseGeneralProofCardDen nodeCount F +
            ((generalWindowTiledWidth
              (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
              slotUpper (γ / 4) δ : ℕ) : ℝ)) * ((1 : ℝ) / 32))) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseTiledRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  set W : ℕ := generalWindowTiledWidth
    (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ with hWdef
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set Cr : ℝ := baseGeneralProofCardDen nodeCount F with hCrDef
  set Fr : ℝ := (Fintype.card F : ℝ) with hFrDef
  have hCrpos : (0 : ℝ) < Cr := by
    rw [hCrDef]
    exact_mod_cast hCnat
  set Wr : ℝ := Cr + (W : ℝ) with hWrDef
  have hWr : (0 : ℝ) < Wr := by
    rw [hWrDef]
    have : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
    linarith
  have hC8 : Cr ≤ 8 * Fr := baseGeneralProofCardDen_le_eight nodeCount F hh
  have halg : ∀ κ : ℝ, ε / 2 ^ 28 ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤ factor * (1 / Wr) * (Fr * κ) := by
    intro κ hκ
    have harm := windowBasePhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (e := ε / 2 ^ 29) hfactor.le hWr hC8 (by positivity)
    have hend : Fr * (ε / 2 ^ 29) ≤ Fr * κ := by
      have : ε / 2 ^ 29 ≤ κ := by linarith
      exact mul_le_mul_of_nonneg_left this hFr.le
    have hmono : factor * (1 / Wr) * (Fr * (ε / 2 ^ 29)) ≤ factor * (1 / Wr) * (Fr * κ) := by
      refine mul_le_mul_of_nonneg_left hend ?_
      have : (0 : ℝ) ≤ 1 / Wr := by positivity
      exact mul_nonneg hfactor.le this
    calc (1 - γ / 3) ^ 2 * δ ≤ factor * (Cr / Wr * ((ε / 2 ^ 29) / 8)) := harmAlg
      _ ≤ factor * (1 / Wr) * (Fr * (ε / 2 ^ 29)) := harm
      _ ≤ factor * (1 / Wr) * (Fr * κ) := hmono
  have hwidthShare : 1 - γ / 24 ≤ (W : ℝ) / Wr := by
    have hbase := generalWindowTiledWidth_inputShare
      (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
      (slotUpper := slotUpper) (γ := γ / 4) (δ := δ) hCnat (by linarith)
    rw [← hWdef] at hbase
    have hquarter : γ / 4 / 6 = γ / 24 := by ring
    rw [hquarter] at hbase
    rw [hWrDef, hCrDef]
    exact hbase
  unfold bundledPhysicalGeneralBaseTiledRobustThreshold
  dsimp only
  rw [bundledPhysicalGeneralFullQueryCountTiled_split]
  rw [← hCrDef, ← hFrDef, ← hWrDef]
  refine le_min (halg _ le_rfl) (le_min (halg _ (by linarith)) (le_min ?_
    (le_min (halg _ (by linarith)) ?_)))
  · have hpair : (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) = Fr * (1 - 19 * ε) := by
      rw [hFrDef]
      simp [Fintype.card_prod]
      ring
    rw [hpair]
    exact halg _ (by linarith)
  · rcases le_total (factor * (Fr / Wr * (1 / 2 : ℝ)))
        (Fr / Wr * ((W : ℝ) / Fr * (δ - samplingDelta / 324 - γ * δ / 48))) with hle | hle
    · rw [min_eq_left hle]
      exact baseTiledProofArm_ge hγ0 hγ1 hδ0 hδ1 hsampling hfactor.le hFr.le hWr hC8 harmArm
    · rw [min_eq_right hle]
      exact baseTiledInputArm_ge hγ0 hγ1 hδ0 hδ1 (ne_of_gt hFr) (ne_of_gt hWr) hsampling0
        hsampling hwidthShare

/-! ### The two algebraic terms -/

set_option maxHeartbeats 1600000 in
/-- **The threshold is at least the expected robustness when `δ ≤ γ/(4c)`.**

Compare `bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness`: there is no
`hweight`, and `wP` does not occur in `hcAlg`, `hcArm`, `hdensityAlg`, `hdensityArm`. The constant
`c` that the two `hc` conditions force therefore depends only on `ε`, not on `γ`, so `hδγ` is the
condition `δ ≤ γ/(4c)` of Theorem 3.1 and not `δ = O(γ²ε)` as in the weighted case
(`exists_delta_gamma_outside_window`). The two algebraic terms are bounded by
`tiledPhysicalArm_ge_of_widthShare`. -/
theorem bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness
    (slotUpper nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 288 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hcArm : 288 ≤ c * spielmanRobustFactor bundleBits * ((1 : ℝ) / 32))
    (hδγ : δ ≤ γ / (4 * c))
    (hdensityAlg : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hdensityArm : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits * ((1 : ℝ) / 32)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseTiledRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hCrpos : (0 : ℝ) < baseGeneralProofCardDen nodeCount F := by
    rw [baseGeneralProofCardDen]
    exact_mod_cast hCnat
  have hshareBase := generalWindowTiledWidth_proofShare
    (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (slotUpper := slotUpper) (η := γ / 4) (δ := δ) (by linarith) (by linarith) hδ0 hCnat
  refine bundledPhysicalGeneralBaseTiledRobustThreshold_ge_of_arms slotUpper nodeCount bundleBits
    F hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hfactor ?_ ?_
  · exact tiledPhysicalArm_ge_of_widthShare (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos (Nat.cast_nonneg _) hshareBase hdensityAlg
      (tiled_delta_small hδ0 hc0 hcAlg hδγ)
  · exact tiledPhysicalArm_ge_of_widthShare (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by norm_num) hCrpos (Nat.cast_nonneg _) hshareBase hdensityArm
      (tiled_delta_small hδ0 hc0 hcArm hδγ)

set_option maxHeartbeats 1600000 in
/-- **The threshold is at least the expected robustness, from the density condition alone.**

This covers the regime `Cr·δ ≤ slotUpper`, with no constant `c` and no condition `hδγ`. Here
`hdensityAlg` reads `12 ≤ Cr/(24·slotUpper)·(γ/4)·factor·((ε/2^29)/8)`, with no `wP`, so it bounds
the input density by `slotUpper/Cr = O(γ·ε)`, linear in `γ`, whereas
`bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness_of_density` needs
`O(γ²·ε)`. This is the factor of `γ` that `PCP.BGHSV04.General.Window.QuadraticDelta` attributes
to the weighting. The two algebraic terms are bounded by `tiledPhysicalArm_ge_of_density`. -/
theorem bundledPhysicalGeneralBaseTiledRobustThreshold_ge_expectedRobustness_of_density
    (slotUpper nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ}
    (hh : nodeCount ≤ Fintype.card F)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hδμ : baseGeneralProofCardDen nodeCount F * δ ≤ (slotUpper : ℝ))
    (hdensityAlg : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits * ((ε / 2 ^ 29) / 8))
    (hdensityArm : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits * ((1 : ℝ) / 32)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseTiledRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hCrpos : (0 : ℝ) < baseGeneralProofCardDen nodeCount F := by
    rw [baseGeneralProofCardDen]
    exact_mod_cast hCnat
  have hshareBase := generalWindowTiledWidth_proofShare
    (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (slotUpper := slotUpper) (η := γ / 4) (δ := δ) (by linarith) (by linarith) hδ0 hCnat
  refine bundledPhysicalGeneralBaseTiledRobustThreshold_ge_of_arms slotUpper nodeCount bundleBits
    F hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling hfactor ?_ ?_
  · exact tiledPhysicalArm_ge_of_density (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos hδμ hshareBase hdensityAlg
  · exact tiledPhysicalArm_ge_of_density (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by norm_num) hCrpos hδμ hshareBase hdensityArm

end

end
end PCP.BGHSV04
