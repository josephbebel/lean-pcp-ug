import PCP.BGHSV04.General.TiledWindow.ProofShare
import PCP.BGHSV04.General.Window.Threshold

/-!
# The general-`m` robustness threshold for the tiled verifier

`bundledPhysicalGeneralTiledWeightedRobustThreshold` is the robustness threshold of the tiled
general verifier, whose local view reads a fixed number `w` of input positions on every line. It is
a minimum of terms, one per test: four *algebraic arms* (the four alternatives of the Lemma 8.8 case
split, each scaled by the proof side's share of the queries) and the *input arm* (the Proximity
input test). It differs from the Sampling-window threshold
`bundledPhysicalGeneralWindowWeightedRobustThreshold` in two ways.

* There is no deviation loss `generalWindowDeviationLoss`. The window threshold lowers each
  algebraic arm by `samplingDelta/12` of its mass, because the window `W` bounds the local view
  only on the lines obeying the Sampling upper tail. The tiled query set has the same size on every
  line (`bundledPhysicalGeneralFullQuerySlotTiled_card` is an equality), so
  `bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMassTiled` needs no
  good event.
* The proof-share hypothesis `γ/48 ≤ Cr/Wr` of the window version becomes a density condition. For
  the Claim 8.5 tiling imbalance to stay below `η·δ/12`, the width must be at least
  `12·slotUpper/(η·δ)` (`PCP.BGHSV04.General.TiledWindow.InputBudget` shows that a loss of order
  `γ` is too large for the input arm), and this bounds the proof share `Cr/(Cr + w)` from above.
  `generalWindowTiledWidth_proofShare` shows the share is at least
  `η·δ·Cr / (12·(Cr·δ + slotUpper))`, and `tiledPhysicalArm_ge_of_widthShare` bounds the algebraic
  arms from it: by the density condition `12 ≤ (Cr/(24·slotUpper))·η·factor·κ` when
  `Cr·δ ≤ slotUpper`, and by `δ`-smallness otherwise.

The main results, `bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness` and
`bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness_of_density`, show that the
threshold is at least Theorem 3.1's expected robustness `(1 - γ/3)²·δ`. The density conditions
concern the input density `slotUpper/Cr ≈ μ` relative to `γ` and `ε`, with no `δ` in them; they are
hypotheses of these theorems.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### The proof share the tiled width leaves -/

/-- The tiled query count `C + generalWindowTiledWidth C slotUpper η δ` is at most
`12·(C·δ + slotUpper)/(η·δ)`. The `C·δ` term comes from the §8.3 width term `⌈6C/η⌉`, the
`slotUpper` term from the Claim 8.5 term `⌈12·slotUpper/(η·δ)⌉`. -/
theorem generalWindowTiledWidth_carrier_le {C slotUpper : ℕ} {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hC : 0 < C) :
    ((C : ℝ) + (generalWindowTiledWidth C slotUpper η δ : ℝ)) * (η * δ) ≤
      12 * ((C : ℝ) * δ + (slotUpper : ℝ)) := by
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hs0 : (0 : ℝ) ≤ (slotUpper : ℝ) := Nat.cast_nonneg _
  have hhead := generalWindowInputWidth_lt (C := C) (γ := η) hC hη0
  have htail : (⌈12 * (slotUpper : ℝ) / (η * δ)⌉₊ : ℝ) < 12 * (slotUpper : ℝ) / (η * δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsum : ((C : ℝ) + (generalWindowTiledWidth C slotUpper η δ : ℝ)) <
      (C : ℝ) + (6 * (C : ℝ) / η + 1) + (12 * (slotUpper : ℝ) / (η * δ) + 1) := by
    unfold generalWindowTiledWidth
    push_cast
    linarith
  have hprod := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℝ) < η * δ)
  have hexpand : ((C : ℝ) + (6 * (C : ℝ) / η + 1) + (12 * (slotUpper : ℝ) / (η * δ) + 1)) *
      (η * δ) =
      (C : ℝ) * (η * δ) + 6 * (C : ℝ) * δ + 12 * (slotUpper : ℝ) + 2 * (η * δ) := by
    field_simp
    ring
  rw [hexpand] at hprod
  have hslack : (C : ℝ) * (η * δ) + 2 * (η * δ) ≤ 6 * ((C : ℝ) * δ) := by
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hδ0) (by linarith : (0 : ℝ) ≤ (C : ℝ)))
      (by linarith : (0 : ℝ) ≤ 1 / 2 - η),
      mul_nonneg (le_of_lt hδ0) (by linarith : (0 : ℝ) ≤ 1 - 2 * η),
      mul_nonneg (le_of_lt hδ0) (by linarith : (0 : ℝ) ≤ (C : ℝ) - 1)]
  linarith

/-- **The proof share at the tiled width**: `C/(C + w)` is at least
`η·δ·C / (12·(C·δ + slotUpper))`. At the §8.3 width alone, `generalWindowInputWidth_proofShare`
gives the `δ`-free bound `η/12`; the Claim 8.5 term lowers it by the input density. -/
theorem generalWindowTiledWidth_proofShare {C slotUpper : ℕ} {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hC : 0 < C) :
    η * δ * (C : ℝ) / (12 * ((C : ℝ) * δ + (slotUpper : ℝ))) ≤
      (C : ℝ) / ((C : ℝ) + (generalWindowTiledWidth C slotUpper η δ : ℝ)) := by
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hs0 : (0 : ℝ) ≤ (slotUpper : ℝ) := Nat.cast_nonneg _
  have hden : (0 : ℝ) < 12 * ((C : ℝ) * δ + (slotUpper : ℝ)) := by nlinarith
  have hW0 : (0 : ℝ) < (C : ℝ) + (generalWindowTiledWidth C slotUpper η δ : ℝ) := by
    have : (0 : ℝ) ≤ (generalWindowTiledWidth C slotUpper η δ : ℝ) := Nat.cast_nonneg _
    linarith
  have hkey := generalWindowTiledWidth_carrier_le (C := C) (slotUpper := slotUpper)
    hη0 hη1 hδ0 hC
  rw [div_le_div_iff₀ hden hW0]
  nlinarith [hkey, hCr]

/-- The tiled width is positive. -/
theorem generalWindowTiledWidth_pos {C slotUpper : ℕ} {η δ : ℝ} (hC : 0 < C) (hη0 : 0 < η) :
    0 < generalWindowTiledWidth C slotUpper η δ := by
  have := generalWindowInputWidth_pos (C := C) (γ := η) hC hη0
  unfold generalWindowTiledWidth
  omega

/-- The tiled width dominates the line's own slot bound, so the tiling is surjective on every
line obeying the Sampling upper tail. -/
theorem generalWindowTiledWidth_ge_slotUpper {C slotUpper : ℕ} {η δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    slotUpper ≤ generalWindowTiledWidth C slotUpper η δ := by
  have hkey := generalWindowTiledWidth_ge_slot C slotUpper η δ
  have hs0 : (0 : ℝ) ≤ (slotUpper : ℝ) := Nat.cast_nonneg _
  have hηδ : (0 : ℝ) < η * δ := by positivity
  have hstep : (slotUpper : ℝ) ≤ 12 * (slotUpper : ℝ) / (η * δ) := by
    rw [le_div_iff₀ hηδ]
    nlinarith [mul_nonneg hs0 (by nlinarith : (0 : ℝ) ≤ 12 - η * δ)]
  have : (slotUpper : ℝ) ≤ (generalWindowTiledWidth C slotUpper η δ : ℝ) := by linarith
  exact_mod_cast this

/-! ### The algebraic arms from the tiled proof share -/

/-- `tiledPhysicalArm_ge_of_share` at a width parameter `η ≤ γ`: if `η·δ·A ≤ share` and
`12 ≤ A·η·factor·κ`, then `(1 - γ/3)²·δ ≤ factor·(share·κ)`. -/
theorem tiledPhysicalArm_ge_of_share_le {share δ γ η factor κ A : ℝ}
    (hγ1 : γ < 1 / 2) (hη0 : 0 < η) (hηγ : η ≤ γ) (hδ0 : 0 < δ)
    (hfactor : 0 < factor) (hκ : 0 < κ)
    (hshare : η * δ * A ≤ share) (hA : 12 ≤ A * η * factor * κ) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (share * κ) := by
  have hbase := tiledPhysicalArm_ge_of_share (γ := η) (δ := δ) (factor := factor) (κ := κ)
    (A := A) hη0 (by linarith) hδ0 hfactor hκ hshare hA
  have h1 : (0 : ℝ) ≤ 1 - γ / 3 := by linarith
  have h2 : 1 - γ / 3 ≤ 1 - η / 3 := by linarith
  have h3 : (1 - γ / 3) ^ 2 ≤ (1 - η / 3) ^ 2 := by nlinarith
  have hmono : (1 - γ / 3) ^ 2 * δ ≤ (1 - η / 3) ^ 2 * δ :=
    mul_le_mul_of_nonneg_right h3 hδ0.le
  linarith

/-- **An algebraic arm from the density condition.** If `Cr·δ ≤ slotUpper` (that is, `δ` is at
most the input density `slotUpper/Cr ≈ μ`), the share is at least
`η·δ·Cr / (12·(Cr·δ + slotUpper))`, and `12 ≤ (Cr/(24·slotUpper))·η·factor·κ`, then
`(1 - γ/3)²·δ ≤ factor·(share·κ)`. No universal constant `c` and no bound `δ ≤ γ/(4c)` are needed.

The bound on `δ` stays quadratic. At `η = γ/4` and `κ = wP·(ε/2^29)/8` with `wP ≤ γ/24`, `hdensity`
forces `slotUpper/Cr = O(γ²·ε)`, and `hdense` then forces `δ = O(γ²·ε)`.
`PCP.BGHSV04.General.Window.QuadraticDelta` traces the factor `wP` to `hweight`, the input arm's
share `1 - γ/6`, which the tiling does not change. What changes is that the constraint concerns
the input density rather than a universal constant. -/
theorem tiledPhysicalArm_ge_of_density {share δ γ η factor κ Cr slotUpper : ℝ}
    (hγ1 : γ < 1 / 2) (hη0 : 0 < η) (hηγ : η ≤ γ) (hδ0 : 0 < δ)
    (hfactor : 0 < factor) (hκ : 0 < κ) (hCr : 0 < Cr)
    (hdense : Cr * δ ≤ slotUpper)
    (hshare : η * δ * Cr / (12 * (Cr * δ + slotUpper)) ≤ share)
    (hdensity : 12 ≤ Cr / (24 * slotUpper) * η * factor * κ) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (share * κ) := by
  have hs0 : (0 : ℝ) < slotUpper := lt_of_lt_of_le (by positivity) hdense
  have hpos : (0 : ℝ) < 12 * (Cr * δ + slotUpper) := by nlinarith
  have hstep : η * δ * (Cr / (24 * slotUpper)) ≤
      η * δ * Cr / (12 * (Cr * δ + slotUpper)) := by
    have heq : η * δ * (Cr / (24 * slotUpper)) = η * δ * Cr / (24 * slotUpper) := by ring
    rw [heq, div_le_div_iff₀ (by positivity) hpos]
    have hb : 12 * (Cr * δ + slotUpper) ≤ 24 * slotUpper := by linarith
    have hnn : (0 : ℝ) ≤ η * δ * Cr := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hnn]
  exact tiledPhysicalArm_ge_of_share_le hγ1 hη0 hηγ hδ0 hfactor hκ
    (le_trans hstep hshare) hdensity

/-- **An algebraic arm at the tiled proof share.** Under the density condition and
`288·δ ≤ η·factor·κ`, `(1 - γ/3)²·δ ≤ factor·(share·κ)`. The proof splits on `Cr·δ ≤ slotUpper`:
in that case `tiledPhysicalArm_ge_of_density` applies; otherwise the share is at least `η/24` and
the bound on `δ` suffices. -/
theorem tiledPhysicalArm_ge_of_widthShare {share δ γ η factor κ Cr slotUpper : ℝ}
    (hγ1 : γ < 1 / 2) (hη0 : 0 < η) (hηγ : η ≤ γ) (hδ0 : 0 < δ)
    (hfactor : 0 < factor) (hκ : 0 < κ) (hCr : 0 < Cr) (hslot : 0 ≤ slotUpper)
    (hshare : η * δ * Cr / (12 * (Cr * δ + slotUpper)) ≤ share)
    (hdensity : 12 ≤ Cr / (24 * slotUpper) * η * factor * κ)
    (hδsmall : 288 * δ ≤ η * factor * κ) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (share * κ) := by
  have hpos : (0 : ℝ) < 12 * (Cr * δ + slotUpper) := by nlinarith
  rcases le_total (Cr * δ) slotUpper with hcase | hcase
  · exact tiledPhysicalArm_ge_of_density hγ1 hη0 hηγ hδ0 hfactor hκ hCr hcase hshare hdensity
  · have hstep : η * δ * (1 / (24 * δ)) ≤ η * δ * Cr / (12 * (Cr * δ + slotUpper)) := by
      have hleft : η * δ * (1 / (24 * δ)) = η / 24 := by
        field_simp
      rw [hleft, div_le_div_iff₀ (by norm_num) hpos]
      have hb : 12 * (Cr * δ + slotUpper) ≤ 24 * (δ * Cr) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hb hη0.le
      have heq : η * (24 * (δ * Cr)) = η * δ * Cr * 24 := by ring
      linarith
    refine tiledPhysicalArm_ge_of_share_le hγ1 hη0 hηγ hδ0 hfactor hκ
      (le_trans hstep hshare) ?_
    have hrw : 1 / (24 * δ) * η * factor * κ = η * factor * κ / (24 * δ) := by ring
    rw [hrw, le_div_iff₀ (by positivity)]
    linarith

/-! ### The tiled threshold -/

/-- The tiled query count, written as the proof-side count `baseGeneralProofCardDen h F` plus the
input width `w`. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_split (w : ℕ) (F : Type) [Field F] [Fintype F]
    (h : ℕ) :
    ((bundledPhysicalGeneralFullQueryCountTiled w F h : ℕ) : ℝ) =
      baseGeneralProofCardDen h F + (w : ℝ) := by
  simp only [bundledPhysicalGeneralFullQueryCountTiled, baseGeneralProofCardDen]
  push_cast
  ring

/-- **The general-`m` robustness threshold of the tiled verifier.** With `M = (7|F| + h) + w` the
exact tiled query count, it is the minimum of the four algebraic arms (each scaled by
`spielmanRobustFactor bundleBits` times the proof weight divided by `M`) and of the minimum of the
proof and input arms, scaled by `1 - samplingDelta/2`. It has the shape of
`bundledPhysicalGeneralWindowWeightedRobustThreshold` with the window replaced by `M` and no
deviation loss, since the tiled local view has the same size on every line. The input arm's
distance `inputFarDelta - samplingDelta/324` is reduced by the Claim 8.5 tiling imbalance
`tilingLoss`. -/
def bundledPhysicalGeneralTiledWeightedRobustThreshold
    (w inputRepeat proofRepeat nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta tilingLoss : ℝ) : ℝ :=
  let M : ℝ := ((bundledPhysicalGeneralFullQueryCountTiled w F nodeCount : ℕ) : ℝ)
  let weightTotal : ℝ := inputRepeat + proofRepeat
  let physicalScale : ℝ :=
    spielmanRobustFactor bundleBits * ((proofRepeat : ℝ) / M / weightTotal)
  let slotRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal *
      ((inputRepeat : ℝ) * slotRatio *
        (inputFarDelta - samplingDelta / 324 - tilingLoss))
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

/-- From `δ ≤ γ/(4c)` and `288 ≤ c·factor·κ`, `288·δ ≤ (γ/4)·factor·κ`. This is the bound on `δ`
that `tiledPhysicalArm_ge_of_widthShare` needs when `slotUpper ≤ Cr·δ`; the window threshold's
corresponding hypothesis has `12` in place of `288`. -/
theorem tiled_delta_small {δ γ c factor κ : ℝ} (hδ0 : 0 < δ) (hc0 : 0 < c)
    (hc : 288 ≤ c * factor * κ) (hδγ : δ ≤ γ / (4 * c)) :
    288 * δ ≤ γ / 4 * factor * κ := by
  have h1 : 4 * c * δ ≤ γ := by
    rw [le_div_iff₀ (by positivity)] at hδγ
    linarith
  have hfk : 0 < factor * κ := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : 4 * c * δ * (factor * κ) ≤ γ * (factor * κ) :=
    mul_le_mul_of_nonneg_right h1 hfk.le
  nlinarith [hc, hδ0]

set_option maxHeartbeats 1600000 in
/-- **The tiled threshold reaches Theorem 3.1's expected robustness, given the algebraic arms.**
At width `generalWindowTiledWidth C slotUpper (γ/4) δ` and tiling loss `γ·δ/48`, the threshold is
at least `(1 - γ/3)²·δ`, provided the inequalities `harmAlg`, `harmArm` for the algebraic arms at
the tiled proof share `Cr/(Cr + w)` hold. They are discharged in
`bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness` (from the density
condition and `δ ≤ γ/(4c)`) and in
`bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness_of_density` (from the
density condition and `Cr·δ ≤ slotUpper`).

Unlike the window version there is no hypothesis `hloss`, since there is no deviation loss. The
input share is still at least `1 - γ/6`, from the §8.3 width term at `γ/4`, and
`tiledInputArm_ge_expectedRobustness_half` absorbs the tiling loss `γ·δ/48`. -/
theorem bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_of_arms
    (slotUpper inputRepeat proofRepeat nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hweight : 1 - γ / 24 ≤
      (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (harmAlg : (1 - γ / 3) ^ 2 * δ ≤ spielmanRobustFactor bundleBits *
      (baseGeneralProofCardDen nodeCount F /
          (baseGeneralProofCardDen nodeCount F +
            ((generalWindowTiledWidth
              (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
              slotUpper (γ / 4) δ : ℕ) : ℝ)) *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8)))
    (harmArm : (1 - γ / 3) ^ 2 * δ ≤ spielmanRobustFactor bundleBits *
      (baseGeneralProofCardDen nodeCount F /
          (baseGeneralProofCardDen nodeCount F +
            ((generalWindowTiledWidth
              (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
              slotUpper (γ / 4) δ : ℕ) : ℝ)) *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralTiledWeightedRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        inputRepeat proofRepeat nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hFr : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  set W : ℕ := generalWindowTiledWidth
    (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ with hWdef
  set factor : ℝ := spielmanRobustFactor bundleBits with hfactorDef
  set Cr : ℝ := baseGeneralProofCardDen nodeCount F with hCrDef
  set Fr : ℝ := (Fintype.card F : ℝ) with hFrDef
  set wt : ℝ := (inputRepeat : ℝ) + (proofRepeat : ℝ) with hwtDef
  have hProofR : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
  have hwt : 0 < wt := by
    rw [hwtDef]; linarith [Nat.cast_nonneg (α := ℝ) inputRepeat]
  set wP : ℝ := (proofRepeat : ℝ) / wt with hwPDef
  have hwP : 0 < wP := by rw [hwPDef]; positivity
  have hCrpos : (0 : ℝ) < Cr := by
    rw [hCrDef]
    exact_mod_cast hCnat
  set Wr : ℝ := Cr + (W : ℝ) with hWrDef
  have hWr : (0 : ℝ) < Wr := by
    rw [hWrDef]
    have : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
    linarith
  have hC8 : Cr ≤ 8 * Fr := baseGeneralProofCardDen_le_eight nodeCount F hh
  have hscale : (proofRepeat : ℝ) / Wr / wt = wP / Wr := by
    rw [hwPDef]; field_simp
  -- the four algebraic arms
  have halg : ∀ κ : ℝ, ε / 2 ^ 28 ≤ κ →
      (1 - γ / 3) ^ 2 * δ ≤ factor * (wP / Wr) * (Fr * κ) := by
    intro κ hκ
    have hbase : (1 - γ / 3) ^ 2 * δ ≤ factor * (Cr / Wr * (wP * (ε / 2 ^ 29) / 8)) := harmAlg
    have harm := windowPhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (wP := wP) (e := ε / 2 ^ 29) hfactor.le hWr hC8 hwP.le (by positivity)
    have hend : Fr * (ε / 2 ^ 29) ≤ Fr * κ := by
      have : ε / 2 ^ 29 ≤ κ := by linarith
      exact mul_le_mul_of_nonneg_left this hFr.le
    have hmono : factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) ≤
        factor * (wP / Wr) * (Fr * κ) := by
      refine mul_le_mul_of_nonneg_left hend ?_
      have : (0 : ℝ) ≤ wP / Wr := by positivity
      exact mul_nonneg hfactor.le this
    have hring : factor * (wP * (Fr / Wr) * (ε / 2 ^ 29)) =
        factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) := by ring
    calc (1 - γ / 3) ^ 2 * δ ≤ factor * (Cr / Wr * (wP * (ε / 2 ^ 29) / 8)) := hbase
      _ ≤ factor * (wP * (Fr / Wr) * (ε / 2 ^ 29)) := harm
      _ = factor * (wP / Wr) * (Fr * (ε / 2 ^ 29)) := hring
      _ ≤ factor * (wP / Wr) * (Fr * κ) := hmono
  unfold bundledPhysicalGeneralTiledWeightedRobustThreshold
  dsimp only
  rw [bundledPhysicalGeneralFullQueryCountTiled_split]
  rw [← hCrDef, ← hFrDef, ← hWrDef, ← hwtDef, hscale]
  refine le_min (halg _ le_rfl) (le_min (halg _ (by linarith))
    (le_min ?_ (le_min (halg _ (by linarith)) ?_)))
  · have hpair : (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) = Fr * (1 - 19 * ε) := by
      rw [hFrDef]
      simp [Fintype.card_prod]
      ring
    rw [hpair]
    exact halg _ (by linarith)
  · -- the input arm
    set share : ℝ := (inputRepeat : ℝ) / wt * ((W : ℝ) / Wr) with hshareDef
    have hinputEq : Fr / Wr / wt *
        ((inputRepeat : ℝ) * ((W : ℝ) / Fr) * (δ - samplingDelta / 324 - γ * δ / 48)) =
        share * (δ - samplingDelta / 324 - γ * δ / 48) := by
      rw [hshareDef]
      field_simp
    have hproofEq : Fr / Wr / wt * ((proofRepeat : ℝ) / 2) = wP * (Fr / Wr) / 2 := by
      rw [hwPDef]
      field_simp
    have hsdHalf : (1 : ℝ) / 2 ≤ 1 - samplingDelta / 2 :=
      window_sampling_half hγ1 hγ0 hδ1 hδ0 hsampling
    have hwidthShare : 1 - γ / 24 ≤ (W : ℝ) / Wr := by
      have hbase := generalWindowTiledWidth_inputShare
        (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
        (slotUpper := slotUpper) (γ := γ / 4) (δ := δ) hCnat (by linarith)
      rw [← hWdef] at hbase
      have hquarter : γ / 4 / 6 = γ / 24 := by ring
      rw [hquarter] at hbase
      rw [hWrDef, hCrDef]
      exact hbase
    have hinputShare : 1 - γ / 6 ≤ share := by
      have htriple := window_triple_share (γ := γ) (a := (inputRepeat : ℝ) / wt) (b := 1)
        (s := (W : ℝ) / Wr) hγ0 hγ1 hweight (by linarith) hwidthShare
      have hcollapse : (inputRepeat : ℝ) / wt * 1 * ((W : ℝ) / Wr) = share := by
        rw [hshareDef]; ring
      rw [hcollapse] at htriple
      exact htriple
    have harm2 : (1 - γ / 3) ^ 2 * δ ≤
        share * (δ - samplingDelta / 324 - γ * δ / 48) * (1 - samplingDelta / 2) := by
      have hη : γ * δ / 8 ≤ generalWindowTilingEta γ δ := by
        unfold generalWindowTilingEta
        nlinarith [mul_pos hγ0 hδ0]
      have hmain := tiledInputArm_ge_expectedRobustness_half (share := share) (δ := δ)
        (samplingDelta := samplingDelta) (γ := γ) (η := γ * δ / 8) hγ0 hγ1 hδ0 hδ1
        hinputShare hsampling0 hsampling hη
      have hloss : γ * δ / 8 / 6 = γ * δ / 48 := by ring
      rw [hloss] at hmain
      exact hmain
    have hbase : (1 - γ / 3) ^ 2 * δ ≤ factor * (Cr / Wr * (wP / 32)) := harmArm
    have harmProof := windowPhysicalArm_ge (factor := factor) (Fr := Fr) (Cr := Cr) (Wr := Wr)
      (wP := wP) (e := (1 : ℝ) / 4) hfactor.le hWr hC8 hwP.le (by norm_num)
    have hcancel : Cr / Wr * (wP * ((1 : ℝ) / 4) / 8) = Cr / Wr * (wP / 32) := by ring
    have hhalf : factor * (wP * (Fr / Wr) * ((1 : ℝ) / 4)) =
        factor * (wP * (Fr / Wr) / 2) * (1 / 2 : ℝ) := by ring
    have harm1double : (1 - γ / 3) ^ 2 * δ ≤ factor * (wP * (Fr / Wr) / 2) * (1 / 2 : ℝ) := by
      rw [← hhalf]
      refine hbase.trans ?_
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
        (share * (δ - samplingDelta / 324 - γ * δ / 48)) with hle | hle
    · rw [min_eq_left hle]
      exact harm1
    · rw [min_eq_right hle]
      exact harm2


/-! ### Discharging the two arms -/

set_option maxHeartbeats 1600000 in
/-- **The tiled threshold reaches Theorem 3.1's expected robustness.**

Compared with `bundledPhysicalGeneralWindowWeightedRobustThreshold_ge_expectedRobustness`:

* there is no `hloss`, since the deviation loss is `0` for the tiled query set; and
* the proof-share hypothesis `γ/48 ≤ Cr/Wr` is replaced by the density hypotheses `hdensityAlg`,
  `hdensityArm`, conditions on the input density `slotUpper/Cr ≈ μ` relative to `γ` and `ε`, with
  no `δ` in them.

The constants in `hcAlg`, `hcArm` are `288` where the window version has `12`, because the case
`slotUpper ≤ Cr·δ` needs `288·δ ≤ (γ/4)·factor·κ` (`tiled_delta_small`). -/
theorem bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness
    (slotUpper inputRepeat proofRepeat nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ c : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hweight : 1 - γ / 24 ≤
      (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 288 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hcArm : 288 ≤ c * spielmanRobustFactor bundleBits *
      ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32))
    (hδγ : δ ≤ γ / (4 * c))
    (hdensityAlg : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hdensityArm : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralTiledWeightedRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        inputRepeat proofRepeat nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hCrpos : (0 : ℝ) < baseGeneralProofCardDen nodeCount F := by
    rw [baseGeneralProofCardDen]
    exact_mod_cast hCnat
  have hwtpos : (0 : ℝ) < (inputRepeat : ℝ) + (proofRepeat : ℝ) := by
    have : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
    linarith [Nat.cast_nonneg (α := ℝ) inputRepeat]
  have hshareBase := generalWindowTiledWidth_proofShare
    (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (slotUpper := slotUpper) (η := γ / 4) (δ := δ) (by linarith) (by linarith) hδ0 hCnat
  refine bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_of_arms slotUpper inputRepeat
    proofRepeat nodeCount bundleBits F hh hProof hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    hweight hfactor ?_ ?_
  · exact tiledPhysicalArm_ge_of_widthShare (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos (Nat.cast_nonneg _) hshareBase hdensityAlg
      (tiled_delta_small hδ0 hc0 hcAlg hδγ)
  · exact tiledPhysicalArm_ge_of_widthShare (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos (Nat.cast_nonneg _) hshareBase hdensityArm
      (tiled_delta_small hδ0 hc0 hcArm hδγ)

set_option maxHeartbeats 1600000 in
/-- **The tiled threshold reaches the expected robustness under the density condition.** If
`Cr·δ ≤ slotUpper` (`hδμ`) and the density hypotheses hold, the threshold is at least
`(1 - γ/3)²·δ`; no constant `c` and no bound `δ ≤ γ/(4c)` are needed.

The bound on `δ` remains quadratic. `PCP.BGHSV04.General.Window.QuadraticDelta` traces the window
threshold's `δ = O(γ²·ε)` to `physicalScale`, which multiplies every algebraic arm by the proof
weight `wP`, and `hweight` caps `wP` at `γ/24` because the input arm's share must reach `1 - γ/6`.
The tiling changes the denominator of the shares and removes the deviation loss, but not the factor
`wP`: `hdensityAlg` at `κ = wP·(ε/2^29)/8` forces `slotUpper/Cr = O(γ²·ε)`, and `hδμ` then forces
`δ = O(γ²·ε)`, the same order as `δ ≤ γ/(4c)` gives. -/
theorem bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_expectedRobustness_of_density
    (slotUpper inputRepeat proofRepeat nodeCount bundleBits : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ}
    (hh : nodeCount ≤ Fintype.card F) (hProof : 0 < proofRepeat)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hweight : 1 - γ / 24 ≤
      (inputRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)))
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hδμ : baseGeneralProofCardDen nodeCount F * δ ≤ (slotUpper : ℝ))
    (hdensityAlg : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * (ε / 2 ^ 29) / 8))
    (hdensityArm : 12 ≤
      baseGeneralProofCardDen nodeCount F / (24 * (slotUpper : ℝ)) * (γ / 4) *
        spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / ((inputRepeat : ℝ) + (proofRepeat : ℝ)) / 32)) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralTiledWeightedRobustThreshold
        (generalWindowTiledWidth
          (bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F) slotUpper (γ / 4) δ)
        inputRepeat proofRepeat nodeCount bundleBits F ε samplingDelta δ (γ * δ / 48) := by
  have hCnat : 0 < bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F nodeCount
  have hCrpos : (0 : ℝ) < baseGeneralProofCardDen nodeCount F := by
    rw [baseGeneralProofCardDen]
    exact_mod_cast hCnat
  have hwtpos : (0 : ℝ) < (inputRepeat : ℝ) + (proofRepeat : ℝ) := by
    have : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
    linarith [Nat.cast_nonneg (α := ℝ) inputRepeat]
  have hshareBase := generalWindowTiledWidth_proofShare
    (C := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F)
    (slotUpper := slotUpper) (η := γ / 4) (δ := δ) (by linarith) (by linarith) hδ0 hCnat
  refine bundledPhysicalGeneralTiledWeightedRobustThreshold_ge_of_arms slotUpper inputRepeat
    proofRepeat nodeCount bundleBits F hh hProof hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling
    hweight hfactor ?_ ?_
  · exact tiledPhysicalArm_ge_of_density (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos hδμ hshareBase hdensityAlg
  · exact tiledPhysicalArm_ge_of_density (γ := γ) (η := γ / 4) hγ1 (by linarith) (by linarith)
      hδ0 hfactor (by positivity) hCrpos hδμ hshareBase hdensityArm

end

end
end PCP.BGHSV04
