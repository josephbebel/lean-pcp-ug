import PCP.BGHSV04.General.FullCarrier.InputSlot
import PCP.BGHSV04.Bundle.DummyFree.Reachability
import PCP.BGHSV04.General.Parameters.ConstantAbsorption

/-!
# The §8.3 oracle shares at general ambient dimension

In §8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, the robustness
threshold of the base verifier is a minimum of terms, each weighted by the share of the local view
that one oracle (proof or repeated input) occupies. At ambient dimension one every input location
lies on every canonical line (`proximityInputSlotRep_card_dim_one`), so the input part of the view
has exactly `rep · K` queries for every line, and `bundledPhysicalShort_baseOracleShares` computes
the shares exactly. At `m ≥ 2` the number of input locations on a line,
`Nat.card (proximityInputSlot …)`, varies with the line, and the Sampling Lemma controls it only for
most lines. This file proves the general-dimensional replacement:

* `eventProb_proximityInputSlot_natCard_gt_le_of_smallBias`: the upper-deviation counterpart of
  `eventProb_proximityInputSlot_natCard_lt_le_of_smallBias`. Together they say that all but a `δ/6`
  fraction of canonical lines meet between `(1 - δ/648)·K/|F|^n` and `(1 + δ/648)·K/|F|^n` input
  locations.
* `exists_rep_shares_of_slotBounds`: a single repetition count `rep` for which both shares are
  large enough for every input-slot size in a window `[lo, hi]` with `hi ≤ (3/2)·lo`. This works
  because the input share increases and the proof share decreases with the slot size, and the
  admissible range of `rep · x` has ratio greater than `2`, while the Sampling Lemma's window has
  ratio `(1 + δ/648)/(1 - δ/648) < 3/2`.
* `exists_rep_proximityInputSlot_baseRobustThreshold_ge_expectedRobustness`: the two combined. There
  is a single `rep` such that, for all but a `sd/6` fraction of canonical lines, the dummy-free
  threshold evaluated at that line's input-slot size is at least Theorem 3.1's expected robustness
  `(1 - γ/3)² · δ`.
* `exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness`: the same
  statement for the query set the general-dimensional verifier reads
  (`bundledPhysicalGeneralQuerySlot F h`, of size `6|F| + h`, denominator `7|F| + h`, with the
  Low-Degree term `ε/2^28`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open Probability

noncomputable section

variable {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]

/-- Upper-deviation counterpart of `eventProb_proximityInputSlot_natCard_lt_le_of_smallBias`.

For a `λ`-biased family of nonzero directions, under the same parameter condition, at most a
`δ/12` fraction of canonical lines meet more than `(1 + δ/648) · K / |F|^n` input locations. The
proof applies `claim85_canonical_input_density_bad_probability_le_of_smallBias` to
`A = inputLocationEvent` and uses `Nat.card (proximityInputSlot …) = |F| · ρ(line)`. -/
theorem eventProb_proximityInputSlot_natCard_gt_le_of_smallBias
    [Nonempty Y] {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (lambda δ : ℝ) (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hdelta : 0 < δ) (hK : 0 < K)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ δ / 12) :
    eventProb (fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
        (1 + δ / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n) <
          (Nat.card (proximityInputSlot direction
            (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ)) ≤ δ / 12 := by
  classical
  have hglobal : eventProb (inputLocationEvent inputPoint) =
      (K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1) :=
    eventProb_inputLocationEvent_eq_pow inputPoint hinj
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmu : 0 < eventProb (inputLocationEvent inputPoint) := by
    rw [hglobal]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  have hbad := claim85_canonical_input_density_bad_probability_le_of_smallBias
    (F := F) (inputLocationEvent inputPoint) direction hdirY lambda δ hsmall hlambda hdelta hmu
      (by rw [hglobal]; exact hparam)
  refine le_trans (eventProb_mono ?_) hbad
  intro s hs
  have hdir : direction s.1 (nonzeroDirectionPivot (F := F) direction hdirY s.1) ≠ 0 :=
    nonzeroDirectionPivot_spec (F := F) direction hdirY s.1
  have hcard := proximityInputSlot_natCard_eq_lineDensity
    (direction := direction) (pivot := nonzeroDirectionPivot (F := F) direction hdirY)
    s hdir inputPoint hinj
  rw [hcard] at hs
  have hkey : (1 + δ / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n) =
      (Fintype.card F : ℝ) * ((1 + δ / 648) * eventProb (inputLocationEvent inputPoint)) := by
    rw [hglobal]
    field_simp
    ring
  rw [hkey] at hs
  exact lt_of_mul_lt_mul_left hs (le_of_lt hFpos)

/-- A single repetition count for a window of input-slot sizes.

Given `0 < lo`, `hi ≤ (3/2)·lo`, `hi ≤ C` and `0 < γ < 1/2`, there is `rep > 0` such that for every
`x ∈ [lo, hi]` the input share `rep·x/(C + rep·x)` is at least `1 - γ/6` and the proof share
`C/(C + rep·x)` is at least `γ/12`. The two requirements say `rep·x ∈ [C(6/γ - 1), C(12/γ - 1)]`,
a range of ratio greater than `2`; the proof takes `rep = ⌈6C/(γ·lo)⌉`. (`exists_rep_baseShares` is
the case of a single size.) -/
theorem exists_rep_shares_of_slotBounds {C : ℕ} (hC : 0 < C) {lo hi γ : ℝ}
    (hlo : 0 < lo) (hratio : hi ≤ 3 / 2 * lo) (hhiC : hi ≤ (C : ℝ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ rep : ℕ, 0 < rep ∧ ∀ x : ℝ, lo ≤ x → x ≤ hi →
      1 - γ / 6 ≤ ((rep : ℝ) * x) / ((C : ℝ) + (rep : ℝ) * x) ∧
      γ / 12 ≤ (C : ℝ) / ((C : ℝ) + (rep : ℝ) * x) := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  set a : ℝ := 6 * (C : ℝ) / (γ * lo) with ha
  have hapos : 0 < a := by rw [ha]; positivity
  refine ⟨⌈a⌉₊, Nat.ceil_pos.mpr hapos, ?_⟩
  intro x hxlo hxhi
  have hxpos : 0 < x := lt_of_lt_of_le hlo hxlo
  have hrepr : (0 : ℝ) ≤ ((⌈a⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden : (0 : ℝ) < (C : ℝ) + ((⌈a⌉₊ : ℕ) : ℝ) * x := by positivity
  -- lower bound on `rep · x`
  have hlow : 6 * (C : ℝ) / γ ≤ ((⌈a⌉₊ : ℕ) : ℝ) * x := by
    have h1 : a * lo ≤ ((⌈a⌉₊ : ℕ) : ℝ) * lo :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil a) hlo.le
    have h2 : ((⌈a⌉₊ : ℕ) : ℝ) * lo ≤ ((⌈a⌉₊ : ℕ) : ℝ) * x :=
      mul_le_mul_of_nonneg_left hxlo hrepr
    have h3 : a * lo = 6 * (C : ℝ) / γ := by
      rw [ha]
      field_simp
    linarith
  -- upper bound on `rep · x`
  have hhigh : ((⌈a⌉₊ : ℕ) : ℝ) * x ≤ 9 * (C : ℝ) / γ + 3 / 2 * lo := by
    have hlt : ((⌈a⌉₊ : ℕ) : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one hapos.le).le
    have h1 : ((⌈a⌉₊ : ℕ) : ℝ) * x ≤ (a + 1) * x :=
      mul_le_mul_of_nonneg_right hlt hxpos.le
    have h2 : (a + 1) * x ≤ (a + 1) * (3 / 2 * lo) := by
      refine mul_le_mul_of_nonneg_left (le_trans hxhi hratio) ?_
      linarith [hapos]
    have h3 : (a + 1) * (3 / 2 * lo) = 9 * (C : ℝ) / γ + 3 / 2 * lo := by
      rw [ha]
      field_simp
      ring
    linarith
  have hloC : lo ≤ (C : ℝ) := le_trans (le_trans hxlo hxhi) hhiC |>.trans le_rfl
  constructor
  · rw [le_div_iff₀ hden]
    have hgC : 6 * (C : ℝ) ≤ γ * (((⌈a⌉₊ : ℕ) : ℝ) * x) := by
      have := mul_le_mul_of_nonneg_left hlow hγ0.le
      rw [mul_div_assoc'] at this
      rw [mul_div_cancel_left₀ _ (ne_of_gt hγ0)] at this
      linarith
    nlinarith [hgC, hCr, hγ0]
  · rw [le_div_iff₀ hden]
    have hgC : γ * (((⌈a⌉₊ : ℕ) : ℝ) * x) ≤ 9 * (C : ℝ) + γ * (3 / 2 * lo) := by
      have := mul_le_mul_of_nonneg_left hhigh hγ0.le
      rw [mul_add, mul_div_assoc'] at this
      rw [mul_div_cancel_left₀ _ (ne_of_gt hγ0)] at this
      linarith
    nlinarith [hgC, hCr, hγ0, hγ1, hloC, hlo]

/-- The §8.3 threshold at general ambient dimension, on all but a `sd/6` fraction of canonical
lines (stated with the dimension-one query set `bundledPhysicalAlgebraicQuerySlot F h`).

Under the Sampling Lemma's parameter condition, the bound `hslotC` on the input-slot size, and the
algebraic side conditions `hcAlg`, `hcArm`, `hδγ`, there is a single `rep > 0` such that the
fraction of canonical lines whose threshold `bundledPhysicalShortBaseRobustThreshold`, evaluated at
that line's input-slot size, falls below Theorem 3.1's expected robustness `(1 - γ/3)² · δ` is at
most `samplingDelta / 6`. The exceptional lines are those in the two Sampling-Lemma deviation
events of `eventProb_proximityInputSlot_natCard_lt_le_of_smallBias` and
`eventProb_proximityInputSlot_natCard_gt_le_of_smallBias`. -/
theorem exists_rep_proximityInputSlot_baseRobustThreshold_ge_expectedRobustness
    [Nonempty Y] {K n h bundleBits : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    {ε samplingDelta δ γ c lambda : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hslotC : (1 + samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ))
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * (8 * ε / 7))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 28))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalShortBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint))
            h bundleBits F ε samplingDelta δ)) ≤ samplingDelta / 6 := by
  classical
  have hC : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F := by
    have := Fintype.card_pos (α := F)
    omega
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set μ : ℝ := (K : ℝ) / (Fintype.card F : ℝ) ^ n with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨rep, hrep, hshares⟩ := exists_rep_shares_of_slotBounds
    (C := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F) hC
    (lo := (1 - samplingDelta / 648) * μ) (hi := (1 + samplingDelta / 648) * μ) (γ := γ)
    (by nlinarith [hμpos, hsampling0, hsampling1])
    (by nlinarith [hμpos, hsampling0, hsampling1])
    hslotC hγ0 hγ1
  refine ⟨rep, hrep, ?_⟩
  refine eventProb_union3_le_of_bounds
    (δA := samplingDelta / 12) (δB := samplingDelta / 12) (δC := 0)
    (A := fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
      (Nat.card (proximityInputSlot direction
        (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ) <
        (1 - samplingDelta / 648) * μ)
    (B := fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
      (1 + samplingDelta / 648) * μ <
        (Nat.card (proximityInputSlot direction
          (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ))
    (C := fun _ => False) ?_ ?_ ?_ ?_ |>.trans (by linarith)
  · -- every line outside the two deviation events clears the threshold
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨hA, hB, -⟩ := hcon
    apply hs
    set Kline : ℕ := Nat.card (proximityInputSlot direction
      (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) with hKline
    obtain ⟨hin, hpf⟩ := hshares (Kline : ℝ) hA hB
    have hcast : ((rep * Kline : ℕ) : ℝ) = (rep : ℝ) * (Kline : ℝ) := by push_cast; ring
    refine bundledPhysicalShortBaseRobustThreshold_ge_expectedRobustness rep Kline h bundleBits F
      hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling ?_ ?_ hfactor hc0 hcAlg hcArm hδγ
    · rw [baseQueryCardDen_eq, hcast]
      exact hin
    · rw [baseQueryCardDen_eq]
      exact hpf
  · exact eventProb_proximityInputSlot_natCard_lt_le_of_smallBias direction hdirY inputPoint hinj
      lambda samplingDelta hsmall hlambda hsampling0 hK hparam
  · exact eventProb_proximityInputSlot_natCard_gt_le_of_smallBias direction hdirY inputPoint hinj
      lambda samplingDelta hsmall hlambda hsampling0 hK hparam
  · simp [eventProb_false]

/-! ### The query set of the general-dimensional verifier

The results above use the dimension-one query set `bundledPhysicalAlgebraicQuerySlot F h` (size
`5|F| + h`, denominator `6|F| + h`). The general-dimensional verifier
`bundledPhysicalGeneralVerifier` reads the larger set `bundledPhysicalGeneralQuerySlot F h` (size
`6|F| + h`, denominator `7|F| + h`), because the Zero-Propagation test needs two lines at `m ≥ 2`.
Its threshold `bundledPhysicalGeneralBaseRobustThreshold` has the Low-Degree term `ε / 2^28` given
by the Low-Degree test analysis of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW), in place of the
dimension-one `8ε`. With the dimension-one denominator the threshold would be larger than what the
general-dimensional verifier achieves, so the final result is restated for this query set.
`exists_rep_shares_of_slotBounds` is stated for an arbitrary proof-side size `C` and is reused. -/

/-- The general-dimensional analogue of `baseQueryCardDen_eq`: the size `7|F| + h + rep·K` of the
whole base local view splits into its proof side and its repeated input part. -/
theorem baseGeneralQueryCardDen_eq (rep K h : ℕ) (F : Type) [Field F] [Fintype F] :
    baseGeneralQueryCardDen rep K h F =
      ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ) +
        (rep : ℝ) * (K : ℝ) := by
  show ((bundledPhysicalGeneralQueryCount F h + Fintype.card F + rep * K : ℕ) : ℝ) = _
  push_cast
  ring

/-- The proof side `bundledPhysicalGeneralQueryCount F h + |F|` of the general-dimensional local
view is positive. -/
theorem bundledPhysicalGeneralQueryCount_add_card_pos (F : Type) [Field F] [Fintype F] (h : ℕ) :
    0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
  have := Fintype.card_pos (α := F)
  omega

/-- The §8.3 threshold for the general-dimensional query set, on all but a `sd/6` fraction of
canonical lines.

This is `exists_rep_proximityInputSlot_baseRobustThreshold_ge_expectedRobustness` with three
changes:

* the threshold is `bundledPhysicalGeneralBaseRobustThreshold`, every share taken against
  `baseGeneralQueryCardDen` (`7|F| + h + rep·K`) rather than `6|F| + h + rep·K`;
* the input-slot bound `hslotC` is against the proof side
  `bundledPhysicalGeneralQueryCount F h + |F| = 7|F| + h`; and
* the algebraic side conditions are `12 ≤ c · spielmanRobustFactor · ((ε/2^28)/8)` and
  `12 ≤ c · spielmanRobustFactor · (1/32)`. The dimension-one constant does not satisfy the first
  (`mainConstructConstant_mul_factor_lt_generalAlgebraicRequirement`);
  `generalMainConstructConstant` does.

The exceptional `sd/6` fraction is again the two Sampling-Lemma deviation events. -/
theorem exists_rep_proximityInputSlot_generalBaseRobustThreshold_ge_expectedRobustness
    [Nonempty Y] {K n h bundleBits : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    {ε samplingDelta δ γ c lambda : ℝ}
    (hh : h ≤ Fintype.card F) (hK : 0 < K)
    (hsmall : finiteFieldSmallBias direction lambda) (hlambda : 0 ≤ lambda)
    (hslotC : (1 + samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n) ≤
      ((bundledPhysicalGeneralQueryCount F h + Fintype.card F : ℕ) : ℝ))
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
    (hsampling : samplingDelta ≤ γ * δ / 2)
    (hfactor : 0 < spielmanRobustFactor bundleBits)
    (hc0 : 0 < c)
    (hcAlg : 12 ≤ c * spielmanRobustFactor bundleBits * ((ε / 2 ^ 28) / 8))
    (hcArm : 12 ≤ c * spielmanRobustFactor bundleBits * (1 / 32))
    (hδγ : δ ≤ γ / c) :
    ∃ rep : ℕ, 0 < rep ∧
      eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdirY) =>
        ¬ ((1 - γ / 3) ^ 2 * δ ≤ bundledPhysicalGeneralBaseRobustThreshold rep
            (Nat.card (proximityInputSlot direction
              (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint))
            h bundleBits F ε samplingDelta δ)) ≤ samplingDelta / 6 := by
  classical
  have hC : 0 < bundledPhysicalGeneralQueryCount F h + Fintype.card F :=
    bundledPhysicalGeneralQueryCount_add_card_pos F h
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set μ : ℝ := (K : ℝ) / (Fintype.card F : ℝ) ^ n with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨rep, hrep, hshares⟩ := exists_rep_shares_of_slotBounds
    (C := bundledPhysicalGeneralQueryCount F h + Fintype.card F) hC
    (lo := (1 - samplingDelta / 648) * μ) (hi := (1 + samplingDelta / 648) * μ) (γ := γ)
    (by nlinarith [hμpos, hsampling0, hsampling1])
    (by nlinarith [hμpos, hsampling0, hsampling1])
    hslotC hγ0 hγ1
  refine ⟨rep, hrep, ?_⟩
  refine eventProb_union3_le_of_bounds
    (δA := samplingDelta / 12) (δB := samplingDelta / 12) (δC := 0)
    (A := fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
      (Nat.card (proximityInputSlot direction
        (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ) <
        (1 - samplingDelta / 648) * μ)
    (B := fun s : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirY) =>
      (1 + samplingDelta / 648) * μ <
        (Nat.card (proximityInputSlot direction
          (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) : ℝ))
    (C := fun _ => False) ?_ ?_ ?_ ?_ |>.trans (by linarith)
  · -- every line outside the two deviation events clears the threshold
    intro s hs
    by_contra hcon
    push Not at hcon
    obtain ⟨hA, hB, -⟩ := hcon
    apply hs
    set Kline : ℕ := Nat.card (proximityInputSlot direction
      (nonzeroDirectionPivot (F := F) direction hdirY) s inputPoint) with hKline
    obtain ⟨hin, hpf⟩ := hshares (Kline : ℝ) hA hB
    have hcast : ((rep * Kline : ℕ) : ℝ) = (rep : ℝ) * (Kline : ℝ) := by push_cast; ring
    refine bundledPhysicalGeneralBaseRobustThreshold_ge_expectedRobustness rep Kline h bundleBits F
      hh hγ0 hγ1 hδ0 hδ1 hε0 hε hsampling0 hsampling ?_ ?_ hfactor hc0 hcAlg hcArm hδγ
    · rw [baseGeneralQueryCardDen_eq, hcast]
      exact hin
    · rw [baseGeneralQueryCardDen_eq]
      exact hpf
  · exact eventProb_proximityInputSlot_natCard_lt_le_of_smallBias direction hdirY inputPoint hinj
      lambda samplingDelta hsmall hlambda hsampling0 hK hparam
  · exact eventProb_proximityInputSlot_natCard_gt_le_of_smallBias direction hdirY inputPoint hinj
      lambda samplingDelta hsmall hlambda hsampling0 hK hparam
  · simp [eventProb_false]

end

end
end PCP.BGHSV04
