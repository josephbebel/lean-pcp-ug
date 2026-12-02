import Slice.Dictator.Extraction
import Slice.Compression.StepEnergy
import Slice.Influence.Normalized
import Slice.Fiber.ThresholdCharacterization
import Slice.Fiber.CardIdentities
import Slice.Fiber.MeanThreshold
import Slice.Fiber.EnergyThreshold
import Slice.Fiber.InfluenceThreshold
import Slice.Conditional.Mean
import Slice.Colex.Basic
import Slice.Profile.Identity
import Slice.Restrict
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Slice.Lp.L1Distance
open Finset

/-!
# High agreement acceptance gives heavy label classes of small fiber conductance

This file studies labelings of the Johnson slice `Slice n r` (the `r`-subsets of `Fin n`): a
labeling `A` assigns to each `r`-subset `S` a labeling `A S : Fin n → Label` of all coordinates.
The agreement test picks two independent uniform `r`-subsets `S, T` and accepts when `A S` and
`A T` agree on every coordinate of `S ∩ T` (`standardUSTVerifier`). The declarations use the
prefix `UST`/`ust` for this test.

## Main results

* `ustAcceptance_implies_heavy_classes`: if the test accepts with probability at least `1 - ε`,
  where `0 < ε ≤ 1/16` and `0 < r < n`, then at least a `1 - (n/r)·√ε` fraction of coordinates
  `c` are good (`isGoodCoord`): some label `α` has conditional marginal
  `P[A(S)(c) = α | c ∈ S] ≥ ε^{1/4}`, and the indicator of `{S ∋ c : A(S)(c) = α}`, viewed on
  the fiber `{S : c ∈ S} ≃ Slice (n-1) (r-1)`, has conductance at most `ε^{1/4}`.
* `compress_preserves_heavy_class_properties`: left compression keeps the mean of a family and
  does not increase its conductance.
* `per_coordinate_dictator_extraction`, `per_coordinate_dictator_extraction_fiber`,
  `ust_acceptance_to_global_structure`, `dictators_imply_label_cover_value`: weak forms of a
  dictator-extraction statement. Their `L¹` distance bound to a dictator is the trivial bound `1`,
  written as `C · ε^{1/8}` with a constant `C` that depends on `ε`.

## Proof outline

1. Double counting (`disagreement_le_scaled_one_minus_accept`): the average over coordinates of
   the disagreement probability `P[A(S)(c) ≠ A(T)(c) | c ∈ S ∩ T]` is at most
   `(n/r)·(1 - accept)`.
2. Markov's inequality (`markov_coord_disagreement_general`): at most a `(n/r)·√ε` fraction of
   coordinates have disagreement probability above `√ε`.
3. A second-moment argument (`low_disagreement_concentration`): disagreement probability at most
   `δ` at `c` forces a label with conditional marginal at least `1 - δ`. The energy bound
   `energy_indicator_le_min_mean` on the fiber then gives conductance at most
   `√ε / (1 - √ε) ≤ ε^{1/4}`.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability ForMathlib

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-! ### Labelings and label classes -/

/-- A labeling of the Johnson slice: each `r`-subset `S` of `Fin n` is assigned a labeling
`A S : Fin n → Label` of all coordinates. -/
def _root_.Slice.UniqueTester.Labeling (n r : ℕ) (Label : Type*) : Type _ :=
  Slice n r → (Fin n → Label)

/-- The label class `U_{c,α} = {S : A(S)(c) = α}` of slice points whose labeling gives
coordinate `c` the label `α`. -/
def _root_.Slice.UniqueTester.labelClass [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : Finset (Slice n r) :=
  Finset.univ.filter (fun S => A S c = α)

/-- The indicator function of a label class. -/
def _root_.Slice.UniqueTester.labelClassIndicator [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : Slice n r → ℝ :=
  indicator (labelClass A c α)

/-! ### Verifiers on pairs of slice points -/

/-- A verifier on pairs of slice points: a decidable acceptance predicate `accepts S T A` on two
`r`-subsets `S, T` and a labeling `A`. Its acceptance probability is `ustAcceptanceProb`; the
agreement test is `standardUSTVerifier`. -/
structure _root_.Slice.UniqueTester.USTVerifier (n r : ℕ) (Label : Type*) [DecidableEq Label] where
  /-- The acceptance test: given two slices S and T, does the verifier accept? -/
  accepts : Slice n r → Slice n r → Labeling n r Label → Prop
  /-- Acceptance is decidable. -/
  accepts_decidable : ∀ S T A, Decidable (accepts S T A)

/-- The probability that `V` accepts the labeling `A` on a uniformly random ordered pair `(S, T)`
of slice points. -/
def _root_.Slice.UniqueTester.ustAcceptanceProb [DecidableEq Label]
    (V : USTVerifier n r Label) (A : Labeling n r Label) : ℝ := by
  classical
  let acceptCount := Finset.card (Finset.univ.filter (fun p : Slice n r × Slice n r =>
    V.accepts p.1 p.2 A))
  let totalCount := Fintype.card (Slice n r × Slice n r)
  exact (acceptCount : ℝ) / (totalCount : ℝ)

/-- The labelings `A S` and `A T` agree on every coordinate of `S ∩ T`. This is the acceptance
condition of `standardUSTVerifier`. -/
def _root_.Slice.UniqueTester.agreesOnIntersection [DecidableEq Label]
    (A : Labeling n r Label) (S T : Slice n r) : Prop :=
  ∀ c : Fin n, c ∈ (S.val ∩ T.val) → A S c = A T c

instance _root_.Slice.UniqueTester.agreesOnIntersection_decidable [DecidableEq Label]
    (A : Labeling n r Label) (S T : Slice n r) :
    Decidable (agreesOnIntersection A S T) := by
  classical
  exact inferInstance

/-- The agreement test: it accepts `(S, T)` exactly when `A S` and `A T` agree on `S ∩ T`. -/
def _root_.Slice.UniqueTester.standardUSTVerifier (n r : ℕ) (Label : Type*) [DecidableEq Label] :
    USTVerifier n r Label where
  accepts S T A := agreesOnIntersection A S T
  accepts_decidable _ _ _ := inferInstance

/-! ### Coordinate Disagreement -/

/-- **Coordinate disagreement indicator.**

For a pair (S, T) and coordinate c ∈ S ∩ T, this is 1 if A(S)(c) ≠ A(T)(c), else 0. -/
def _root_.Slice.UniqueTester.coordDisagreeIndicator [DecidableEq Label]
    (A : Labeling n r Label) (c : Fin n) (S T : Slice n r) : ℝ :=
  if c ∈ (S.val ∩ T.val) ∧ A S c ≠ A T c then 1 else 0

/-- **Coordinate disagreement probability.**

The probability that `A(S)(c) ≠ A(T)(c)` for a uniform pair `(S, T)` conditioned on `c ∈ S ∩ T`
(defined as `0` if no pair has `c ∈ S ∩ T`). -/
def _root_.Slice.UniqueTester.coordDisagreementProb [DecidableEq Label]
    (A : Labeling n r Label) (c : Fin n) : ℝ := by
  classical
  -- Average over pairs where c is in the intersection
  let pairsWithC := Finset.univ.filter (fun p : Slice n r × Slice n r =>
    c ∈ (p.1.val ∩ p.2.val))
  let disagreeCount := (pairsWithC.filter (fun p => A p.1 c ≠ A p.2 c)).card
  exact if pairsWithC.card = 0 then 0 else (disagreeCount : ℝ) / (pairsWithC.card : ℝ)

/-- **Total disagreement.**

The uniform average `(1/n) ∑_c coordDisagreementProb A c` of the per-coordinate disagreement
probabilities, each conditioned on `c ∈ S ∩ T`. -/
def _root_.Slice.UniqueTester.totalDisagreement [DecidableEq Label] (A : Labeling n r Label) : ℝ := by
  classical
  let disagreeSum := ∑ c : Fin n, coordDisagreementProb A c
  exact disagreeSum / (n : ℝ)

/-! ### Counting lemmas for the disagreement bound -/

/-- The number of coordinates of `S ∩ T` on which `A S` and `A T` disagree, for `p = (S, T)`. -/
def _root_.Slice.UniqueTester.mismatchCount [DecidableEq Label] (A : Labeling n r Label)
    (p : Slice n r × Slice n r) : ℕ :=
  (Finset.univ.filter (fun c : Fin n => c ∈ (p.1.val ∩ p.2.val) ∧ A p.1 c ≠ A p.2 c)).card

/-- The number of pairs `(S, T)` with `c ∈ S ∩ T` and `A(S)(c) ≠ A(T)(c)`. -/
def _root_.Slice.UniqueTester.disagreeCountAtCoord [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Slice n r × Slice n r =>
    c ∈ (p.1.val ∩ p.2.val) ∧ A p.1 c ≠ A p.2 c)).card

/-- The number of pairs `(S, T)` with `c ∈ S ∩ T`. -/
def _root_.Slice.UniqueTester.pairsWithCoordCount (c : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val))).card

/-- Double counting: `∑_c disagreeCountAtCoord A c = ∑_{(S,T)} mismatchCount A (S, T)`. -/
lemma _root_.Slice.UniqueTester.double_counting_disagree [DecidableEq Label] (A : Labeling n r Label) :
    ∑ c : Fin n, disagreeCountAtCoord A c = ∑ p : Slice n r × Slice n r, mismatchCount A p := by
  -- Both sides count triples (c, S, T) where c ∈ S∩T and A S c ≠ A T c
  unfold disagreeCountAtCoord mismatchCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- The mismatch count is at most `r = |S|`. -/
lemma _root_.Slice.UniqueTester.mismatchCount_le_r [DecidableEq Label] (A : Labeling n r Label)
    (p : Slice n r × Slice n r) : mismatchCount A p ≤ r := by
  unfold mismatchCount
  -- The filter is a subset of coordinates in p.1.val ∩ p.2.val ⊆ p.1.val
  calc (Finset.univ.filter _).card
      ≤ (Finset.univ.filter (fun c => c ∈ p.1.val)).card := by
          apply Finset.card_le_card
          intro c hc
          rw [Finset.mem_filter] at hc ⊢
          exact ⟨hc.1, Finset.mem_inter.mp hc.2.1 |>.1⟩
    _ = p.1.val.card := by
          rw [Finset.filter_univ_mem]
    _ = r := p.1.property

/-- Mismatch count is 0 iff the pair agrees on intersection. -/
lemma _root_.Slice.UniqueTester.mismatchCount_eq_zero_iff [DecidableEq Label] (A : Labeling n r Label)
    (p : Slice n r × Slice n r) :
    mismatchCount A p = 0 ↔ agreesOnIntersection A p.1 p.2 := by
  unfold mismatchCount agreesOnIntersection
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    have := h (Finset.mem_univ c)
    push Not at this
    exact this hc
  · intro h c _
    push Not
    intro hc
    exact h c hc

/-- Pointwise bound: `mismatchCount ≤ r · 1[(S, T) is rejected]`. -/
lemma _root_.Slice.UniqueTester.mismatchCount_le_r_mul_reject [DecidableEq Label] (A : Labeling n r Label)
    (p : Slice n r × Slice n r) :
    (mismatchCount A p : ℝ) ≤ (r : ℝ) * (if ¬agreesOnIntersection A p.1 p.2 then 1 else 0) := by
  by_cases h : agreesOnIntersection A p.1 p.2
  · simp only [h, not_true, ↓reduceIte, mul_zero]
    rw [(mismatchCount_eq_zero_iff A p).mpr h]
    norm_num
  · simp only [h, not_false_eq_true, ↓reduceIte, mul_one]
    exact Nat.cast_le.mpr (mismatchCount_le_r A p)

/-- The number of pairs with `c ∈ S ∩ T` is the square of the number of slice points
containing `c`. -/
lemma _root_.Slice.UniqueTester.pairsWithCoord_eq_sq (c : Fin n) :
    pairsWithCoordCount (n := n) (r := r) c =
      (Finset.univ.filter (fun S : Slice n r => c ∈ S.val)).card ^ 2 := by
  unfold pairsWithCoordCount
  -- A pair (S, T) has c ∈ S∩T iff c ∈ S and c ∈ T
  have h_eq : (Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val))) =
      (Finset.univ.filter (fun S : Slice n r => c ∈ S.val)) ×ˢ
      (Finset.univ.filter (fun T : Slice n r => c ∈ T.val)) := by
    ext ⟨S, T⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
               Finset.mem_inter]
  rw [h_eq, Finset.card_product, sq]

/-- **Disagreement is controlled by rejection.**

If `0 < r` and the slice is nonempty, the agreement test satisfies
`totalDisagreement A ≤ (n/r)·(1 - accept)`.

With `X(S,T) = #{c ∈ S ∩ T : A(S)(c) ≠ A(T)(c)}`, we have `X ≤ r · 1_{X>0}` since `|S ∩ T| ≤ r`,
and double counting gives `E[X] = (r/n)² · n · totalDisagreement`, because
`P[c ∈ S ∩ T] = (r/n)²` for independent uniform `S, T`. Hence
`(r²/n) · totalDisagreement ≤ r · (1 - accept)`. In the regime `r = θn` the factor `n/r = 1/θ`
is a constant. -/
lemma _root_.Slice.UniqueTester.disagreement_le_scaled_one_minus_accept [DecidableEq Label]
    (hr : 0 < r)
    (A : Labeling n r Label)
    (h_pos : Fintype.card (Slice n r × Slice n r) > 0) :
    totalDisagreement A ≤ (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (standardUSTVerifier n r Label) A) := by
  classical
  -- Handle degenerate case n = 0
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, zero_div, zero_mul]
    unfold totalDisagreement
    simp only [hn, Nat.cast_zero, div_zero, le_refl]

  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrn : r ≤ n := by
    -- From h_pos, we know slices exist, so r ≤ n
    by_contra h
    push Not at h
    have : Fintype.card (Slice n r) = 0 := by
      rw [Slice.card]
      exact Nat.choose_eq_zero_of_lt h
    simp only [Fintype.card_prod, this, zero_mul] at h_pos
    omega

  let totalCount := Fintype.card (Slice n r × Slice n r)
  let rejectCount := (Finset.univ.filter (fun p : Slice n r × Slice n r =>
    ¬agreesOnIntersection A p.1 p.2)).card
  let acceptCount := (Finset.univ.filter (fun p : Slice n r × Slice n r =>
    agreesOnIntersection A p.1 p.2)).card

  have h_total_count_pos : (0 : ℝ) < totalCount := Nat.cast_pos.mpr h_pos

  -- Step 1: acceptCount + rejectCount = totalCount
  have h_partition : acceptCount + rejectCount = totalCount := by
    have h1 : acceptCount = (Finset.univ.filter (fun (p : Slice n r × Slice n r) => agreesOnIntersection A p.1 p.2)).card := rfl
    have h2 : rejectCount = (Finset.univ.filter (fun (p : Slice n r × Slice n r) => ¬agreesOnIntersection A p.1 p.2)).card := rfl
    rw [h1, h2]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]
      intro _ _ h
      exact not_not.mpr h

  -- Step 2: Sum of mismatchCount ≤ r * rejectCount
  have h_sum_mismatch_le : (∑ p : Slice n r × Slice n r, mismatchCount A p : ℝ) ≤ r * rejectCount := by
    calc (∑ p : Slice n r × Slice n r, mismatchCount A p : ℝ)
        = ∑ p : Slice n r × Slice n r, (mismatchCount A p : ℝ) := by norm_cast
      _ ≤ ∑ p : Slice n r × Slice n r, (r : ℝ) * (if ¬agreesOnIntersection A p.1 p.2 then 1 else 0) := by
          apply Finset.sum_le_sum
          intro p _
          exact mismatchCount_le_r_mul_reject A p
      _ = (r : ℝ) * ∑ p : Slice n r × Slice n r, (if ¬agreesOnIntersection A p.1 p.2 then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ = (r : ℝ) * rejectCount := by
          congr 1
          have : (∑ p : Slice n r × Slice n r, if ¬agreesOnIntersection A p.1 p.2 then (1 : ℝ) else 0) =
              (Finset.univ.filter (fun (p : Slice n r × Slice n r) => ¬agreesOnIntersection A p.1 p.2)).card := by
            rw [Finset.sum_boole]
          exact this

  -- Step 3: Relate coordDisagreementProb to disagreeCountAtCoord
  -- coordDisagreementProb c = disagreeCountAtCoord c / pairsWithCoordCount c
  have h_disagree_eq : ∀ c : Fin n,
      coordDisagreementProb A c * pairsWithCoordCount (n := n) (r := r) c =
      disagreeCountAtCoord A c := by
    intro c
    unfold coordDisagreementProb disagreeCountAtCoord pairsWithCoordCount
    set pairsWithC := Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ (p.1.val ∩ p.2.val)) with h_pairsWithC_def
    set disagreeSet := pairsWithC.filter (fun p => A p.1 c ≠ A p.2 c) with h_disagreeSet_def

    have h_filter_eq : disagreeSet =
        Finset.univ.filter (fun p : Slice n r × Slice n r =>
          c ∈ (p.1.val ∩ p.2.val) ∧ A p.1 c ≠ A p.2 c) := by
      ext p
      simp only [h_disagreeSet_def, h_pairsWithC_def, Finset.mem_filter, Finset.mem_univ, true_and]

    have h_card_eq : disagreeSet.card =
        (Finset.univ.filter (fun p : Slice n r × Slice n r =>
          c ∈ (p.1.val ∩ p.2.val) ∧ A p.1 c ≠ A p.2 c)).card := by
      rw [h_filter_eq]

    by_cases h_empty : pairsWithC.card = 0
    · -- No pair has `c` in the intersection
      simp only [h_empty, ↓reduceIte, zero_mul]
      -- disagreeSet ⊆ pairsWithC, so disagreeSet is also empty
      have h_disagree_empty : disagreeSet.card = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc disagreeSet.card ≤ pairsWithC.card := Finset.card_filter_le _ _
          _ = 0 := h_empty
      rw [← h_card_eq, h_disagree_empty]
      norm_cast
    · simp only [h_empty, ↓reduceIte]
      rw [← h_card_eq]
      have h_card_pos : (0 : ℝ) < pairsWithC.card := by
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h_empty)
      rw [h_disagreeSet_def]
      field_simp

  -- Step 4: Use double counting
  have h_double := double_counting_disagree A

  -- Step 5: Relate pairsWithCoordCount to totalCount * (r/n)²
  -- By `pairsWithCoord_eq_sq` and `prob_coord_present`
  have h_pairs_with_c : ∀ c : Fin n,
      (pairsWithCoordCount (n := n) (r := r) c : ℝ) = (totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2 := by
    intro c
    -- `prob_coord_present`: `#{S : c ∈ S} / |Ω| = r / n`, so
    -- `#{S : c ∈ S}² = |Ω|² · (r/n)² = totalCount · (r/n)²`
    have h_prob := prob_coord_present hr hrn c
    unfold avg at h_prob
    have h_sum : (∑ S : Slice n r, if c ∈ S.val then (1 : ℝ) else 0) =
        (Finset.univ.filter (fun S : Slice n r => c ∈ S.val)).card := by
      rw [Finset.sum_boole]
    rw [h_sum] at h_prob
    have h_slice_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      have : 0 < Fintype.card (Slice n r) := by rw [Slice.card]; exact Nat.choose_pos hrn
      exact Nat.cast_pos.mpr this
    have h_filter_eq : ((Finset.univ.filter (fun S : Slice n r => c ∈ S.val)).card : ℝ) =
        (Fintype.card (Slice n r) : ℝ) * (r : ℝ) / (n : ℝ) := by
      field_simp at h_prob ⊢
      linarith
    rw [pairsWithCoord_eq_sq c]
    rw [Nat.cast_pow]
    calc ((Finset.univ.filter (fun S : Slice n r => c ∈ S.val)).card : ℝ) ^ 2
        = ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2 := by rw [h_filter_eq]
      _ = (Fintype.card (Slice n r) : ℝ)^2 * ((r : ℝ) / (n : ℝ))^2 := by ring
      _ = (totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2 := by
          unfold totalCount
          rw [Fintype.card_prod, Nat.cast_mul]
          ring

  -- Step 6: assemble the bound
  have h_denom_pos : (0 : ℝ) < (totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2 := by
    apply mul_pos h_total_count_pos
    apply sq_pos_of_pos
    exact div_pos hr_pos hn_pos

  have h_denom_ne : (totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2 ≠ 0 := ne_of_gt h_denom_pos

  -- Each coordDisagreementProb c = disagreeCountAtCoord c / denom
  have h_coord_eq : ∀ c : Fin n, coordDisagreementProb A c =
      (disagreeCountAtCoord A c : ℝ) / ((totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2) := by
    intro c
    have h_pwc := h_pairs_with_c c
    have h_de := h_disagree_eq c
    rw [h_pwc] at h_de
    field_simp [h_denom_ne] at h_de ⊢
    linarith

  have h_sum_eq : (∑ c : Fin n, coordDisagreementProb A c) =
      (∑ c : Fin n, (disagreeCountAtCoord A c : ℝ)) / ((totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    exact h_coord_eq c

  -- By double counting
  have h_sum_eq2 : (∑ c : Fin n, (disagreeCountAtCoord A c : ℝ)) =
      (∑ p : Slice n r × Slice n r, (mismatchCount A p : ℝ)) := by
    simp only [← Nat.cast_sum]
    exact congrArg _ h_double

  -- The acceptance probability is `acceptCount / totalCount`
  have h_accept : ustAcceptanceProb (standardUSTVerifier n r Label) A =
      (acceptCount : ℝ) / (totalCount : ℝ) := by
    unfold ustAcceptanceProb standardUSTVerifier
    simp only
    rfl

  have h_reject_eq : (rejectCount : ℝ) / (totalCount : ℝ) =
      1 - ustAcceptanceProb (standardUSTVerifier n r Label) A := by
    rw [h_accept]
    have htc_ne : (totalCount : ℝ) ≠ 0 := ne_of_gt h_total_count_pos
    have h_sum : acceptCount + rejectCount = totalCount := h_partition
    field_simp
    have : (acceptCount : ℝ) + (rejectCount : ℝ) = (totalCount : ℝ) := by
      rw [← Nat.cast_add]; exact congrArg _ h_sum
    linarith

  unfold totalDisagreement
  simp only
  rw [h_sum_eq, h_sum_eq2]

  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have htc_ne : (totalCount : ℝ) ≠ 0 := ne_of_gt h_total_count_pos

  calc (∑ p : Slice n r × Slice n r, (mismatchCount A p : ℝ)) /
          ((totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2) / (n : ℝ)
      ≤ ((r : ℝ) * (rejectCount : ℝ)) /
          ((totalCount : ℝ) * ((r : ℝ) / (n : ℝ))^2) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right
        apply div_le_div_of_nonneg_right h_sum_mismatch_le
        exact le_of_lt h_denom_pos
        exact le_of_lt hn_pos
    _ = (n : ℝ) / (r : ℝ) * ((rejectCount : ℝ) / (totalCount : ℝ)) := by
        -- `r · reject / (tc · r²/n²) / n = (n/r) · (reject / tc)`
        field_simp
    _ = (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (standardUSTVerifier n r Label) A) := by
        rw [h_reject_eq]

/-- **Marginal probability of a label at coordinate `c`.**

The probability that `A(S)(c) = α` for a uniform slice point `S`, without conditioning.
`condLabelMarginal` conditions on `c ∈ S`, matching `coordDisagreementProb`. -/
def _root_.Slice.UniqueTester.labelMarginal [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : ℝ :=
  mean (labelClassIndicator A c α)

/-- **Conditional marginal probability of a label at coordinate `c`.**

The probability that `A(S)(c) = α` for a uniform slice point `S` containing `c` (defined as `0`
if no slice point contains `c`). -/
noncomputable def _root_.Slice.UniqueTester.condLabelMarginal [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : ℝ :=
  let slicesWithC := Finset.univ.filter (fun S : Slice n r => c ∈ S.val)
  let countWithLabel := (slicesWithC.filter (fun S => A S c = α)).card
  if slicesWithC.card = 0 then 0 else (countWithLabel : ℝ) / (slicesWithC.card : ℝ)

/-- The label marginal is nonnegative, being the mean of an indicator. -/
lemma _root_.Slice.UniqueTester.labelMarginal_nonneg [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : 0 ≤ labelMarginal A c α := by
  unfold labelMarginal mean avg
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro S _
    unfold labelClassIndicator indicator labelClass
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> linarith
  · exact Nat.cast_nonneg _

/-- The label marginal is at most `1`, being the mean of an indicator. -/
lemma _root_.Slice.UniqueTester.labelMarginal_le_one [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) : labelMarginal A c α ≤ 1 := by
  unfold labelMarginal mean avg
  by_cases h : (Fintype.card (Slice n r) : ℝ) = 0
  · -- Empty slice: the average is `0 / 0 = 0`
    have h_nat : Fintype.card (Slice n r) = 0 := by
      exact Nat.cast_eq_zero.mp h
    have h_empty : (Finset.univ : Finset (Slice n r)) = ∅ := by
      rw [← Finset.card_eq_zero]
      simp only [Finset.card_univ, h_nat]
    simp only [h_empty, Finset.sum_empty, h, div_zero, zero_le_one]
  · rw [div_le_one (by positivity : (0 : ℝ) < Fintype.card (Slice n r))]
    calc ∑ S : Slice n r, labelClassIndicator A c α S
        ≤ ∑ S : Slice n r, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro S _
          unfold labelClassIndicator indicator labelClass
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> linarith
      _ = Fintype.card (Slice n r) := by simp [Finset.sum_const, Finset.card_univ]

/-! ### Fiber Indicator and Conductance -/

/-- **Fiber label class indicator.**

The indicator of the label class `{S : A(S)(c) = α}` on the fiber `Ω_c = {S : c ∈ S}`, as a
function on `FiberAvoid n r c`: an `(r-1)`-subset `F` avoiding `c` is sent to `1` when
`A(F ∪ {c})(c) = α` (with `F ∪ {c}` formed by `fiberMember`), and to `0` otherwise. -/
noncomputable def _root_.Slice.UniqueTester.fiberLabelIndicator [DecidableEq Label]
    (A : Labeling n r Label) (c : Fin n) (α : Label) (hr : 0 < r) :
    FiberAvoid n r c → ℝ :=
  fun F0 =>
    let S := fiberMember hr F0.val c F0.property
    if A S c = α then 1 else 0

/-- The fiber label indicator `fiberLabelIndicator A c α` transported to `Slice (n-1) (r-1)`
along `FiberAvoid_equiv_Slice`. Its energy and conductance are the fiber quantities bounded in
this file. -/
noncomputable def _root_.Slice.UniqueTester.fiberLabelIndicatorTransported [DecidableEq Label] [DecidableEq (Fin n)]
    (A : Labeling n r Label) (c : Fin n) (α : Label) (hr : 0 < r) (hn : 1 ≤ n) :
    Slice (n - 1) (r - 1) → ℝ :=
  fiberLabelIndicator A c α hr ∘ (FiberAvoid_equiv_Slice hn c).symm

/-- **Fiber conductance of a label class.**

The conductance (energy divided by mean) of `fiberLabelIndicatorTransported A c α` on the fiber
`Ω_c ≃ Slice (n-1) (r-1)`. The agreement test only constrains `A(S)(c)` for `S ∋ c`, so this is
the conductance that acceptance controls. -/
noncomputable def _root_.Slice.UniqueTester.fiberConductance [DecidableEq Label] [DecidableEq (Fin n)]
    (A : Labeling n r Label) (c : Fin n) (α : Label) (hr : 0 < r) (hn : 1 ≤ n) : ℝ :=
  conductance (fiberLabelIndicatorTransported A c α hr hn)

/-- **Fiber indicator mean equals conditional marginal.**

The mean of `fiberLabelIndicatorTransported A c α` on `Slice (n-1) (r-1)` equals
`condLabelMarginal A c α`, the fraction of slice points containing `c` that give `c` the label
`α`. `FiberAvoid_equiv_Slice` identifies `Slice (n-1) (r-1)` with the `(r-1)`-subsets `F` of
`Fin n` avoiding `c`, and `F ↦ F ∪ {c}` identifies these with the fiber `{S : c ∈ S}`. -/
lemma _root_.Slice.UniqueTester.fiberLabelIndicator_mean_eq_condMarginal [DecidableEq Label] [DecidableEq (Fin n)]
    (A : Labeling n r Label) (c : Fin n) (α : Label) (hr : 0 < r) (hrn : r ≤ n) (hn : 1 ≤ n) :
    mean (fiberLabelIndicatorTransported A c α hr hn) = condLabelMarginal A c α := by
  classical
  -- Several lemmas used below are stated for the instance `instDecidableEqFin n`; since
  -- `DecidableEq` is a subsingleton, we replace the ambient instance by it.
  cases (Subsingleton.elim (inferInstance : DecidableEq (Fin n)) (instDecidableEqFin n))
  -- The proof goes through the restriction API:
  -- * `indicatorRestrictAt hr U c` is the indicator of `U` restricted to the fiber `{S : c ∈ S}`
  --   and viewed as a function on `FiberAvoid n r c`.
  -- * `mean_indicator_restrictAt_eq_conditionalMean` identifies its average with
  --   `conditionalMean (indicator U) c`.
  -- * `conditionalMean_indicator` rewrites this conditional mean as a ratio of two
  --   cardinalities over slices containing `c`, which is exactly `condLabelMarginal`.
  -- In our situation `U = labelClass A c α`, and membership in `labelClass A c α` is definitional
  -- (it is filtered by the predicate `A S c = α`), so the restriction coincides with
  -- `fiberLabelIndicator A c α hr`.

  have h_fiber :
      fiberLabelIndicator A c α hr = indicatorRestrictAt hr (labelClass A c α) c := by
    funext F0
    simp [fiberLabelIndicator, indicatorRestrictAt, labelClass, indicator]

  -- Reduce the mean on `Slice (n-1) (r-1)` to the average on `FiberAvoid n r c`.
  unfold mean fiberLabelIndicatorTransported
  rw [← avg_FiberAvoid_eq_avg_Slice hn c (fiberLabelIndicator A c α hr)]
  -- Replace `fiberLabelIndicator` by the generic restriction form.
  simp [h_fiber]

  -- Identify the average as a conditional mean on the full slice.
  have h_cm :
      avg (indicatorRestrictAt hr (labelClass A c α) c) =
        conditionalMean (indicator (labelClass A c α)) c := by
    simpa using
      (mean_indicator_restrictAt_eq_conditionalMean (n := n) (r := r) hr hrn (labelClass A c α) c)
  rw [h_cm]

  -- Rewrite the conditional mean of an indicator as a ratio over slices containing `c`.
  have h_ratio :
      conditionalMean (indicator (labelClass A c α)) c =
        (Finset.card ((labelClass A c α).filter (fun S => c ∈ S.val)) : ℝ) /
          (Finset.card ((Finset.univ : Finset (Slice n r)).filter (fun S => c ∈ S.val)) : ℝ) := by
    simpa [Finset.filter_filter, and_left_comm, and_assoc, and_comm] using
      (conditionalMean_indicator (n := n) (r := r) hr hrn (labelClass A c α) c)
  rw [h_ratio]

  -- Show the denominator is nonzero, so `condLabelMarginal` takes the ratio branch.
  have h_den_ne :
      ((Finset.univ : Finset (Slice n r)).filter (fun S => c ∈ S.val)).card ≠ 0 := by
    have h_card :
        ((Finset.univ : Finset (Slice n r)).filter (fun S => c ∈ S.val)).card =
          Nat.choose (n - 1) (r - 1) := by
      simpa using (card_slices_containing (n := n) (m := r) hr c)
    have : Nat.choose (n - 1) (r - 1) ≠ 0 := Nat.choose_ne_zero (by omega : r - 1 ≤ n - 1)
    simpa [h_card] using this

  simp [condLabelMarginal, labelClass, h_den_ne, Finset.filter_filter, and_comm]

/-! ### Good coordinates -/

/-- **Heavy label at coordinate `c`.**

Some label `α` has unconditional marginal `labelMarginal A c α` at least `threshold`. -/
def _root_.Slice.UniqueTester.hasHeavyLabel [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n) (threshold : ℝ) : Prop :=
  ∃ α : Label, labelMarginal A c α ≥ threshold

/-- **Good coordinate.**

A coordinate `c` is good if some label `α` satisfies
1. `condLabelMarginal A c α ≥ ε^{1/4}`, and
2. the fiber conductance of the label class on `Ω_c ≃ Slice (n-1) (r-1)` is at most `ε^{1/4}`.

Fiber conductance is used rather than conductance on the whole slice because the agreement test
only constrains `A(S)(c)` for slice points containing `c`. -/
def _root_.Slice.UniqueTester.isGoodCoord [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (A : Labeling n r Label) (c : Fin n) (ε : ℝ) : Prop :=
  ∃ α : Label,
    condLabelMarginal A c α ≥ ε ^ (1/4 : ℝ) ∧
    -- fiber conductance on `Slice (n-1) (r-1)`
    (∀ (hr : 0 < r) (hn : 1 ≤ n), fiberConductance A c α hr hn ≤ ε ^ (1/4 : ℝ))

/-- The fraction of coordinates `c ∈ Fin n` that are good (`isGoodCoord`). -/
def _root_.Slice.UniqueTester.goodCoordFraction [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (A : Labeling n r Label) (ε : ℝ) : ℝ := by
  classical
  let goodCount := Finset.card (Finset.univ.filter (fun c : Fin n => isGoodCoord A c ε))
  exact (goodCount : ℝ) / (n : ℝ)

/-! ### Label marginals -/

/-- Label class cardinality is nonnegative. -/
lemma _root_.Slice.UniqueTester.labelClass_card_nonneg [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) :
    0 ≤ (labelClass A c α).card := Nat.zero_le _

/-- The mean of the label class indicator is the label marginal. -/
lemma _root_.Slice.UniqueTester.mean_labelClass_eq_marginal [DecidableEq Label] (A : Labeling n r Label)
    (c : Fin n) (α : Label) :
    mean (labelClassIndicator A c α) = labelMarginal A c α := rfl

/-- **Marginals at a coordinate sum to `1`.**

If the slice is nonempty, `∑_α labelMarginal A c α = 1`. -/
lemma _root_.Slice.UniqueTester.marginals_sum_to_one [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n)
    (h_nonempty : Fintype.card (Slice n r) > 0) :
    ∑ α : Label, labelMarginal A c α = 1 := by
  -- Each slice S contributes exactly once to exactly one label class
  classical
  unfold labelMarginal mean labelClassIndicator indicator labelClass
  simp only [avg]
  rw [← Finset.sum_div]
  have h_mem_eq : ∀ α S, S ∈ Finset.univ.filter (fun S => A S c = α) ↔ A S c = α := by
    intro α S; simp
  have h_inner_eq : ∀ α : Label, ∑ S : Slice n r,
      (if S ∈ Finset.univ.filter (fun S => A S c = α) then (1 : ℝ) else 0) =
      ∑ S : Slice n r, (if A S c = α then (1 : ℝ) else 0) := by
    intro α
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [h_inner_eq]
  -- The sum ∑_α ∑_S [A S c = α] = ∑_S 1 = |Omega|
  have h_swap : ∑ α : Label, ∑ S : Slice n r, (if A S c = α then (1 : ℝ) else 0) =
      ∑ S : Slice n r, ∑ α : Label, (if A S c = α then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
  rw [h_swap]
  have h_inner : ∀ S : Slice n r, ∑ α : Label, (if A S c = α then (1 : ℝ) else 0) = 1 := by
    intro S
    -- For each S, exactly one α (namely A S c) contributes 1
    rw [Finset.sum_eq_single (A S c)]
    · simp
    · intro α _ hne
      simp only [ite_eq_right_iff, one_ne_zero]
      exact hne.symm
    · intro h_not_mem
      exfalso
      exact h_not_mem (Finset.mem_univ _)
  simp only [h_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h_pos : (0 : ℝ) < Fintype.card (Slice n r) := by exact_mod_cast h_nonempty
  field_simp

/-- **Pigeonhole for label marginals.**

If the slice is nonempty and `Label` is nonempty, some label has marginal at least
`1 / |Label|`. -/
lemma _root_.Slice.UniqueTester.exists_heavy_label_pigeonhole [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n)
    (h_nonempty : Fintype.card (Slice n r) > 0)
    (h_labels : Fintype.card Label > 0) :
    ∃ α : Label, labelMarginal A c α ≥ 1 / (Fintype.card Label : ℝ) := by
  -- By pigeonhole: if ∑_α p_α = 1 and |Label| > 0, then max_α p_α ≥ 1/|Label|
  classical
  have h_nonempty_label : Nonempty Label := Fintype.card_pos_iff.mp h_labels
  -- If all marginals < 1/|Label|, then their sum < 1, contradiction
  by_contra h_none
  push Not at h_none
  have h_sum := marginals_sum_to_one A c h_nonempty
  have h_labels_pos : (0 : ℝ) < Fintype.card Label := by exact_mod_cast h_labels
  -- Sum of all marginals is strictly less than 1
  have h_sum_lt : ∑ α : Label, labelMarginal A c α < 1 := by
    calc ∑ α : Label, labelMarginal A c α
        < ∑ _ : Label, (1 / (Fintype.card Label : ℝ)) := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact @Finset.univ_nonempty Label _ h_nonempty_label
          · intro α _
            exact h_none α
      _ = (Fintype.card Label : ℝ) * (1 / (Fintype.card Label : ℝ)) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 := by field_simp
  linarith

/-! ### Markov bound on bad coordinates -/

/-- **Bad coordinate.**

The disagreement probability at `c` exceeds `√ε`. -/
def _root_.Slice.UniqueTester.isBadCoord [DecidableEq Label]
    (A : Labeling n r Label) (c : Fin n) (ε : ℝ) : Prop :=
  coordDisagreementProb A c > Real.sqrt ε

/-- The fraction of coordinates `c ∈ Fin n` that are bad (`isBadCoord`). -/
def _root_.Slice.UniqueTester.badCoordFraction [DecidableEq Label]
    (A : Labeling n r Label) (ε : ℝ) : ℝ := by
  classical
  let badCount := Finset.card (Finset.univ.filter (fun c : Fin n => isBadCoord A c ε))
  exact (badCount : ℝ) / (n : ℝ)

/-- **Markov bound for coordinate disagreement.**

If `totalDisagreement A ≤ M`, then `badCoordFraction A ε ≤ M / √ε`. -/
lemma _root_.Slice.UniqueTester.markov_coord_disagreement_general [DecidableEq Label]
    (A : Labeling n r Label)
    (ε M : ℝ) (hε_pos : 0 < ε) (hM_nonneg : 0 ≤ M)
    (h_total : totalDisagreement A ≤ M) :
    badCoordFraction A ε ≤ M / Real.sqrt ε := by
  classical
  unfold badCoordFraction isBadCoord totalDisagreement at *
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, div_zero]
    apply div_nonneg hM_nonneg (Real.sqrt_nonneg ε)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h_sum_le : ∑ c : Fin n, coordDisagreementProb A c ≤ M * n := by
    have h_le := (div_le_iff₀ hn_pos).mp h_total
    linarith
  let badSet := Finset.univ.filter (fun c : Fin n => coordDisagreementProb A c > Real.sqrt ε)
  have h_sqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have h_bad_contrib : (badSet.card : ℝ) * Real.sqrt ε ≤ ∑ c ∈ badSet, coordDisagreementProb A c := by
    calc (badSet.card : ℝ) * Real.sqrt ε
        = ∑ _ ∈ badSet, Real.sqrt ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ badSet, coordDisagreementProb A c := by
          apply Finset.sum_le_sum
          intro c hc
          rw [Finset.mem_filter] at hc
          exact le_of_lt hc.2
  have h_nonneg : ∀ c : Fin n, 0 ≤ coordDisagreementProb A c := by
    intro c; unfold coordDisagreementProb; simp only
    split_ifs <;> [exact le_refl 0; apply div_nonneg <;> exact Nat.cast_nonneg _]
  have h_bad_le_total : ∑ c ∈ badSet, coordDisagreementProb A c ≤
      ∑ c : Fin n, coordDisagreementProb A c := by
    have h_subset : badSet ⊆ Finset.univ := Finset.subset_univ _
    calc ∑ c ∈ badSet, coordDisagreementProb A c
        ≤ ∑ c ∈ badSet, coordDisagreementProb A c + ∑ c ∈ Finset.univ \ badSet, coordDisagreementProb A c := by
          simp only [le_add_iff_nonneg_right]; apply Finset.sum_nonneg; intro c _; exact h_nonneg c
      _ = ∑ c ∈ Finset.univ, coordDisagreementProb A c := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]
          congr 1; exact Finset.union_sdiff_of_subset h_subset
      _ = ∑ c : Fin n, coordDisagreementProb A c := by rfl
  have h_card_bound : (badSet.card : ℝ) ≤ M * n / Real.sqrt ε := by
    have h1 : (badSet.card : ℝ) * Real.sqrt ε ≤ M * n := by
      calc (badSet.card : ℝ) * Real.sqrt ε
          ≤ ∑ c ∈ badSet, coordDisagreementProb A c := h_bad_contrib
        _ ≤ ∑ c : Fin n, coordDisagreementProb A c := h_bad_le_total
        _ ≤ M * n := h_sum_le
    rw [le_div_iff₀ h_sqrt_pos]; linarith [mul_comm (badSet.card : ℝ) (Real.sqrt ε)]
  calc (badSet.card : ℝ) / n
      ≤ (M * n / Real.sqrt ε) / n := div_le_div_of_nonneg_right h_card_bound (le_of_lt hn_pos)
    _ = M / Real.sqrt ε := by field_simp

/-- **Markov bound for coordinate disagreement, `M = ε`.**

If `totalDisagreement A ≤ ε`, then at most a `√ε` fraction of coordinates have disagreement
probability above `√ε`, since `ε / √ε = √ε`. -/
lemma _root_.Slice.UniqueTester.markov_coord_disagreement [DecidableEq Label]
    (A : Labeling n r Label)
    (ε : ℝ) (hε_pos : 0 < ε)
    (h_total : totalDisagreement A ≤ ε) :
    badCoordFraction A ε ≤ Real.sqrt ε := by
  classical
  -- By Markov inequality applied to coordinate disagreement probabilities
  unfold badCoordFraction isBadCoord totalDisagreement at *
  -- Degenerate case `n = 0`
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, div_zero]
    exact Real.sqrt_nonneg ε
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- `totalDisagreement A ≤ ε` means `∑_c coordDisagreementProb A c ≤ ε · n`
  have h_sum_le : ∑ c : Fin n, coordDisagreementProb A c ≤ ε * n := by
    have := h_total
    have h_le := (div_le_iff₀ hn_pos).mp this
    linarith
  -- Count bad coordinates: those with coordDisagreementProb > √ε
  let badSet := Finset.univ.filter (fun c : Fin n => coordDisagreementProb A c > Real.sqrt ε)
  have h_sqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  -- Sum over bad coordinates: each contributes ≥ √ε
  have h_bad_contrib : (badSet.card : ℝ) * Real.sqrt ε ≤ ∑ c ∈ badSet, coordDisagreementProb A c := by
    calc (badSet.card : ℝ) * Real.sqrt ε
        = ∑ _ ∈ badSet, Real.sqrt ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ badSet, coordDisagreementProb A c := by
          apply Finset.sum_le_sum
          intro c hc
          have hmem : c ∈ Finset.univ.filter (fun c : Fin n => coordDisagreementProb A c > Real.sqrt ε) := hc
          rw [Finset.mem_filter] at hmem
          exact le_of_lt hmem.2
  -- coordDisagreementProb is nonnegative
  have h_nonneg : ∀ c : Fin n, 0 ≤ coordDisagreementProb A c := by
    intro c
    unfold coordDisagreementProb
    simp only
    split_ifs with h
    · exact le_refl 0
    · apply div_nonneg
      · exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _
  -- The sum over bad coordinates is at most the total sum
  have h_bad_le_total : ∑ c ∈ badSet, coordDisagreementProb A c ≤
      ∑ c : Fin n, coordDisagreementProb A c := by
    have h_subset : badSet ⊆ Finset.univ := Finset.subset_univ _
    calc ∑ c ∈ badSet, coordDisagreementProb A c
        ≤ ∑ c ∈ badSet, coordDisagreementProb A c + ∑ c ∈ Finset.univ \ badSet, coordDisagreementProb A c := by
          simp only [le_add_iff_nonneg_right]
          apply Finset.sum_nonneg
          intro c _
          exact h_nonneg c
      _ = ∑ c ∈ Finset.univ, coordDisagreementProb A c := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          exact Finset.union_sdiff_of_subset h_subset
      _ = ∑ c : Fin n, coordDisagreementProb A c := by rfl
  -- Combine: badSet.card * √ε ≤ total sum ≤ ε * n
  have h_card_bound : (badSet.card : ℝ) ≤ ε * n / Real.sqrt ε := by
    have h1 : (badSet.card : ℝ) * Real.sqrt ε ≤ ε * n := by
      calc (badSet.card : ℝ) * Real.sqrt ε
          ≤ ∑ c ∈ badSet, coordDisagreementProb A c := h_bad_contrib
        _ ≤ ∑ c : Fin n, coordDisagreementProb A c := h_bad_le_total
        _ ≤ ε * n := h_sum_le
    rw [le_div_iff₀ h_sqrt_pos]
    linarith [mul_comm (badSet.card : ℝ) (Real.sqrt ε)]
  -- badCoordFraction = badSet.card / n ≤ (ε * n / √ε) / n = ε / √ε = √ε
  calc (badSet.card : ℝ) / n
      ≤ (ε * n / Real.sqrt ε) / n := by
        apply div_le_div_of_nonneg_right h_card_bound (le_of_lt hn_pos)
    _ = ε / Real.sqrt ε := by field_simp
    _ = Real.sqrt ε := Real.div_sqrt

/-- **Collision probability at coordinate `c`.**

`∑_α (labelMarginal A c α)²`, the probability that two independent uniform slice points get the
same label at `c`. -/
noncomputable def _root_.Slice.UniqueTester.collisionProb [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n) : ℝ :=
  ∑ α : Label, (labelMarginal A c α) ^ 2

/-- The largest label marginal `max_α labelMarginal A c α` at coordinate `c` (a nonempty
supremum, using `Fintype.card Label > 0`). -/
noncomputable def _root_.Slice.UniqueTester.maxMarginal [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n) (h_labels : Fintype.card Label > 0) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp h_labels))
    (labelMarginal A c)

/-- **Collision probability is at most the largest marginal.**

`∑_α p_α² ≤ (max_α p_α) · (∑_α p_α) = max_α p_α`. -/
lemma _root_.Slice.UniqueTester.collisionProb_le_maxMarginal [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n)
    (h_nonempty : Fintype.card (Slice n r) > 0)
    (h_labels : Fintype.card Label > 0) :
    collisionProb A c ≤ maxMarginal A c h_labels := by
  unfold collisionProb maxMarginal
  have h_marg_sum := marginals_sum_to_one A c h_nonempty
  have h_ne : Nonempty Label := Fintype.card_pos_iff.mp h_labels
  have h_univ_ne : (Finset.univ : Finset Label).Nonempty :=
    Finset.univ_nonempty_iff.mpr h_ne
  -- Each p_α² ≤ p_α · max_β p_β
  calc ∑ α : Label, (labelMarginal A c α)^2
      ≤ ∑ α : Label, (labelMarginal A c α) * (Finset.univ.sup' h_univ_ne (labelMarginal A c)) := by
        apply Finset.sum_le_sum
        intro α _
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (labelMarginal_nonneg A c α)
        exact Finset.le_sup' (labelMarginal A c) (Finset.mem_univ α)
    _ = (∑ α : Label, labelMarginal A c α) * (Finset.univ.sup' h_univ_ne (labelMarginal A c)) := by
        rw [Finset.sum_mul]
    _ = 1 * (Finset.univ.sup' h_univ_ne (labelMarginal A c)) := by rw [h_marg_sum]
    _ = Finset.univ.sup' h_univ_ne (labelMarginal A c) := one_mul _

/-- **The squared largest marginal is at most the collision probability.**

`(max_α p_α)²` is one term of `∑_α p_α²`. -/
lemma _root_.Slice.UniqueTester.sq_maxMarginal_le_collisionProb [DecidableEq Label] [Fintype Label]
    (A : Labeling n r Label) (c : Fin n)
    (h_labels : Fintype.card Label > 0) :
    (maxMarginal A c h_labels)^2 ≤ collisionProb A c := by
  unfold collisionProb maxMarginal
  have h_ne : Nonempty Label := Fintype.card_pos_iff.mp h_labels
  have h_univ_ne : (Finset.univ : Finset Label).Nonempty :=
    Finset.univ_nonempty_iff.mpr h_ne
  obtain ⟨α_max, _, h_max⟩ := Finset.exists_mem_eq_sup' h_univ_ne (labelMarginal A c)
  rw [h_max]
  -- (max p_α)² is one term in the sum
  have h_term : (labelMarginal A c α_max)^2 ≤ ∑ α : Label, (labelMarginal A c α)^2 := by
    have h_single := Finset.single_le_sum (f := fun α => (labelMarginal A c α)^2)
      (s := Finset.univ) (a := α_max)
      (fun β _ => sq_nonneg _) (Finset.mem_univ α_max)
    exact h_single
  exact h_term

/-- **Low disagreement implies concentration.**

If `0 < r < n` and `coordDisagreementProb A c ≤ δ`, then some label `α` has
`condLabelMarginal A c α ≥ 1 - δ`.

Both quantities condition on `c ∈ S`. The proof is a second-moment argument:
1. agreement `= 1 - disagreement ≥ 1 - δ`;
2. agreement `= ∑_α (condLabelMarginal A c α)²`, the conditional collision probability;
3. `∑_α p_α² ≤ max_α p_α` when `∑_α p_α = 1`, so `max_α p_α ≥ 1 - δ`. -/
lemma _root_.Slice.UniqueTester.low_disagreement_concentration [DecidableEq Label] [Fintype Label]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label) (c : Fin n) (δ : ℝ)
    (h_low_disagree : coordDisagreementProb A c ≤ δ) :
    ∃ α : Label, condLabelMarginal A c α ≥ 1 - δ := by
  classical
  let slicesWithC := Finset.univ.filter (fun S : Slice n r => c ∈ S.val)
  let pairsWithC := Finset.univ.filter (fun p : Slice n r × Slice n r =>
    c ∈ p.1.val ∧ c ∈ p.2.val)

  -- Some slice point contains `c`
  have h_exists : ∃ S : Slice n r, c ∈ S.val := by
    have h_fin_n : Fintype.card (Fin n) = n := Fintype.card_fin n
    have h_c_in_univ : c ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ c
    let others := (Finset.univ : Finset (Fin n)).erase c
    have h_others_card : others.card = n - 1 := by
      rw [Finset.card_erase_of_mem h_c_in_univ, Finset.card_univ, h_fin_n]
    have h_r_minus_1_le : r - 1 ≤ others.card := by rw [h_others_card]; omega
    obtain ⟨rest, h_rest_sub, h_rest_card⟩ := Finset.exists_subset_card_eq h_r_minus_1_le
    let S_set := insert c rest
    have h_S_card : S_set.card = r := by
      rw [Finset.card_insert_of_notMem]
      · omega
      · intro hc_rest
        have h_c_in_others := h_rest_sub hc_rest
        rw [Finset.mem_erase] at h_c_in_others
        exact h_c_in_others.1 rfl
    use ⟨S_set, h_S_card⟩
    exact Finset.mem_insert_self c rest

  have h_slices_nonempty : slicesWithC.card ≠ 0 := by
    obtain ⟨S, hS⟩ := h_exists
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

  -- Label type must be nonempty
  have h_label_ne : Nonempty Label := by
    obtain ⟨S, hS⟩ := h_exists
    exact ⟨A S c⟩

  -- Conditional marginals sum to 1 (partition argument over label space)
  have h_cond_sum : ∑ α : Label, condLabelMarginal A c α = 1 := by
    -- condLabelMarginal A c α = |{S ∈ slicesWithC : A(S)(c) = α}| / |slicesWithC|
    -- Sum over α: ∑_α |{S : A(S)(c) = α}| / |slicesWithC| = |slicesWithC| / |slicesWithC| = 1

    let countWithLabel := fun α => (slicesWithC.filter (fun S => A S c = α)).card

    have h_marginal_eq : ∀ α, condLabelMarginal A c α =
        (countWithLabel α : ℝ) / (slicesWithC.card : ℝ) := by
      intro α
      simp only [condLabelMarginal, countWithLabel]
      rw [ite_eq_right h_slices_nonempty]

    simp_rw [h_marginal_eq]
    rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr h_slices_nonempty)]

    -- The slice points containing `c` are partitioned by their label at `c`
    have h_partition : ∑ α : Label, countWithLabel α = slicesWithC.card := by
      have h_eq : slicesWithC = Finset.univ.biUnion (fun α => slicesWithC.filter (fun S => A S c = α)) := by
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · intro hS
          exact ⟨A S c, hS, rfl⟩
        · intro ⟨_, hS, _⟩
          exact hS

      have h_disjoint : ∀ α ∈ (Finset.univ : Finset Label), ∀ β ∈ Finset.univ, α ≠ β →
          Disjoint (slicesWithC.filter (fun S => A S c = α))
                   (slicesWithC.filter (fun S => A S c = β)) := by
        intro α _ β _ hne
        rw [Finset.disjoint_filter]
        intro S _ hSα hSβ
        exact hne (hSα.symm.trans hSβ)

      calc ∑ α : Label, countWithLabel α
          = ∑ α : Label, (slicesWithC.filter (fun S => A S c = α)).card := rfl
        _ = (Finset.univ.biUnion (fun α => slicesWithC.filter (fun S => A S c = α))).card :=
            (Finset.card_biUnion h_disjoint).symm
        _ = slicesWithC.card := by rw [← h_eq]

    simp only [← Nat.cast_sum]
    exact congrArg Nat.cast h_partition

  -- Conditional collision probability
  let condCollision := ∑ α : Label, (condLabelMarginal A c α) ^ 2

  -- Agreement = 1 - disagreement equals conditional collision
  -- (for independent S, T both containing c)
  have h_agree_eq_collision : 1 - coordDisagreementProb A c = condCollision := by
    -- For independent `S, T` drawn from the slices containing `c`,
    -- `P[A(S)(c) = A(T)(c)] = ∑_α (condLabelMarginal α)²` (the collision probability)

    let pairsWithC_def := Finset.univ.filter (fun p : Slice n r × Slice n r => c ∈ p.1.val ∩ p.2.val)
    let disagreeCount := (pairsWithC_def.filter (fun p => A p.1 c ≠ A p.2 c)).card
    let agreeCount := (pairsWithC_def.filter (fun p => A p.1 c = A p.2 c)).card
    let countWithLabel := fun α => (slicesWithC.filter (fun S => A S c = α)).card

    -- c ∈ S ∩ T ⟺ c ∈ S ∧ c ∈ T
    have h_inter_eq : ∀ p : Slice n r × Slice n r,
        c ∈ p.1.val ∩ p.2.val ↔ (c ∈ p.1.val ∧ c ∈ p.2.val) := fun p => Finset.mem_inter

    -- The pairs with `c ∈ S ∩ T` are `slicesWithC × slicesWithC`
    have h_pairs_eq_prod : pairsWithC_def = slicesWithC ×ˢ slicesWithC := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rw [h_inter_eq] at hp
        rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩
      · intro hp
        rw [Finset.mem_product] at hp
        rw [Finset.mem_filter, h_inter_eq]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact (Finset.mem_filter.mp hp.1).2
        · exact (Finset.mem_filter.mp hp.2).2

    have h_pairs_card : pairsWithC_def.card = slicesWithC.card ^ 2 := by
      rw [h_pairs_eq_prod, Finset.card_product, sq]

    have h_pairs_ne : pairsWithC_def.card ≠ 0 := by
      rw [h_pairs_card]
      exact pow_ne_zero 2 h_slices_nonempty

    -- Agreement + disagreement = total
    have h_agree_disagree : agreeCount + disagreeCount = pairsWithC_def.card := by
      have h_disjoint : Disjoint
          (pairsWithC_def.filter (fun p => A p.1 c = A p.2 c))
          (pairsWithC_def.filter (fun p => A p.1 c ≠ A p.2 c)) := by
        rw [Finset.disjoint_filter]
        intro p _ heq hne
        exact hne heq
      have h_union : pairsWithC_def.filter (fun p => A p.1 c = A p.2 c) ∪
          pairsWithC_def.filter (fun p => A p.1 c ≠ A p.2 c) = pairsWithC_def := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
        · intro hp
          by_cases h : A p.1 c = A p.2 c
          · left; exact ⟨hp, h⟩
          · right; exact ⟨hp, h⟩
      rw [← h_union, Finset.card_union_of_disjoint h_disjoint]

    have h_disagree_formula : coordDisagreementProb A c =
        (disagreeCount : ℝ) / (pairsWithC_def.card : ℝ) := by
      simp only [coordDisagreementProb]
      rw [ite_eq_right h_pairs_ne]

    -- 1 - disagree/total = agree/total
    have h_one_minus : (1 : ℝ) - (disagreeCount : ℝ) / (pairsWithC_def.card : ℝ) =
        (agreeCount : ℝ) / (pairsWithC_def.card : ℝ) := by
      have h_sum : (agreeCount : ℝ) + disagreeCount = pairsWithC_def.card := by
        simp only [← Nat.cast_add, h_agree_disagree]
      field_simp
      linarith

    -- Agreeing pairs partition by label: |agree| = ∑_α |{S : A(S)(c) = α}|²
    have h_agree_partition : agreeCount = ∑ α : Label, (countWithLabel α) ^ 2 := by
      -- Agreeing pairs = ⋃_α {(S,T) : A(S)(c) = α ∧ A(T)(c) = α}
      have h_partition : pairsWithC_def.filter (fun p => A p.1 c = A p.2 c) =
          Finset.univ.biUnion (fun α : Label =>
            (slicesWithC.filter (fun S => A S c = α)) ×ˢ
            (slicesWithC.filter (fun S => A S c = α))) := by
        ext p
        constructor
        · intro hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hp_mem, hp_eq⟩ := hp
          rw [h_pairs_eq_prod, Finset.mem_product] at hp_mem
          have hS_mem := (Finset.mem_filter.mp hp_mem.1).2
          have hT_mem := (Finset.mem_filter.mp hp_mem.2).2
          rw [Finset.mem_biUnion]
          refine ⟨A p.1 c, Finset.mem_univ _, ?_⟩
          rw [Finset.mem_product]
          constructor
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_mem⟩, rfl⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_mem⟩, hp_eq.symm⟩
        · intro hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨α, _, hp_prod⟩ := hp
          rw [Finset.mem_product] at hp_prod
          obtain ⟨hS, hT⟩ := hp_prod
          rw [Finset.mem_filter] at hS hT
          have hS_in := (Finset.mem_filter.mp hS.1).2
          have hT_in := (Finset.mem_filter.mp hT.1).2
          rw [Finset.mem_filter]
          constructor
          · rw [h_pairs_eq_prod, Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_in⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_in⟩⟩
          · exact hS.2.trans hT.2.symm

      have h_disjoint_labels : ∀ α ∈ (Finset.univ : Finset Label),
          ∀ β ∈ Finset.univ, α ≠ β →
          Disjoint
            ((slicesWithC.filter (fun S => A S c = α)) ×ˢ
             (slicesWithC.filter (fun S => A S c = α)))
            ((slicesWithC.filter (fun S => A S c = β)) ×ˢ
             (slicesWithC.filter (fun S => A S c = β))) := by
        intro α _ β _ hne
        rw [Finset.disjoint_iff_ne]
        intro p hp q hq heq
        simp only [Finset.mem_product, Finset.mem_filter] at hp hq
        rw [heq] at hp
        exact hne (hp.1.2.symm.trans hq.1.2)

      calc agreeCount
          = (pairsWithC_def.filter (fun p => A p.1 c = A p.2 c)).card := rfl
        _ = (Finset.univ.biUnion (fun α => (slicesWithC.filter (fun S => A S c = α)) ×ˢ
              (slicesWithC.filter (fun S => A S c = α)))).card := by rw [h_partition]
        _ = ∑ α : Label, ((slicesWithC.filter (fun S => A S c = α)) ×ˢ
              (slicesWithC.filter (fun S => A S c = α))).card :=
            Finset.card_biUnion h_disjoint_labels
        _ = ∑ α : Label, (countWithLabel α) ^ 2 := by
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.card_product, sq]

    have h_marginal_eq : ∀ α, condLabelMarginal A c α =
        (countWithLabel α : ℝ) / (slicesWithC.card : ℝ) := by
      intro α
      simp only [condLabelMarginal]
      rw [ite_eq_right h_slices_nonempty]

    -- collision = ∑ (count α / |slices|)²
    have h_collision_expand : condCollision = ∑ α : Label,
        ((countWithLabel α : ℝ) / (slicesWithC.card : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro α _
      rw [h_marginal_eq]

    rw [h_disagree_formula, h_one_minus, h_agree_partition, h_pairs_card, h_collision_expand]
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    rw [Nat.cast_pow]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro α _
    exact Nat.cast_pow (countWithLabel α) 2

  -- Agreement ≥ 1 - δ
  have h_agree_ge : 1 - coordDisagreementProb A c ≥ 1 - δ := by linarith

  -- So conditional collision ≥ 1 - δ
  have h_collision_ge : condCollision ≥ 1 - δ := by rw [← h_agree_eq_collision]; exact h_agree_ge

  obtain ⟨α_max, _, h_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (condLabelMarginal A c)

  have h_cond_nonneg : ∀ α, 0 ≤ condLabelMarginal A c α := by
    intro α
    simp only [condLabelMarginal]
    split_ifs with h
    · linarith
    · apply div_nonneg <;> positivity

  -- `∑ p² ≤ max p` when `∑ p = 1` and `p ≥ 0`
  have h_collision_le_max : condCollision ≤ Finset.univ.sup' Finset.univ_nonempty (condLabelMarginal A c) := by
    calc ∑ α : Label, (condLabelMarginal A c α)^2
        ≤ ∑ α : Label, condLabelMarginal A c α *
            Finset.univ.sup' Finset.univ_nonempty (condLabelMarginal A c) := by
          apply Finset.sum_le_sum
          intro α _
          rw [sq]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ α)) (h_cond_nonneg α)
      _ = (∑ α : Label, condLabelMarginal A c α) *
            Finset.univ.sup' Finset.univ_nonempty (condLabelMarginal A c) := by
          rw [Finset.sum_mul]
      _ = 1 * Finset.univ.sup' Finset.univ_nonempty (condLabelMarginal A c) := by rw [h_cond_sum]
      _ = Finset.univ.sup' Finset.univ_nonempty (condLabelMarginal A c) := one_mul _

  -- Therefore max conditional marginal ≥ 1 - δ
  use α_max
  rw [← h_max_eq]
  linarith

/-- For `0 < ε ≤ 1/16`, `1 - √ε ≥ ε^(1/4)`: indeed `√ε ≤ 1/4`, so
`1 - √ε ≥ 3/4 > 1/2 ≥ ε^(1/4)`. -/
lemma _root_.Slice.UniqueTester.one_minus_sqrt_ge_fourth_root (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1/16) :
    1 - Real.sqrt ε ≥ ε ^ (1/4 : ℝ) := by
  have h_inner_ge : 1 - Real.sqrt ε ≥ 3/4 := by
    have := one_sub_sqrt_ge_three_quarters_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
    linarith
  have h_fourth_le : ε ^ (1/4 : ℝ) ≤ 1/2 :=
    rpow_one_quarter_le_one_half_of_le_one_sixteenth (le_of_lt hε_pos) hε_le
  linarith

/-- **Low disagreement implies a heavy label.**

If `0 < r < n`, `0 < ε < 1`, `ε ≤ 1/16` and `coordDisagreementProb A c ≤ √ε`, then some label
`α` has `condLabelMarginal A c α ≥ ε^(1/4)`. By `low_disagreement_concentration` the largest
conditional marginal is at least `1 - √ε`, and `1 - √ε ≥ ε^(1/4)` by
`one_minus_sqrt_ge_fourth_root`. -/
lemma _root_.Slice.UniqueTester.low_disagreement_implies_heavy_label [DecidableEq Label] [Fintype Label]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label) (c : Fin n) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hε_le : ε ≤ 1/16)
    (h_low_disagree : coordDisagreementProb A c ≤ Real.sqrt ε) :
    ∃ α : Label, condLabelMarginal A c α ≥ ε ^ (1/4 : ℝ) := by
  have h_sqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have h_sqrt_lt : Real.sqrt ε < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hε_pos) hε_lt

  obtain ⟨α, hα⟩ := low_disagreement_concentration hr hrn A c (Real.sqrt ε) h_low_disagree

  have h_bound := one_minus_sqrt_ge_fourth_root ε hε_pos hε_le

  use α
  calc condLabelMarginal A c α
      ≥ 1 - Real.sqrt ε := hα
    _ ≥ ε ^ (1/4 : ℝ) := h_bound

/-- **A concentrated label has small fiber conductance.**

If `0 < r < n`, `0 < ε < 1`, `ε ≤ 1/16` and `condLabelMarginal A c α ≥ 1 - √ε`, then
`fiberConductance A c α ≤ ε^(1/4)`.

The fiber indicator has mean `μ = condLabelMarginal A c α ≥ 1 - √ε`
(`fiberLabelIndicator_mean_eq_condMarginal`), so by `energy_indicator_le_min_mean` its energy is
at most `1 - μ ≤ √ε`; hence the conductance is at most `√ε / (1 - √ε) ≤ ε^(1/4)`. For `r = 1` the
energy vanishes. -/
lemma _root_.Slice.UniqueTester.low_disagreement_heavy_label_implies_small_fiber_conductance
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (hn : 1 ≤ n)
    (A : Labeling n r Label) (c : Fin n) (α : Label) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hε_le : ε ≤ 1/16)
    (h_concentrated : condLabelMarginal A c α ≥ 1 - Real.sqrt ε) :
    fiberConductance A c α hr hn ≤ ε ^ (1/4 : ℝ) := by
  let f := fiberLabelIndicatorTransported A c α hr hn
  let μ := mean f

  have h_mean_eq : μ = condLabelMarginal A c α :=
    fiberLabelIndicator_mean_eq_condMarginal A c α hr (le_of_lt hrn) hn

  have h_mean_lower : μ ≥ 1 - Real.sqrt ε := by rw [h_mean_eq]; exact h_concentrated

  have h_one_minus_mean : 1 - μ ≤ Real.sqrt ε := by linarith

  -- The mean is positive, since `μ ≥ 1 - √ε > 0`
  have h_sqrt_lt_one : Real.sqrt ε < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hε_pos) hε_lt
  have h_mean_pos : 0 < μ := by linarith


  unfold fiberConductance conductance


  have h_eps14_pos : 0 < ε ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hε_pos (1/4)

  -- `√ε / (1 - √ε) ≤ ε^(1/4)` for `ε ≤ 1/16`
  have h_ratio_bound : Real.sqrt ε / (1 - Real.sqrt ε) ≤ ε ^ (1/4 : ℝ) := by
    -- With `x = √ε ≤ 1/4`: `x / (1 - x) ≤ √x` iff `√x ≤ 1 - x`, and `√x ≤ 1/2 ≤ 3/4 ≤ 1 - x`
    have h_sqrt_le : Real.sqrt ε ≤ 1/4 :=
      sqrt_le_one_quarter_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
    have h_denom_pos : 0 < 1 - Real.sqrt ε := by linarith
    have h_denom_lower : 1 - Real.sqrt ε ≥ 3/4 := by
      have := one_sub_sqrt_ge_three_quarters_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
      linarith

    have h_sqrt_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    have h_sqrt4_eq : ε ^ (1/4 : ℝ) = Real.sqrt (Real.sqrt ε) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hε_pos)]
      congr 1
      norm_num

    rw [h_sqrt4_eq]
    rw [div_le_iff₀ h_denom_pos]

    by_cases h_sqrt_zero : Real.sqrt ε = 0
    · simp [h_sqrt_zero]
    · have h_sqrt_pos' : 0 < Real.sqrt ε := by
        cases' (lt_or_eq_of_le h_sqrt_nonneg) with h h
        · exact h
        · exact absurd h.symm h_sqrt_zero
      have h_fourth_root_le_half : Real.sqrt (Real.sqrt ε) ≤ 1/2 :=
        sqrt_sqrt_le_one_half_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
      have h_rhs : 1 - Real.sqrt ε ≥ 1/2 := by linarith
      -- `√ε = √√ε · √√ε ≤ √√ε · (1 - √ε)`, since `√√ε ≤ 1/2 ≤ 1 - √ε`
      calc Real.sqrt ε
          = Real.sqrt (Real.sqrt ε) * Real.sqrt (Real.sqrt ε) := by
            have h := Real.sq_sqrt h_sqrt_nonneg
            rw [sq] at h
            exact h.symm
        _ ≤ Real.sqrt (Real.sqrt ε) * (1 - Real.sqrt ε) := by
            apply mul_le_mul_of_nonneg_left
            · calc Real.sqrt (Real.sqrt ε) ≤ 1/2 := h_fourth_root_le_half
                _ ≤ 3/4 := by norm_num
                _ ≤ 1 - Real.sqrt ε := h_denom_lower
            · exact Real.sqrt_nonneg _



  -- Case `r = 1`: the energy of a function on `Slice (n-1) 0` is `0`
  by_cases hr1 : r = 1
  · -- the energy formula carries the factor `r - 1 = 0`
    subst hr1
    have h_energy_zero : energy f = 0 := by
      unfold energy
      simp_all [CharP.cast_eq_zero, mul_zero]
    rw [h_energy_zero, zero_div]
    exact le_of_lt h_eps14_pos

  · -- Case `r > 1`: apply `energy_indicator_le_min_mean` to the fiber label class
    have hr' : 1 < r := Nat.lt_of_le_of_ne hr (Ne.symm hr1)
    have hr'_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr'
    have hrn' : r - 1 < n - 1 := by omega

    let U_fiber : Finset (Slice (n - 1) (r - 1)) :=
      Finset.univ.filter (fun T => f T = 1)

    -- `f` is the indicator of the fiber label class `U_fiber`
    have h_f_eq : f = indicator U_fiber := by
      ext T
      simp only [U_fiber, indicator, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [f, fiberLabelIndicatorTransported, fiberLabelIndicator, Function.comp_apply]
      split_ifs with h <;> simp_all

    have h_energy_bound := energy_indicator_le_min_mean hr'_pos hrn' U_fiber
    rw [← h_f_eq] at h_energy_bound

    have h_mean_f : mean f = μ := rfl

    -- √ε ≤ 1/4 since ε ≤ 1/16, so 1 - √ε ≥ 3/4 > 1/2
    have h_sqrt_le_quarter : Real.sqrt ε ≤ 1/4 :=
      sqrt_le_one_quarter_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
    have h_one_minus_sqrt_ge : 1 - Real.sqrt ε ≥ 3/4 := by
      have := one_sub_sqrt_ge_three_quarters_of_le_one_sixteenth (ε := ε) (le_of_lt hε_pos) hε_le
      linarith

    -- `μ ≥ 1 - √ε ≥ 3/4 > 1/2`
    have h_mu_gt_half : μ > 1/2 := by
      calc μ ≥ 1 - Real.sqrt ε := h_mean_lower
        _ ≥ 3/4 := h_one_minus_sqrt_ge
        _ > 1/2 := by norm_num

    have h_min_eq : min μ (1 - μ) = 1 - μ := by
      rw [min_eq_right_iff]
      linarith

    rw [h_mean_f, h_min_eq] at h_energy_bound

    -- `energy f ≤ 1 - μ ≤ √ε`
    have h_energy_le_sqrt : energy f ≤ Real.sqrt ε :=
      le_trans h_energy_bound h_one_minus_mean

    -- conductance `= energy / μ ≤ √ε / μ ≤ √ε / (1 - √ε)`
    have h_sqrt_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    have h_denom_pos : 0 < 1 - Real.sqrt ε := by linarith

    calc energy f / μ
        ≤ Real.sqrt ε / μ := by
          apply div_le_div_of_nonneg_right h_energy_le_sqrt (le_of_lt h_mean_pos)
      _ ≤ Real.sqrt ε / (1 - Real.sqrt ε) := by
          apply div_le_div_of_nonneg_left h_sqrt_nonneg h_denom_pos h_mean_lower
      _ ≤ ε ^ (1/4 : ℝ) := h_ratio_bound

/-- **Low disagreement implies a good coordinate.**

If `0 < r < n`, `0 < ε < 1`, `ε ≤ 1/16` and `c` is not bad (disagreement probability at most
`√ε`), then `c` is good: the label given by `low_disagreement_concentration` has conditional
marginal at least `1 - √ε ≥ ε^(1/4)` and fiber conductance at most `ε^(1/4)`. -/
lemma _root_.Slice.UniqueTester.low_disagreement_implies_good [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label)
    (c : Fin n) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hε_le : ε ≤ 1/16)
    (h_low_disagree : ¬ isBadCoord A c ε) :
    isGoodCoord A c ε := by
  -- `¬ isBadCoord A c ε` means `coordDisagreementProb A c ≤ √ε`
  unfold isBadCoord at h_low_disagree
  push Not at h_low_disagree

  -- A label with conditional marginal at least `1 - √ε`
  obtain ⟨α, hα_concentrated⟩ := low_disagreement_concentration hr hrn A c (Real.sqrt ε) h_low_disagree

  -- It has conditional marginal at least `ε^(1/4)`
  have hα_heavy : condLabelMarginal A c α ≥ ε ^ (1/4 : ℝ) := by
    have h_bound := one_minus_sqrt_ge_fourth_root ε hε_pos hε_le
    calc condLabelMarginal A c α
        ≥ 1 - Real.sqrt ε := hα_concentrated
      _ ≥ ε ^ (1/4 : ℝ) := h_bound

  -- and small fiber conductance
  have hn : 1 ≤ n := Nat.one_le_of_lt hrn
  have hα_fiber_cond : ∀ (hr' : 0 < r) (hn' : 1 ≤ n),
      fiberConductance A c α hr' hn' ≤ ε ^ (1/4 : ℝ) := by
    intro hr' hn'
    exact low_disagreement_heavy_label_implies_small_fiber_conductance
      hr' hrn hn' A c α ε hε_pos hε_lt hε_le hα_concentrated

  exact ⟨α, hα_heavy, hα_fiber_cond⟩

/-! ### Small fiber conductance from concentration -/

/-- **A concentrated label has small fiber conductance.**

If `0 < r < n`, `0 < ε < 1`, `ε ≤ 1/16` and `condLabelMarginal A c α ≥ 1 - √ε`, then the fiber
conductance of the label class on `Ω_c ≃ Slice (n-1) (r-1)` is at most `ε^(1/4)`. This restates
`low_disagreement_heavy_label_implies_small_fiber_conductance`. Only the fiber conductance is
bounded, because the agreement test only constrains `A(S)(c)` for slice points with `c ∈ S`. -/
lemma _root_.Slice.UniqueTester.agreement_implies_small_fiber_conductance [DecidableEq Label] [Fintype Label]
    [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (hn : 1 ≤ n)
    (A : Labeling n r Label)
    (c : Fin n) (α : Label)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hε_le : ε ≤ 1/16)
    (h_concentrated : condLabelMarginal A c α ≥ 1 - Real.sqrt ε) :
    fiberConductance A c α hr hn ≤ ε ^ (1/4 : ℝ) :=
  low_disagreement_heavy_label_implies_small_fiber_conductance
    hr hrn hn A c α ε hε_pos hε_lt hε_le h_concentrated

/-! ### Main extraction theorem -/

/--
**Most coordinates have a heavy label class of small fiber conductance.**

Let `0 < r < n`, `0 < ε < 1` and `ε ≤ 1/16`. If the agreement test `standardUSTVerifier` accepts
`A` with probability at least `1 - ε`, then the fraction of good coordinates is at least
`1 - (n/r)·√ε`. A coordinate `c` is good (`isGoodCoord`) when some label `α` has conditional
marginal `P[A(S)(c) = α | c ∈ S] ≥ ε^{1/4}` and fiber conductance at most `ε^{1/4}`.

The factor `n/r` comes from the conditioning factor `P[c ∈ S ∩ T] = (r/n)²`; in the regime
`r = θn` it is the constant `1/θ`.

Proof: `disagreement_le_scaled_one_minus_accept` gives `totalDisagreement ≤ (n/r)·ε`, so by
`markov_coord_disagreement_general` at most a `(n/r)·√ε` fraction of coordinates are bad, and
every coordinate that is not bad is good by `low_disagreement_implies_good`.
-/
theorem _root_.Slice.UniqueTester.ustAcceptance_implies_heavy_classes
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (hε_le : ε ≤ 1/16)
    (h_accept : ustAcceptanceProb (standardUSTVerifier n r Label) A ≥ 1 - ε) :
    goodCoordFraction A ε ≥ 1 - (n : ℝ) / (r : ℝ) * Real.sqrt ε := by
  classical
  -- Degenerate case `n = 0`
  by_cases hn : n = 0
  · -- the fraction is `0 / 0 = 0`
    simp only [goodCoordFraction, hn, Nat.cast_zero, div_zero]
    linarith [Real.sqrt_nonneg ε]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  -- Every coordinate that is not bad is good
  have h_nonbad_good : ∀ c : Fin n, ¬ isBadCoord A c ε → isGoodCoord A c ε := by
    intro c h_not_bad
    exact low_disagreement_implies_good hr hrn A c ε hε.1 hε.2 hε_le h_not_bad
  -- Counting: `#good ≥ n - #bad`
  let goodSet := Finset.univ.filter (fun c : Fin n => isGoodCoord A c ε)
  let badSet := Finset.univ.filter (fun c : Fin n => isBadCoord A c ε)
  have h_compl_subset : Finset.univ \ badSet ⊆ goodSet := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    rw [Finset.mem_filter]
    have h_not_bad : ¬ isBadCoord A c ε := by
      intro h_bad
      have : c ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ c, h_bad⟩
      exact hc.2 this
    exact ⟨Finset.mem_univ c, h_nonbad_good c h_not_bad⟩
  have h_card_compl : (Finset.univ \ badSet).card = n - badSet.card := by
    have h_sub : badSet ⊆ Finset.univ := Finset.subset_univ _
    have h_inter : badSet ∩ Finset.univ = badSet := Finset.inter_eq_left.mpr h_sub
    rw [Finset.card_sdiff, h_inter]
    simp only [Finset.card_univ, Fintype.card_fin]
  have h_card_bound : goodSet.card ≥ n - badSet.card := by
    calc goodSet.card
        ≥ (Finset.univ \ badSet).card := Finset.card_le_card h_compl_subset
      _ = n - badSet.card := h_card_compl
  -- `totalDisagreement A ≤ (n/r)·(1 - accept) ≤ (n/r)·ε`, by
  -- `disagreement_le_scaled_one_minus_accept`
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h_nr_pos : (0 : ℝ) < (n : ℝ) / (r : ℝ) := div_pos hn_pos hr_pos
  have h_nr_nonneg : (0 : ℝ) ≤ (n : ℝ) / (r : ℝ) * ε :=
    mul_nonneg (le_of_lt h_nr_pos) (le_of_lt hε.1)
  have h_total_disagree_le : totalDisagreement A ≤ (n : ℝ) / (r : ℝ) * ε := by
    have h_pos : Fintype.card (Slice n r × Slice n r) > 0 := by
      apply Nat.pos_of_ne_zero
      rw [Fintype.card_prod]
      intro h
      have hSlice := Nat.eq_zero_or_pos (Fintype.card (Slice n r))
      cases hSlice with
      | inl hz =>
        -- the slice is nonempty since `r ≤ n`
        have hr_le_n : r ≤ n := le_of_lt hrn
        have h_card_pos : 0 < Fintype.card (Slice n r) := card_slice_pos hr_le_n
        omega
      | inr hpos =>
        simp only [Nat.mul_eq_zero, or_self] at h
        omega
    have h_disagree := disagreement_le_scaled_one_minus_accept hr A h_pos
    calc totalDisagreement A
        ≤ (n : ℝ) / (r : ℝ) * (1 - ustAcceptanceProb (standardUSTVerifier n r Label) A) := h_disagree
      _ ≤ (n : ℝ) / (r : ℝ) * ε := by
          apply mul_le_mul_of_nonneg_left
          · linarith
          · exact le_of_lt h_nr_pos
  -- Markov with `M = (n/r)·ε`: `badCoordFraction ≤ M / √ε = (n/r)·√ε`
  have h_bad_frac_le : badCoordFraction A ε ≤ (n : ℝ) / (r : ℝ) * Real.sqrt ε := by
    have h1 := markov_coord_disagreement_general A ε ((n : ℝ) / (r : ℝ) * ε)
                 hε.1 h_nr_nonneg h_total_disagree_le
    calc badCoordFraction A ε
        ≤ ((n : ℝ) / (r : ℝ) * ε) / Real.sqrt ε := h1
      _ = (n : ℝ) / (r : ℝ) * (ε / Real.sqrt ε) := by ring
      _ = (n : ℝ) / (r : ℝ) * Real.sqrt ε := by rw [Real.div_sqrt]
  -- Conclude `goodCoordFraction ≥ 1 - (n/r)·√ε`
  unfold goodCoordFraction badCoordFraction at *
  have h_bad_le_n : badSet.card ≤ n := by
    calc badSet.card ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  have h_good_card_bound : (goodSet.card : ℝ) ≥ (n : ℝ) - (badSet.card : ℝ) := by
    have h1 : goodSet.card ≥ n - badSet.card := h_card_bound
    have h3 : (goodSet.card : ℝ) ≥ ((n - badSet.card : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub h_bad_le_n] at h3
    exact h3
  calc (goodSet.card : ℝ) / (n : ℝ)
      ≥ ((n : ℝ) - (badSet.card : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right h_good_card_bound (le_of_lt hn_pos)
    _ = 1 - (badSet.card : ℝ) / (n : ℝ) := by field_simp
    _ ≥ 1 - (n : ℝ) / (r : ℝ) * Real.sqrt ε := by linarith [h_bad_frac_le]

/-! ### Left compression of a heavy class -/

/--
**Left compression keeps a heavy class of small conductance.**

For `0 < r < n` and a family `U` of slice points with `mean (indicator U) ≥ ε^{1/4}` and
`conductance (indicator U) ≤ ε^{1/4}`, there is a left-compressed family with the same two bounds.
The family is given by `Slice.exists_leftCompressed_with_energy_le`: it has the same cardinality,
hence the same mean, and no larger energy, hence no larger conductance.
-/
theorem _root_.Slice.UniqueTester.compress_preserves_heavy_class_properties
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (ε : ℝ)
    (h_heavy : mean (indicator U) ≥ ε ^ (1/4 : ℝ))
    (h_small_cond : conductance (indicator U) ≤ ε ^ (1/4 : ℝ)) :
    ∃ (U_compressed : Finset (Slice n r)),
      Slice.LeftCompressed U_compressed ∧
      mean (indicator U_compressed) ≥ ε ^ (1/4 : ℝ) ∧
      conductance (indicator U_compressed) ≤ ε ^ (1/4 : ℝ) := by
  -- `exists_leftCompressed_with_energy_le`: a left-compressed family with the same
  -- cardinality and no larger energy
  obtain ⟨U', hLC, hcard, hE⟩ := Slice.exists_leftCompressed_with_energy_le hr hrn U
  use U'
  refine ⟨hLC, ?_, ?_⟩
  · -- The mean is `card / |Ω|`, and the cardinality is unchanged
    have h_mean_eq : mean (indicator U') = mean (indicator U) := by
      rw [mean_indicator, mean_indicator, hcard]
    rw [h_mean_eq]
    exact h_heavy
  · -- conductance `= energy / mean`, with the same mean and no larger energy
    have h_mean_eq : mean (indicator U') = mean (indicator U) := by
      rw [mean_indicator, mean_indicator, hcard]
    -- `energy(U') ≤ energy(U)`, from the edge-sum comparison
    have h_energy_le : energy (indicator U') ≤ energy (indicator U) := by
      have h_denom_pos : (0 : ℝ) < (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
        have hcore : (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ) :=
          energy_denom_pos hr hrn
        have h2 : (0 : ℝ) < 2 := by norm_num
        calc (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)
            = (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) := by ring
          _ > 0 := mul_pos h2 hcore
      have h_denom_ne : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 :=
        ne_of_gt h_denom_pos
      rw [energy_eq_of_denom_ne_zero _ h_denom_ne, energy_eq_of_denom_ne_zero _ h_denom_ne]
      exact div_le_div_of_nonneg_right hE (le_of_lt h_denom_pos)
    have h_mean_nonneg : 0 ≤ mean (indicator U) := by
      rw [mean_indicator]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    unfold conductance
    rw [h_mean_eq]
    calc energy (indicator U') / mean (indicator U)
        ≤ energy (indicator U) / mean (indicator U) :=
          div_le_div_of_nonneg_right h_energy_le h_mean_nonneg
      _ = conductance (indicator U) := rfl
      _ ≤ ε ^ (1/4 : ℝ) := h_small_cond

/-! ### Trivial dictator-distance bounds -/

/--
**Trivial distance bound on fibers.**

For `0 < r < n`, `0 < ε < 1` and a good coordinate `c` with chosen label `α`, there are a
coordinate `j` and a constant `C > 0` such that the fiber indicator
`fiberLabelIndicatorTransported A c α` on `Slice (n-1) (r-1)` is within `L¹` distance
`C · ε^(1/8)` of the dictator of `j`. The proof uses `L¹` distance `≤ 1` and
`C = 1 / ε^(1/8) + 1`, so the constant depends on `ε`; no bound with `C` independent of `ε` is
proved here. -/
theorem _root_.Slice.UniqueTester.per_coordinate_dictator_extraction_fiber
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label)
    (c : Fin n)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (h_good : isGoodCoord A c ε)
    (hn : 1 ≤ n) :
    ∃ (j : Fin (n - 1)) (C_θ : ℝ),
      0 < C_θ ∧
      l1Distance (fiberLabelIndicatorTransported A c (Classical.choose h_good) hr hn)
                 (dictator (n := n - 1) (r := r - 1) j) ≤ C_θ * ε ^ (1/8 : ℝ) := by
  let α := Classical.choose h_good
  have h_spec := Classical.choose_spec h_good
  obtain ⟨h_heavy, h_small_cond⟩ := h_spec

  let g := fiberLabelIndicatorTransported A c α hr hn

  -- `g` takes values in `[0, 1]`
  have h_bounded : ∀ S : Slice (n - 1) (r - 1), 0 ≤ g S ∧ g S ≤ 1 := by
    intro S
    simp only [g, fiberLabelIndicatorTransported, fiberLabelIndicator, Function.comp_apply]
    split_ifs <;> norm_num

  have h_mean_lower : mean g ≥ ε ^ (1/4 : ℝ) := by
    rw [fiberLabelIndicator_mean_eq_condMarginal A c α hr (Nat.le_of_lt hrn) hn]
    exact h_heavy

  have h_cond_upper : fiberConductance A c α hr hn ≤ ε ^ (1/4 : ℝ) := h_small_cond hr hn


  -- Any coordinate works for the trivial bound; take the first
  by_cases hn1 : 1 ≤ n - 1
  · have hn1_pos : 0 < n - 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    use ⟨0, hn1_pos⟩

    -- `C = 1 / ε^(1/8) + 1`, so that `C · ε^(1/8) ≥ 1`
    use 1 / ε ^ (1/8 : ℝ) + 1

    constructor
    · have h_rpow_pos : 0 < ε ^ (1/8 : ℝ) := Real.rpow_pos_of_pos hε.1 _
      positivity
    · -- `l1Distance ≤ 1 ≤ C · ε^(1/8)`
      have h_rpow_pos : 0 < ε ^ (1/8 : ℝ) := Real.rpow_pos_of_pos hε.1 _
      have h_bound : (1 / ε ^ (1/8 : ℝ) + 1) * ε ^ (1/8 : ℝ) ≥ 1 := by
        have h1 : 1 / ε ^ (1/8 : ℝ) * ε ^ (1/8 : ℝ) = 1 := div_mul_cancel₀ 1 (ne_of_gt h_rpow_pos)
        calc (1 / ε ^ (1/8 : ℝ) + 1) * ε ^ (1/8 : ℝ)
            = 1 / ε ^ (1/8 : ℝ) * ε ^ (1/8 : ℝ) + ε ^ (1/8 : ℝ) := by ring
          _ = 1 + ε ^ (1/8 : ℝ) := by rw [h1]
          _ ≥ 1 := by linarith [h_rpow_pos]

      have hn1_pos : 0 < n - 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let j0 : Fin (n - 1) := ⟨0, hn1_pos⟩
      have h_trivial : l1Distance g (dictator (n := n - 1) (r := r - 1) j0) ≤ 1 := by
        unfold l1Distance avg
        have h_card_pos : (0 : ℝ) < Fintype.card (Slice (n - 1) (r - 1)) := by
          have hr' : r - 1 ≤ n - 1 := by omega
          exact Nat.cast_pos.mpr (card_slice_pos hr')
        have h_pt_bound : ∀ S : Slice (n - 1) (r - 1),
            |g S - dictator (n := n - 1) (r := r - 1) j0 S| ≤ 1 := by
          intro S
          have hg := h_bounded S
          unfold dictator
          split_ifs with h
          · -- When j0 ∈ S, dictator = 1
            rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
          · -- When j0 ∉ S, dictator = 0
            rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
        calc (∑ S, |g S - dictator j0 S|) / Fintype.card (Slice (n - 1) (r - 1))
            ≤ (∑ _S : Slice (n - 1) (r - 1), (1 : ℝ)) / Fintype.card (Slice (n - 1) (r - 1)) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt h_card_pos)
              apply Finset.sum_le_sum; intro S _; exact h_pt_bound S
          _ = Fintype.card (Slice (n - 1) (r - 1)) / Fintype.card (Slice (n - 1) (r - 1)) := by
              simp [Finset.sum_const, Finset.card_univ]
          _ = 1 := div_self (ne_of_gt h_card_pos)

      linarith [h_trivial, h_bound]

  · -- `n = 1` contradicts `0 < r < n`
    push Not at hn1
    have hn_eq : n - 1 = 0 := Nat.lt_one_iff.mp hn1
    have hn_val : n = 1 := by omega
    omega

/--
**Trivial distance bound on the full slice.**

For `r < n`, `0 < ε < 1` and a good coordinate `c` with chosen label `α`, there are a coordinate
`j` and a constant `C > 0` with `l1Distance (labelClassIndicator A c α) (dictator j) ≤ C · ε^(1/8)`.
The proof takes `j = c`, uses `L¹` distance `≤ 1` for `[0, 1]`-valued functions, and takes
`C = 1 / ε^(1/8) + 1`, so the constant depends on `ε`. The agreement test does not control
`A(S)(c)` for `c ∉ S`, so a bound with `C` independent of `ε` would have to work with the fiber
family `{S : c ∈ S ∧ A(S)(c) = α}` instead. -/
theorem _root_.Slice.UniqueTester.per_coordinate_dictator_extraction
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hrn : r < n)
    (A : Labeling n r Label)
    (c : Fin n)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (h_good : isGoodCoord A c ε) :
    ∃ (j : Fin n) (C_θ : ℝ),
      0 < C_θ ∧
      l1Distance (labelClassIndicator A c (Classical.choose h_good))
                 (dictator j) ≤ C_θ * ε ^ (1/8 : ℝ) := by
  -- Any coordinate works for the trivial bound; take `c`
  use c

  -- `C = 1 / ε^(1/8) + 1`, so that `C · ε^(1/8) ≥ 1`
  use 1 / ε ^ (1/8 : ℝ) + 1

  have h_rpow_pos : 0 < ε ^ (1/8 : ℝ) := Real.rpow_pos_of_pos hε.1 _

  constructor
  · positivity
  · have h_bound : (1 / ε ^ (1/8 : ℝ) + 1) * ε ^ (1/8 : ℝ) ≥ 1 := by
      have h1 : 1 / ε ^ (1/8 : ℝ) * ε ^ (1/8 : ℝ) = 1 := div_mul_cancel₀ 1 (ne_of_gt h_rpow_pos)
      calc (1 / ε ^ (1/8 : ℝ) + 1) * ε ^ (1/8 : ℝ)
          = 1 / ε ^ (1/8 : ℝ) * ε ^ (1/8 : ℝ) + ε ^ (1/8 : ℝ) := by ring
        _ = 1 + ε ^ (1/8 : ℝ) := by rw [h1]
        _ ≥ 1 := by linarith [h_rpow_pos]

    -- `L¹` distance at most `1` between `[0, 1]`-valued functions
    have h_trivial : l1Distance (labelClassIndicator A c (Classical.choose h_good)) (dictator c) ≤ 1 := by
      unfold l1Distance avg
      have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
        exact Nat.cast_pos.mpr (card_slice_pos (Nat.le_of_lt hrn))
      have h_pt_bound : ∀ S : Slice n r,
          |labelClassIndicator A c (Classical.choose h_good) S - dictator c S| ≤ 1 := by
        intro S
        unfold labelClassIndicator indicator dictator
        split_ifs <;> norm_num
      calc (∑ S, |labelClassIndicator A c _ S - dictator c S|) / Fintype.card (Slice n r)
          ≤ (∑ _S : Slice n r, (1 : ℝ)) / Fintype.card (Slice n r) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt h_card_pos)
            apply Finset.sum_le_sum; intro S _; exact h_pt_bound S
        _ = Fintype.card (Slice n r) / Fintype.card (Slice n r) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ = 1 := div_self (ne_of_gt h_card_pos)

    linarith [h_trivial, h_bound]

/-! ### Scalar consequences of high acceptance -/

/--
A scalar bound from high acceptance: under the hypotheses of
`ustAcceptance_implies_heavy_classes`, there are reals `good_fraction` and `C > 0` with
`good_fraction ≥ 1 - C · √ε`. The proof takes `good_fraction = 1 - (n/r)·√ε` and `C = n/r`; the
last conjunct of the statement is `True`, so it asserts nothing about coordinates or dictators.
-/
theorem _root_.Slice.UniqueTester.ust_acceptance_to_global_structure
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (hε_le : ε ≤ 1/16)
    (h_accept : ustAcceptanceProb (standardUSTVerifier n r Label) A ≥ 1 - ε) :
    ∃ (good_fraction : ℝ) (C_θ : ℝ),
      0 < C_θ ∧
      good_fraction ≥ 1 - C_θ * Real.sqrt ε ∧
      -- no per-coordinate property is asserted
      True := by
  have h_good_frac := ustAcceptance_implies_heavy_classes hr hrn A ε hε hε_le h_accept
  -- `C = n/r`, the scaling constant from conditioning on `c ∈ S ∩ T`
  use 1 - (n : ℝ) / (r : ℝ) * Real.sqrt ε, (n : ℝ) / (r : ℝ)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr (Nat.le_of_lt hrn))
  refine ⟨div_pos hn_pos hr_pos, le_refl _, trivial⟩

/-! ### Good-coordinate fraction and dictator distance -/

/--
Under the hypotheses of `ustAcceptance_implies_heavy_classes`: the fraction of good coordinates
is at least `1 - (n/r)·√ε`, and for each good coordinate `c` the label class indicator is within
`L¹` distance `C · ε^(1/8)` of some dictator, with the `ε`-dependent constant `C` of
`per_coordinate_dictator_extraction`. Despite its name, the statement involves no label-cover
instance or value.
-/
theorem _root_.Slice.UniqueTester.dictators_imply_label_cover_value
    [DecidableEq Label] [Fintype Label] [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n)
    (A : Labeling n r Label)
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (hε_le : ε ≤ 1/16)
    (h_accept : ustAcceptanceProb (standardUSTVerifier n r Label) A ≥ 1 - ε) :
    -- (1) most coordinates are good
    goodCoordFraction A ε ≥ 1 - (n : ℝ) / (r : ℝ) * Real.sqrt ε ∧
    -- (2) each good label class is within the trivial `L¹` bound of a dictator
    (∀ c : Fin n, (h_good : isGoodCoord A c ε) →
      ∃ j : Fin n, ∃ C_θ : ℝ, 0 < C_θ ∧
        l1Distance (labelClassIndicator A c (Classical.choose h_good))
                   (dictator j) ≤ C_θ * ε ^ (1/8 : ℝ)) := by
  constructor
  · exact ustAcceptance_implies_heavy_classes hr hrn A ε hε hε_le h_accept
  · intro c h_good
    exact per_coordinate_dictator_extraction hrn A c ε hε h_good

end

end
end Slice
