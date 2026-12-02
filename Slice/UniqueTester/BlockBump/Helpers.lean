import Mathlib.Tactic
open Finset

/-!
# Finite-sum identities for block-bump arguments

Cardinality preservation under `Fin.castLE`, indicator products and sums, finite-sum
reindexing, and positivity of the denominators used in block averages.
-/

noncomputable section

namespace Slice.UniqueTester.BlockBumpHelpers

open BigOperators

variable {n r : ℕ}

-- ============================================================================
-- Finset.card_image_of_injective with castLE
-- ============================================================================

/-- Cardinality of image under Fin.castLE is preserved.
Pattern in `conditionalMean_indicator`, `conditionalMean_indicator_nonneg`, `conditionalMean_indicator_count`, `expected_block_intersection`. -/
lemma card_image_castLE {m n : ℕ} (hm : m ≤ n) (s : Finset (Fin m)) :
    (s.image (Fin.castLE hm)).card = s.card :=
  Finset.card_image_of_injective _ (Fin.castLE_injective hm)

-- ============================================================================
-- Fintype.card (Fin n) Casting
-- ============================================================================

/-- Fintype.card (Fin n) cast to ℝ equals n.
Pattern in `prob_coord_present`, `conditionalMean_indicator`, `block_bump_implies_coordinate_bump`. -/
lemma fintype_card_fin_cast (n : ℕ) : (Fintype.card (Fin n) : ℝ) = n := by
  simp [Fintype.card_fin]

/-- Fintype.card (Fin n) cast to ℕ is n. -/
lemma fintype_card_fin_eq (n : ℕ) : Fintype.card (Fin n) = n :=
  Fintype.card_fin n

-- ============================================================================
-- Non-zero Conditions for field_simp
-- ============================================================================

/-- Positive natural cast is non-zero in ℝ.
Simplifies `field_simp [h_pos.ne', ...]` patterns. -/
lemma nat_cast_pos_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)

/-- Both r and n positive implies both casts are non-zero.
Pattern in `prob_coord_present`, `conditionalMean_wellDefined`, `conditionalMean_indicator`, `conditionalMean_indicator_count`, `sum_conditionalMean_block_identity`, `block_avg_ge_mean`. -/
lemma nat_cast_pos_ne_zero_pair {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (r : ℝ) ≠ 0 ∧ (n : ℝ) ≠ 0 :=
  ⟨nat_cast_pos_ne_zero hr, nat_cast_pos_ne_zero hn⟩

-- ============================================================================
-- Indicator Function Helpers
-- ============================================================================

/-- Indicator times indicator equals indicator of conjunction.
Common pattern in BlockBump.lean for nested indicators. -/
lemma indicator_mul_indicator' {α : Type*} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (a : α) :
    (if p a then (1 : ℝ) else 0) * (if q a then (1 : ℝ) else 0) =
    if p a ∧ q a then (1 : ℝ) else 0 := by
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

/-- Indicator of true is 1. -/
lemma indicator_true {α : Type*} (a : α) (p : α → Prop) [DecidablePred p] (hp : p a) :
    (if p a then (1 : ℝ) else 0) = 1 := by simp [hp]

/-- Indicator of false is 0. -/
lemma indicator_false {α : Type*} (a : α) (p : α → Prop) [DecidablePred p] (hp : ¬p a) :
    (if p a then (1 : ℝ) else 0) = 0 := by simp [hp]

-- ============================================================================
-- Finset.sum_boole Helpers
-- ============================================================================

/-- Sum of indicator equals cardinality of filter.
Pattern in `prob_coord_present`, `conditionalMean_indicator`, `sum_condMean_block_to_setsum`, `pair_decompose_coord_count`, `expected_block_intersection`. -/
lemma sum_indicator_eq_card_filter {α : Type*} [DecidableEq α] [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    ∑ a : α, (if p a then (1 : ℝ) else 0) = (Finset.univ.filter p).card := by
  rw [← Finset.sum_boole]

/-- Sum over a finset of indicator equals cardinality of filter.
More general version. -/
lemma sum_indicator_eq_card_filter' {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, (if p a then (1 : ℝ) else 0) = (s.filter p).card := by
  rw [← Finset.sum_boole]

-- ============================================================================
-- by_cases with simp Pattern
-- ============================================================================

/-- Simplify indicator by cases on the condition.
Pattern in `conditionalMean_indicator`, `conditionalMean_indicator_nonneg`, `fiber_weighted_sum`, `fiber_block_sum_identity`. -/
lemma indicator_by_cases {α : Type*} (a : α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (if p a then (1 : ℝ) else 0) * f a = if p a then f a else 0 := by
  by_cases hp : p a <;> simp [hp]

-- ============================================================================
-- Double Sum Swap Helpers
-- ============================================================================

/-- Double sum swap for indicators.
Pattern in `prob_coord_present`, `sum_condMean_block_to_setsum`, `pair_decompose_coord_count`, `sum_conditionalMean_block_identity`, `expected_block_intersection`, `sum_swap_powersetCard`. -/
lemma sum_sum_indicator_swap {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] :
    ∑ a : α, ∑ b : β, (if p a b then (1 : ℝ) else 0) =
    ∑ b : β, ∑ a : α, (if p a b then (1 : ℝ) else 0) := by
  rw [Finset.sum_comm]

-- ============================================================================
-- Division/Multiplication Calc Helpers
-- ============================================================================

/-- Division by positive natural cast is well-defined.
Used in calc blocks in `expected_block_intersection`, `blockAvgConditional_indicator_via_intersections`. -/
lemma div_nat_cast_pos {x : ℝ} {n : ℕ} (hn : 0 < n) :
    x / n = x * (n : ℝ)⁻¹ := by
  field_simp [nat_cast_pos_ne_zero hn]

/-- Sum divided by cardinality equals average pattern.
Common in BlockBump.lean calc blocks. -/
lemma sum_div_card_eq_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (∑ a : α, f a) / Fintype.card α = (∑ a : α, f a) / (Finset.univ : Finset α).card := by
  simp only [Finset.card_univ]

-- ============================================================================
-- split_ifs Helpers
-- ============================================================================

/-- Indicator squared equals indicator.
Pattern for `split_ifs <;> ring` in `sum_condMean_block_to_setsum`, `fiber_weighted_sum`, `product_lower_bound_on_subset`. -/
lemma indicator_sq {α : Type*} (a : α) (p : α → Prop) [DecidablePred p] :
    (if p a then (1 : ℝ) else 0) ^ 2 = if p a then (1 : ℝ) else 0 := by
  split_ifs <;> ring

/-- Sum of two indicators with complementary conditions.
Pattern for indicator arithmetic in BlockBump.lean. -/
lemma indicator_add_indicator_compl {α : Type*} (a : α) (p : α → Prop) [DecidablePred p] :
    (if p a then (1 : ℝ) else 0) + (if ¬p a then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> ring

-- ============================================================================
-- Finset.sum_congr Helpers
-- ============================================================================

/-- Apply a function to both sides of a sum when elements are equal.
Pattern in `conditionalMean_indicator`, `pair_decompose_coord_count`, `expected_block_intersection`. -/
lemma sum_eq_sum_of_forall_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    ∑ a ∈ s, f a = ∑ a ∈ s, g a :=
  Finset.sum_congr rfl h

-- ============================================================================
-- Filter Equivalence Helpers
-- ============================================================================

/-- Filter of univ equals filter.
Pattern in `conditionalMean_indicator`, `fiber_block_min_formula`. -/
lemma filter_univ_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    Finset.univ.filter p = Finset.filter p Finset.univ := rfl

/-- Two filters are equal if predicates are equivalent on the domain.
Common pattern for filter equivalence proofs. -/
lemma filter_eq_filter_of_equiv {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a ∈ s, p a ↔ q a) :
    s.filter p = s.filter q := by
  ext a
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨ha, hp⟩
    exact ⟨ha, (h a ha).mp hp⟩
  · intro ⟨ha, hq⟩
    exact ⟨ha, (h a ha).mpr hq⟩

-- ============================================================================
-- Positivity Helpers (common across calc blocks)
-- ============================================================================

/-- n - r is positive when r < n.
Common in BlockBump.lean for slice dimension arguments. -/
lemma n_sub_r_pos {n r : ℕ} (hr : r < n) : 0 < n - r := Nat.sub_pos_of_lt hr

/-- Cast of n - r to ℝ is positive when r < n. -/
lemma n_sub_r_cast_pos {n r : ℕ} (hr : r < n) : (0 : ℝ) < (n - r : ℕ) := by
  exact Nat.cast_pos.mpr (n_sub_r_pos hr)

/-- Cast of n - r to ℝ is non-zero when r < n. -/
lemma n_sub_r_cast_ne_zero {n r : ℕ} (hr : r < n) : ((n - r : ℕ) : ℝ) ≠ 0 := by
  exact ne_of_gt (n_sub_r_cast_pos hr)

-- ============================================================================
-- Membership Simplification Attribute Set
-- ============================================================================

-- Attribute set for Finset.mem_filter simplifications.
-- Usage: `simp only [Finset.mem_filter, Finset.mem_univ, true_and]`

end Slice.UniqueTester.BlockBumpHelpers
