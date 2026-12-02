import Slice.EnergyUpper
import Slice.Fiber.ThresholdCharacterization
import Slice.Basic

/-!
# Kr2 Pair Analysis for Johnson Slice Energy

This file studies fiber pairs with overlap `r-2`: their counting expression,
complement cardinality, and rank-condition contributions to `innerCount`.

The final lemma `sum_T_sq_minus_sum_T_eq_sum_T_TT1` is the pointwise
algebraic identity `T² - T = T(T-1)`. It does not establish an off-diagonal
pair-sum factorization or its position-averaging coefficient.

-/

noncomputable section

open scoped BigOperators

namespace Slice.UniqueTester

/-! ## Kr2 Pair Structure

Kr2 pairs are fiber pairs (F₁, F₂) where both are (r-1)-subsets of Fin n
and their intersection has size exactly r-2. This means they differ in exactly
one element each: F₁ = K ∪ {a}, F₂ = K ∪ {b} where K is the common part.
-/

/-- **Number of kr2 pairs.**

The count of `(r-1)`-subset pairs with overlap exactly `r-2`. Each such pair
corresponds to choosing a common `(r-2)`-subset `K` and two distinct elements
`a, b` not in `K`. This gives `C(n, r-2) * C(n-r+2, 2)` pairs. -/
def numKr2Pairs (n r : ℕ) : ℕ :=
  Nat.choose n (r - 2) * Nat.choose (n - r + 2) 2

/-! ## Position Analysis for Kr2 Pairs

For a kr2 pair F₁ = K ∪ {a}, F₂ = K ∪ {b}, positions i ∈ Fin n fall into regions:
- R₁: i ∈ K (in both fibers)
- R₂: i = a or i = b (in exactly one fiber)
- R₃: i ∉ K ∪ {a, b} (outside both fibers)

The innerCount only considers positions in R₃ (outside both fibers).
For i ∈ R₃, the rank conditions fiberRank(F₁, i) < T(F₁) and fiberRank(F₂, i) < T(F₂)
depend on how many elements of K ∪ {a} (resp. K ∪ {b}) are smaller than i.
-/

/-- **Position contribution for kr2 pairs.**

For a position `i` outside both fibers in a kr2 pair `(F_1, F_2)`, the contribution
to innerCount is 1 iff both rank conditions `fiberRank(F_j, i) < T(F_j)` hold. -/
def kr2PositionContribution
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) (i : Fin n) : ℝ :=
  if i ∉ (F₁ : Finset _) ∧
     fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
     i ∉ (F₂ : Finset _) ∧
     fiberRank F₂ i < fiberCount hr_pos U F₂
  then 1 else 0

/-! ## The T(T-1) Identity

The key insight is that for kr2 pairs, the position-averaged innerCount
has a specific polynomial structure in the thresholds T(F).

For each fiber F, its contribution to the kr2 sum is proportional to T(F)(T(F)-1).
This arises because:
1. F appears in (r-1) * (N-1) kr2 pairs (choosing the differing element and partner)
2. The rank conditions create a "both below threshold" constraint
3. Summing over all pairs and averaging gives the T(T-1) structure
-/

/-- **Fiber overlap.** The cardinality of the intersection of two `(r-1)`-fibers. -/
def fiberOverlap {n r : ℕ} (F₁ F₂ : Slice n (r - 1)) : ℕ :=
  ((F₁ : Finset (Fin n)) ∩ (F₂ : Finset (Fin n))).card

/-- **Kr2 pair predicate.** Two fibers form a kr2 pair iff their overlap is exactly `r-2`. -/
def isKr2Pair {n r : ℕ} (F₁ F₂ : Slice n (r - 1)) : Prop :=
  fiberOverlap F₁ F₂ = r - 2

/-! ## Helper Lemmas for Kr2 Analysis -/

/-- **Complement positions for kr2 pairs.**

The set of positions outside both fibers. For `F_1 = K ∪ {a}` and `F_2 = K ∪ {b}`,
this is `Fin n \ (K ∪ {a, b})`. -/
def kr2ComplementPositions {n r : ℕ} (F₁ F₂ : Slice n (r - 1)) : Finset (Fin n) :=
  Finset.univ \ ((F₁ : Finset (Fin n)) ∪ (F₂ : Finset (Fin n)))

/-- **Complement cardinality for kr2 pairs.**

For a kr2 pair, `|complement| = n - r`. By inclusion-exclusion:
`|F_1 ∪ F_2| = (r-1) + (r-1) - (r-2) = r`, so `|Fin n \ (F_1 ∪ F_2)| = n - r`. -/
lemma kr2_complement_card {n r : ℕ} (hr : 1 < r)
    (F₁ F₂ : Slice n (r - 1)) (h_kr2 : fiberOverlap F₁ F₂ = r - 2) :
    (kr2ComplementPositions F₁ F₂).card = n - r := by
  unfold kr2ComplementPositions fiberOverlap at *
  have h1 : (F₁ : Finset (Fin n)).card = r - 1 := F₁.2
  have h2 : (F₂ : Finset (Fin n)).card = r - 1 := F₂.2
  have h3 : ((F₁ : Finset (Fin n)) ∩ (F₂ : Finset (Fin n))).card = r - 2 := h_kr2
  -- Use inclusion-exclusion: |A ∪ B| + |A ∩ B| = |A| + |B|
  have h_union_card : ((F₁ : Finset (Fin n)) ∪ (F₂ : Finset (Fin n))).card = r := by
    have h_ie := Finset.card_union_add_card_inter (F₁ : Finset (Fin n)) (F₂ : Finset (Fin n))
    omega
  -- |complement| = |univ| - |F₁ ∪ F₂| = n - r
  have h_subset : (F₁ : Finset (Fin n)) ∪ (F₂ : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset h_subset, Finset.card_univ, Fintype.card_fin, h_union_card]

/-- **InnerCount decomposition for kr2 pairs.**

The innerCount for a fiber pair can be expressed as a sum over complement positions.
Only positions `i` outside both fibers contribute, since innerCount requires
`i ∉ F_1` and `i ∉ F_2` in addition to the rank conditions. -/
lemma innerCount_kr2_decomposition
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) :
    innerCount hr U F₁ F₂ =
      ∑ i ∈ kr2ComplementPositions F₁ F₂,
        (if fiberRank F₁ i < fiberCount hr_pos U F₁ ∧
            fiberRank F₂ i < fiberCount hr_pos U F₂
         then (1 : ℝ) else 0) := by
  unfold innerCount kr2ComplementPositions
  -- After unfolding, LHS is ∑ i, (if big_cond then 1 else 0) over all i
  -- RHS is ∑ i ∈ complement, (if rank_cond then 1 else 0)
  -- Use Finset.sum_filter: ∑ i, (if P i then 1 else 0) = ∑ i ∈ filter P univ, 1
  simp only []
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  -- Now both sides are filtered sums; show the filters give the same set and values
  apply Finset.sum_congr
  · -- Show: filter big_cond univ = filter rank_cond (univ \ (F₁ ∪ F₂))
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
      not_or]
    tauto
  · intro i _; rfl

/-- **Rank difference bound for kr2 pairs.**

For a kr2 pair `(F_1, F_2)` and any position `i`, the fiber ranks differ by at most 1:
`|rank(F_1, i) - rank(F_2, i)| <= 1`. This holds because `F_1` and `F_2` differ by
exactly one element each (symmetric difference has size 2). -/
lemma kr2_position_contribution_structure
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 1 < r)
    (hr_pos : 0 < r)
    (U : Finset (Slice n r))
    (F₁ F₂ : Slice n (r - 1)) (h_kr2 : fiberOverlap F₁ F₂ = r - 2)
    (i : Fin n) :
    let r₁ := fiberRank F₁ i
    let r₂ := fiberRank F₂ i
    -- The ranks differ by at most 1 for kr2 pairs
    (r₁ : ℤ) - (r₂ : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  intro r₁ r₂
  let T₁ := fiberCount hr_pos U F₁
  let T₂ := fiberCount hr_pos U F₂

  -- For kr2 pair F₁ = K ∪ {a}, F₂ = K ∪ {b}:
  -- r₁ = |{x ∈ K ∪ {a} : x < i}| = |{x ∈ K : x < i}| + (if a < i then 1 else 0)
  -- r₂ = |{x ∈ K ∪ {b} : x < i}| = |{x ∈ K : x < i}| + (if b < i then 1 else 0)
  -- So r₁ - r₂ = (if a < i then 1 else 0) - (if b < i then 1 else 0) ∈ {-1, 0, 1}

  -- Key insight: fiberRank F x = |{y : y ∉ F ∧ y < x}|
  -- The sets {y : y ∉ F₁ ∧ y < i} and {y : y ∉ F₂ ∧ y < i} differ by at most 2 elements
  -- (namely a and b), but at most 1 in each direction

  -- The symmetric difference F₁ \ F₂ has exactly 1 element and F₂ \ F₁ has exactly 1 element
  -- because |F₁| = |F₂| = r-1 and |F₁ ∩ F₂| = r-2

  -- Expand r₁ and r₂ to their definitions
  change (fiberRank F₁ i : ℤ) - (fiberRank F₂ i : ℤ) ∈ ({-1, 0, 1} : Set ℤ)
  unfold fiberRank

  -- Extract the fact about set differences
  have h1 : (F₁ : Finset (Fin n)).card = r - 1 := F₁.2
  have h2 : (F₂ : Finset (Fin n)).card = r - 1 := F₂.2
  have h_inter : ((F₁ : Finset (Fin n)) ∩ (F₂ : Finset (Fin n))).card = r - 2 := by
    unfold fiberOverlap at h_kr2
    convert h_kr2

  -- |F₁ \ F₂| = |F₁| - |F₁ ∩ F₂| = (r-1) - (r-2) = 1
  have h_sdiff1 : ((F₁ : Finset (Fin n)) \ (F₂ : Finset (Fin n))).card = 1 := by
    have heq := Finset.card_sdiff_add_card_inter (F₁ : Finset (Fin n)) (F₂ : Finset (Fin n))
    omega

  -- |F₂ \ F₁| = |F₂| - |F₂ ∩ F₁| = (r-1) - (r-2) = 1
  have h_sdiff2 : ((F₂ : Finset (Fin n)) \ (F₁ : Finset (Fin n))).card = 1 := by
    have heq := Finset.card_sdiff_add_card_inter (F₂ : Finset (Fin n)) (F₁ : Finset (Fin n))
    have h_inter' : ((F₂ : Finset (Fin n)) ∩ (F₁ : Finset (Fin n))).card = r - 2 := by
      rw [Finset.inter_comm]; exact h_inter
    omega

  -- Extract the unique element a ∈ F₁ \ F₂
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h_sdiff1

  -- Extract the unique element b ∈ F₂ \ F₁
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h_sdiff2

  -- Key: y ∉ F₁ ↔ y ∉ F₂ ∨ y = b, and y ∉ F₂ ↔ y ∉ F₁ ∨ y = a
  have ha_mem : a ∈ (F₁ : Finset (Fin n)) ∧ a ∉ (F₂ : Finset (Fin n)) := by
    have hmem : a ∈ (F₁ : Finset (Fin n)) \ (F₂ : Finset (Fin n)) := by
      rw [ha]; exact Finset.mem_singleton_self a
    exact Finset.mem_sdiff.mp hmem

  have hb_mem : b ∈ (F₂ : Finset (Fin n)) ∧ b ∉ (F₁ : Finset (Fin n)) := by
    have hmem : b ∈ (F₂ : Finset (Fin n)) \ (F₁ : Finset (Fin n)) := by
      rw [hb]; exact Finset.mem_singleton_self b
    exact Finset.mem_sdiff.mp hmem

  -- For y ≠ a, y ≠ b: y ∉ F₁ ↔ y ∉ F₂
  have h_equiv : ∀ y, y ≠ a → y ≠ b → (y ∉ (F₁ : Finset (Fin n)) ↔ y ∉ (F₂ : Finset (Fin n))) := by
    intro y hya hyb
    constructor
    · intro hy1 hy2_mem  -- Assume y ∈ F₂
      -- y ∈ F₂ and y ∉ F₁, so y ∈ F₂ \ F₁ = {b}, so y = b
      have hmem : y ∈ (F₂ : Finset (Fin n)) \ (F₁ : Finset (Fin n)) :=
        Finset.mem_sdiff.mpr ⟨hy2_mem, hy1⟩
      rw [hb] at hmem
      exact hyb (Finset.mem_singleton.mp hmem)
    · intro hy2 hy1_mem  -- Assume y ∈ F₁
      -- y ∈ F₁ and y ∉ F₂, so y ∈ F₁ \ F₂ = {a}, so y = a
      have hmem : y ∈ (F₁ : Finset (Fin n)) \ (F₂ : Finset (Fin n)) :=
        Finset.mem_sdiff.mpr ⟨hy1_mem, hy2⟩
      rw [ha] at hmem
      exact hya (Finset.mem_singleton.mp hmem)

  -- The difference r₁ - r₂ equals (count of b in set1) - (count of a in set2)
  -- where set1 = {y : y ∉ F₁ ∧ y < i} and set2 = {y : y ∉ F₂ ∧ y < i}

  -- We show that r₁ and r₂ differ by at most 1
  -- Case analysis on whether a < i and b < i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

  -- Define the two sets
  set S₁ := (Finset.univ : Finset (Fin n)).filter
    (fun y => y ∉ (F₁ : Finset (Fin n)) ∧ y < i) with hS₁_def
  set S₂ := (Finset.univ : Finset (Fin n)).filter
    (fun y => y ∉ (F₂ : Finset (Fin n)) ∧ y < i) with hS₂_def

  -- Show S₁ ⊆ S₂ ∪ {b} and S₂ ⊆ S₁ ∪ {a}
  have hS1_sub : S₁ ⊆ S₂ ∪ {b} := by
    intro y hy
    simp only [hS₁_def, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_union, hS₂_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    obtain ⟨hy1, hyi⟩ := hy
    by_cases hyb : y = b
    · right; exact hyb
    · left
      constructor
      -- Need to show y ∉ F₂. We have hy1 : y ∉ F₁.
      -- We use h_equiv which requires y ≠ a and y ≠ b.
      -- y ≠ b is hyb. For y ≠ a: if y = a, then a ∉ F₁ (from hy1), contradicting ha_mem.1.
      · have hya : y ≠ a := fun hya => absurd ha_mem.1 (hya ▸ hy1)
        exact (h_equiv y hya hyb).mp hy1
      · exact hyi

  have hS2_sub : S₂ ⊆ S₁ ∪ {a} := by
    intro y hy
    simp only [hS₂_def, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_union, hS₁_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    obtain ⟨hy2, hyi⟩ := hy
    by_cases hya : y = a
    · right; exact hya
    · left
      constructor
      -- Need to show y ∉ F₁. We have hy2 : y ∉ F₂.
      -- y ≠ a is hya. For y ≠ b: if y = b, then b ∉ F₂ (from hy2), contradicting hb_mem.1.
      · have hyb : y ≠ b := fun hyb => absurd hb_mem.1 (hyb ▸ hy2)
        exact (h_equiv y hya hyb).mpr hy2
      · exact hyi

  -- Now show |S₁| and |S₂| differ by at most 1
  have h_card_diff : (S₁.card : ℤ) - (S₂.card : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
    -- S₁ ⊆ S₂ ∪ {b} implies |S₁| ≤ |S₂| + 1
    have h_upper : S₁.card ≤ S₂.card + 1 := by
      calc S₁.card
          ≤ (S₂ ∪ {b}).card := Finset.card_le_card hS1_sub
        _ ≤ S₂.card + ({b} : Finset (Fin n)).card := Finset.card_union_le S₂ {b}
        _ = S₂.card + 1 := by simp
    -- S₂ ⊆ S₁ ∪ {a} implies |S₂| ≤ |S₁| + 1
    have h_lower : S₂.card ≤ S₁.card + 1 := by
      calc S₂.card
          ≤ (S₁ ∪ {a}).card := Finset.card_le_card hS2_sub
        _ ≤ S₁.card + ({a} : Finset (Fin n)).card := Finset.card_union_le S₁ {a}
        _ = S₁.card + 1 := by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

  exact h_card_diff

/-- The T(T-1) identity: sum_T_sq - sum_T = ∑_F T(F)(T(F)-1). -/
lemma sum_T_sq_minus_sum_T_eq_sum_T_TT1
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr_pos : 0 < r)
    (U : Finset (Slice n r)) :
    let sum_T_sq := ∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ) ^ 2
    let sum_T := ∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ)
    let sum_T_TT1 := ∑ F : Slice n (r - 1),
                       (fiberCount hr_pos U F : ℝ) *
                       ((fiberCount hr_pos U F : ℝ) - 1)
    sum_T_sq - sum_T = sum_T_TT1 := by
  intro sum_T_sq sum_T sum_T_TT1
  -- T² - T = T(T-1) for each fiber, so summing gives the result
  have h_pointwise : ∀ F : Slice n (r - 1),
      (fiberCount hr_pos U F : ℝ) ^ 2 - (fiberCount hr_pos U F : ℝ) =
      (fiberCount hr_pos U F : ℝ) * ((fiberCount hr_pos U F : ℝ) - 1) := by
    intro F
    ring
  calc sum_T_sq - sum_T
      = ∑ F : Slice n (r - 1), ((fiberCount hr_pos U F : ℝ) ^ 2 -
                                 (fiberCount hr_pos U F : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
    _ = ∑ F : Slice n (r - 1), ((fiberCount hr_pos U F : ℝ) *
                                 ((fiberCount hr_pos U F : ℝ) - 1)) := by
          congr 1; ext F; exact h_pointwise F
    _ = sum_T_TT1 := rfl

end Slice.UniqueTester
