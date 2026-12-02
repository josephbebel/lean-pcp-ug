import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Basic
open Finset

/-!
# Counting lemmas for finsets: trichotomy of ordered pairs and singleton differences

The main result, `card_filter_lt_product`, counts the pairs `(a, b) ∈ s × s` with `a < b` as
`|s| (|s| - 1) / 2`. It is proved by partitioning `s × s` by trichotomy into the parts `a < b`,
`a = b` and `b < a`, which are pairwise disjoint, with the diagonal of size `|s|` and the two
off-diagonal parts in bijection by swapping. The file also contains small facts used in counting
arguments over subsets of `Fin n`: the cardinality of a complement, the singleton difference
`F \ K` when `K ⊆ F` and `|F| = |K| + 1`, and products of `0`–`1` indicators.
-/

noncomputable section

namespace ForMathlib

open BigOperators

variable {n r : ℕ} [DecidableEq (Fin n)]

/-! ## Natural-number arithmetic

Small `omega` facts, stated separately to avoid repeated `omega` calls in large contexts. -/

omit [DecidableEq (Fin n)] in
lemma sub_two_add_one_eq_sub_one (hr : 2 ≤ r) : (r - 2) + 1 = r - 1 := by
  omega

omit [DecidableEq (Fin n)] in
lemma sub_one_sub_two_eq_one (hr : 2 ≤ r) : (r - 1) - (r - 2) = 1 := by
  omega

omit [DecidableEq (Fin n)] in
lemma sub_two_lt (hr : 2 < r) : r - 2 < r := by
  omega

/-- `|univ \ K| = n - |K|` for finsets `K ⊆ Fin n`. -/
lemma card_univ_sdiff (K : Finset (Fin n)) : (Finset.univ \ K).card = n - K.card := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
  have h' : (Finset.univ \ K).card + K.card = n := by
    simpa [Finset.card_univ, Fintype.card_fin] using h
  omega

lemma card_univ_sdiff_of_card_eq (K : Finset (Fin n)) (hK : K.card = r - 2) :
    (Finset.univ \ K).card = n - (r - 2) := by
  simpa [hK] using (card_univ_sdiff (n := n) K)

omit [DecidableEq (Fin n)] in
lemma sub_sub_two_eq_add_two_sub (hr : 2 ≤ r) (hrn : r ≤ n) :
    n - (r - 2) = n - r + 2 := by
  have hr2n : r - 2 ≤ n := le_trans (Nat.sub_le r 2) hrn
  have h1 : n + 2 - (r - 2) = n - (r - 2) + 2 := Nat.sub_add_comm hr2n
  have hrEq : r = (r - 2) + 2 := (Nat.sub_add_cancel hr).symm
  have h2 : n + 2 - r = (n + 2 - (r - 2)) - 2 := by
    rw [hrEq]
    simpa using (Nat.sub_add_eq (n + 2) (r - 2) 2)
  have h3 : n - (r - 2) = n + 2 - r := by
    calc n - (r - 2)
        = (n - (r - 2) + 2) - 2 := by
            simp
    _ = (n + 2 - (r - 2)) - 2 := by
          simp [h1]
    _ = n + 2 - r := by
          simp [h2]
  -- `n + 2 - r = n - r + 2` when `r ≤ n`.
  have h4 : n + 2 - r = n - r + 2 := Nat.sub_add_comm hrn
  exact h3.trans h4

/-! ## Disjointness of the trichotomy parts -/

/--
The "less than" and "equal" filtered parts of a product are disjoint.
-/
lemma disjoint_filter_lt_eq {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset (α × α)) :
    Disjoint
      (s.filter (fun p => p.1 < p.2))
      (s.filter (fun p => p.1 = p.2)) := by
  simp only [Finset.disjoint_left, Finset.mem_filter]
  intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
  exact absurd h2 (ne_of_lt h1)

/--
The "equal" and "greater than" filtered parts of a product are disjoint.
-/
lemma disjoint_filter_eq_gt {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset (α × α)) :
    Disjoint
      (s.filter (fun p => p.1 = p.2))
      (s.filter (fun p => p.2 < p.1)) := by
  simp only [Finset.disjoint_left, Finset.mem_filter]
  intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
  exact absurd h1.symm (ne_of_lt h2)

/--
The "less than" and "greater than" filtered parts of a product are disjoint.
-/
lemma disjoint_filter_lt_gt {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset (α × α)) :
    Disjoint
      (s.filter (fun p => p.1 < p.2))
      (s.filter (fun p => p.2 < p.1)) := by
  simp only [Finset.disjoint_left, Finset.mem_filter]
  intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
  exact absurd (lt_trans h1 h2) (lt_irrefl p.1)

/-! ## Cardinality of a set difference -/

/--
If `K ⊆ F` with `|K| = r - 2` and `|F| = r - 1` (and `2 < r`), then `F \ K` has exactly one element.
-/
lemma card_sdiff_eq_one_of_kr2 {K F : Finset (Fin n)}
    (hr : 2 < r) (h_sub : K ⊆ F) (hF : F.card = r - 1) (hK : K.card = r - 2) :
    (F \ K).card = 1 := by
  rw [Finset.card_sdiff_of_subset h_sub, hF, hK]
  omega

/-! ## The diagonal as an image -/

/--
The diagonal of a product (filtered by p.1 = p.2) equals the image of the diagonal map.
-/
lemma filter_diagonal_eq_image {α : Type*} [DecidableEq α]
    (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 = p.2)) = s.image (fun a => (a, a)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
  constructor
  · intro ⟨⟨h1, h2⟩, heq⟩
    use p.1
    exact ⟨h1, by cases p; simp; exact heq⟩
  · intro ⟨a, ha, heq⟩
    rw [← heq]
    simp [ha]

/--
The cardinality of the diagonal subset equals the cardinality of the base set.
Corollary of `filter_diagonal_eq_image`.
-/
lemma card_filter_diagonal {α : Type*} [DecidableEq α]
    (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
  rw [filter_diagonal_eq_image, Finset.card_image_of_injective]
  intro a b hab
  cases hab
  rfl

/-! ## Trichotomy partition -/

/--
A product set partitions into three disjoint parts by trichotomy on coordinates.
-/
lemma product_trichotomy_partition {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset α) :
    (s ×ˢ s) =
      (s ×ˢ s).filter (fun p => p.1 < p.2) ∪
      (s ×ˢ s).filter (fun p => p.1 = p.2) ∪
      (s ×ˢ s).filter (fun p => p.2 < p.1) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
  constructor
  · intro h
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · left; left; exact ⟨h, hlt⟩
    · left; right; exact ⟨h, heq⟩
    · right; exact ⟨h, hgt⟩
  · intro h
    rcases h with (⟨h1, _h2⟩ | ⟨h1, _h2⟩) | ⟨h1, _h2⟩ <;> exact h1

/-! ## Symmetry of the `<` and `>` parts -/

/--
The parts `a < b` and `b < a` of `s × s` have the same cardinality, via the swap `(a, b) ↦ (b, a)`.
-/
lemma card_filter_lt_eq_gt {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 < p.2)).card =
    ((s ×ˢ s).filter (fun p => p.2 < p.1)).card := by
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext <;> [exact heq.2; exact heq.1]
  · intro q hq
    use (q.2, q.1)
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    refine ⟨⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, ?_⟩
    cases q
    simp

/-! ## Finsets of cardinality one -/

/--
A finset of cardinality one is a singleton.
-/
lemma extract_singleton {α : Type*} [DecidableEq α] (s : Finset α) (h : s.card = 1) :
    ∃ a, s = {a} :=
  Finset.card_eq_one.mp h

/--
Two elements of a finset of cardinality one are equal.
-/
lemma eq_of_mem_singleton {α : Type*} [DecidableEq α] {s : Finset α}
    (h : s.card = 1) {x y : α} (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  rw [ha] at hx hy
  simp only [Finset.mem_singleton] at hx hy
  rw [hx, hy]

/-! ## Recovering a set from a singleton difference -/

/--
If `K ⊆ F` and `F \ K = {a}`, then `F = K ∪ {a}`.
-/
lemma eq_union_singleton_of_sdiff_eq_singleton {α : Type*} [DecidableEq α]
    {K F : Finset α} (hKF : K ⊆ F) {a : α} (h : F \ K = {a}) :
    F = K ∪ {a} := by
  have h' : (F \ K) ∪ K = F := Finset.sdiff_union_of_subset hKF
  have h'' : K ∪ {a} = F := by
    simpa [h, Finset.union_comm] using h'
  exact h''.symm

/-! ## Products of indicators -/

/--
Product of two 0-1 indicators equals the indicator of the conjunction.
-/
lemma indicator_mul_indicator {α : Type*} (p₁ p₂ : α → Prop)
    [DecidablePred p₁] [DecidablePred p₂] (a : α) :
    (if p₁ a then (1 : ℝ) else 0) * (if p₂ a then (1 : ℝ) else 0) =
    if p₁ a ∧ p₂ a then (1 : ℝ) else 0 := by
  by_cases h1 : p₁ a
  · by_cases h2 : p₂ a
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-! ## Sums over a filter as indicator sums -/

/--
A sum over a filter equals the sum over `univ` of the function multiplied by the indicator.
-/
lemma sum_filter_eq_sum_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ x ∈ Finset.univ.filter p, f x = ∑ x : α, (if p x then f x else 0) := by
  rw [← Finset.sum_filter]

/-! ## Intersections and subsets -/

/--
The intersection `F₁ ∩ F₂` is contained in both `F₁` and `F₂`.
-/
lemma inter_subset_both {α : Type*} [DecidableEq α] (F₁ F₂ : Finset α) :
    (F₁ ∩ F₂ ⊆ F₁) ∧ (F₁ ∩ F₂ ⊆ F₂) :=
  ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩

/--
Intersection equals the smaller set when subset holds.
-/
lemma inter_eq_of_subset_left {α : Type*} [DecidableEq α] {K F : Finset α}
    (h : K ⊆ F) : K ∩ F = K :=
  Finset.inter_eq_left.mpr h

lemma inter_eq_of_subset_right {α : Type*} [DecidableEq α] {K F : Finset α}
    (h : K ⊆ F) : F ∩ K = K :=
  Finset.inter_eq_right.mpr h

/-! ## Constant double sums and product cardinality -/

/--
A constant double sum: `∑_{α} ∑_{β} c = |α| · |β| · c`.
-/
lemma sum_sum_const {α β : Type*} [Fintype α] [Fintype β] (c : ℝ) :
    ∑ _ : α, ∑ _ : β, c = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * c := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/--
Cardinality of product of finsets.
-/
lemma card_product_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) :
    (s ×ˢ t).card = s.card * t.card :=
  Finset.card_product s t

/-! ## Counting ordered pairs with `a < b` -/

/--
The number of pairs `(a,b)` in `s × s` with `a < b` is `|s| (|s| - 1) / 2`.
-/
lemma card_filter_lt_product {α : Type*} [DecidableEq α] [LinearOrder α]
    (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 < p.2)).card = s.card * (s.card - 1) / 2 := by
  classical
  set ltPart : Finset (α × α) := (s ×ˢ s).filter (fun p => p.1 < p.2)
  set eqPart : Finset (α × α) := (s ×ˢ s).filter (fun p => p.1 = p.2)
  set gtPart : Finset (α × α) := (s ×ˢ s).filter (fun p => p.2 < p.1)

  have h_partition :
      (s ×ˢ s) = ltPart ∪ eqPart ∪ gtPart := by
    simpa [ltPart, eqPart, gtPart] using (product_trichotomy_partition (s := s))

  have h_disjoint_lt_eq : Disjoint ltPart eqPart := by
    simpa [ltPart, eqPart] using disjoint_filter_lt_eq (s := (s ×ˢ s))
  have h_disjoint_eq_gt : Disjoint eqPart gtPart := by
    simpa [eqPart, gtPart] using disjoint_filter_eq_gt (s := (s ×ˢ s))
  have h_disjoint_lt_gt : Disjoint ltPart gtPart := by
    simpa [ltPart, gtPart] using disjoint_filter_lt_gt (s := (s ×ˢ s))
  have h_disjoint_lteq_gt : Disjoint (ltPart ∪ eqPart) gtPart := by
    refine Finset.disjoint_left.2 ?_
    intro p hp hpg
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (Finset.disjoint_left.1 h_disjoint_lt_gt) hp hpg
    · exact (Finset.disjoint_left.1 h_disjoint_eq_gt) hp hpg

  have h_card_diag : eqPart.card = s.card := by
    simpa [eqPart] using (card_filter_diagonal (s := s))
  have h_symm : ltPart.card = gtPart.card := by
    simpa [ltPart, gtPart] using (card_filter_lt_eq_gt (s := s))

  have h_card_total :
      (s.card * s.card) = ltPart.card + s.card + ltPart.card := by
    calc s.card * s.card
        = (s ×ˢ s).card := by simp
    _ = (ltPart ∪ eqPart ∪ gtPart).card := by simp [h_partition]
    _ = (ltPart ∪ eqPart).card + gtPart.card := by
          simpa [Finset.union_assoc] using
            (Finset.card_union_of_disjoint h_disjoint_lteq_gt)
    _ = (ltPart.card + eqPart.card) + gtPart.card := by
          simp [Finset.card_union_of_disjoint h_disjoint_lt_eq]
    _ = ltPart.card + s.card + ltPart.card := by
          simp [h_card_diag, h_symm, Nat.add_left_comm, Nat.add_comm]

  -- Solve `s.card * s.card = a + s.card + a` for `a`.
  have h_mul : s.card * (s.card - 1) = ltPart.card * 2 := by
    have h_sub : s.card * s.card - s.card = ltPart.card + ltPart.card := by
      have h_card_total' : s.card * s.card = ltPart.card + ltPart.card + s.card := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h_card_total
      have hsub := congrArg (fun x => x - s.card) h_card_total'
      have hsimp :
          (ltPart.card + ltPart.card + s.card) - s.card = ltPart.card + ltPart.card := by
        simpa [Nat.add_assoc] using (Nat.add_sub_cancel (ltPart.card + ltPart.card) s.card)
      simpa [hsimp] using hsub
    have h_left : s.card * (s.card - 1) = s.card * s.card - s.card := by
      simpa [Nat.mul_one] using (Nat.mul_sub_left_distrib s.card s.card 1)
    have h_right : ltPart.card + ltPart.card = ltPart.card * 2 := by
      simpa using (Nat.mul_two ltPart.card).symm
    simpa [h_left, h_right] using h_sub

  have h_mul' : s.card * (s.card - 1) = ltPart.card * 2 := by
    simpa [Nat.mul_comm] using h_mul
  have h_div : s.card * (s.card - 1) / 2 = ltPart.card :=
    Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) h_mul'

  simpa [ltPart] using h_div.symm

/-! ## Minimum and maximum of a singleton -/

/--
The minimum of a singleton finset is the element itself.
-/
lemma min'_singleton' {α : Type*} [LinearOrder α] (a : α) (h : ({a} : Finset α).Nonempty) :
    ({a} : Finset α).min' h = a :=
  Finset.min'_singleton a

lemma max'_singleton' {α : Type*} [LinearOrder α] (a : α) (h : ({a} : Finset α).Nonempty) :
    ({a} : Finset α).max' h = a :=
  Finset.max'_singleton a

end ForMathlib
