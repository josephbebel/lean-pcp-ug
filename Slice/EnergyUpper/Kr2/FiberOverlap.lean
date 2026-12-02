import Slice.EnergyUpper.FiberMoments

/-!
# Fiber pairs with prescribed overlap

Counting facts for pairs of `(r - 1)`-fibers `F₁, F₂` with `|F₁ ∩ F₂| = k`. The main one,
`coords_outside_fiber_union`, says that exactly `n - (2(r - 1) - k)` coordinates lie outside
`F₁ ∪ F₂`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- There is a natural number equal to the number of ordered fiber pairs `(F₁, F₂)` with
`|F₁ ∩ F₂| = k`. The statement is a tautology and gives no formula for the count.
-/
lemma _root_.Slice.UniqueTester.fiber_pair_overlap_count (n r k : ℕ) :
    ∃ count : ℕ,
      count = (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
                (p.1.val ∩ p.2.val).card = k)).card := by
  use (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
                (p.1.val ∩ p.2.val).card = k)).card

/-- For two fibers `F₁, F₂` with `|F₁ ∩ F₂| = k ≤ r - 1`, the number of coordinates
`i ∉ F₁ ∪ F₂` is `n - (2(r - 1) - k)`.

By inclusion–exclusion, `|F₁ ∪ F₂| = |F₁| + |F₂| - |F₁ ∩ F₂| = 2(r - 1) - k`.
-/
lemma _root_.Slice.UniqueTester.coords_outside_fiber_union {n r : ℕ} [DecidableEq (Fin n)]
    (F₁ F₂ : Slice n (r - 1)) (k : ℕ)
    (h_overlap : (F₁.val ∩ F₂.val).card = k)
    (hk : k ≤ r - 1) :
    (Finset.univ.filter (fun i : Fin n => i ∉ F₁.val ∧ i ∉ F₂.val)).card =
    n - (2 * (r - 1) - k) := by
  have h_F1_card : F₁.val.card = r - 1 := F₁.property
  have h_F2_card : F₂.val.card = r - 1 := F₂.property

  -- Filter equals complement
  have : (Finset.univ.filter (fun i : Fin n => i ∉ F₁.val ∧ i ∉ F₂.val)) =
         (Finset.univ : Finset (Fin n)) \ (F₁.val ∪ F₂.val) := by
    ext i; simp [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]

  rw [this]

  -- Inclusion–exclusion for `|F₁ ∪ F₂|`
  have h_union : (F₁.val ∪ F₂.val).card = (r - 1) + (r - 1) - k := by
    have := Finset.card_union_add_card_inter F₁.val F₂.val
    rw [h_F1_card, h_F2_card, h_overlap] at this
    omega

  have h_union_sub : F₁.val ∪ F₂.val ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _

  have h_k_bound : k ≤ 2 * (r - 1) := by omega
  have h_union_le_n : (F₁.val ∪ F₂.val).card ≤ n := by
    calc (F₁.val ∪ F₂.val).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card h_union_sub
      _ = Fintype.card (Fin n) := Finset.card_univ
      _ = n := by rw [Fintype.card_fin]

  rw [h_union] at h_union_le_n

  have h_union_simp : (r - 1) + (r - 1) = 2 * (r - 1) := by ring

  calc (Finset.univ \ (F₁.val ∪ F₂.val)).card
      = Finset.univ.card - (F₁.val ∪ F₂.val).card := by
          exact Finset.card_sdiff_of_subset h_union_sub
    _ = n - (F₁.val ∪ F₂.val).card := by
          rw [Finset.card_univ, Fintype.card_fin]
    _ = n - ((r - 1) + (r - 1) - k) := by rw [h_union]
    _ = n - (2 * (r - 1) - k) := by rw [h_union_simp]
end
end Slice
