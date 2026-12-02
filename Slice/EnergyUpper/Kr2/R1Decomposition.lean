import Slice.EnergyUpper.Kr2.Symmetrize

/-!
# The first region count and position pairs

`kr2_R1_decomposition` writes the first region count `R₁ = min(p_a - 1, T₁, T₂)` as
`min(T₁, T₂)` minus a correction, and `kr2_position_count` counts the pairs `a < b` in the
complement of an `(r - 2)`-set `K`.
-/

open Finset
namespace Slice
section

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- For a triple `(K, a, b)` with `|K| = r - 2`, `a, b ∉ K` and `a < b`, there is a
`correction ≤ min T₁ T₂` with `R₁ = min T₁ T₂ - correction`, where `R₁ = min(p_a - 1, T₁, T₂)`.
The proof takes the correction to be `0` when `p_a - 1 ≥ min T₁ T₂` and `min T₁ T₂ - (p_a - 1)`
otherwise. -/
lemma _root_.Slice.UniqueTester.kr2_R1_decomposition
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r)
    (U : Finset (Slice n r)) :
    let hr_pos : 0 < r := by omega
    ∀ K : Finset (Fin n), ∀ a b : Fin n,
    ∀ (hcond : K.card = r - 2 ∧ a ∉ K ∧ b ∉ K ∧ a ≠ b ∧ a < b),
    let compK := Finset.univ \ K
    let pos := fun x : Fin n => (compK.filter (fun j => j < x)).card + 1
    let p_a := pos a
    let F₁ : Slice n (r - 1) := ⟨K ∪ {a}, by
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.1, hcond.1]
      omega⟩
    let F₂ : Slice n (r - 1) := ⟨K ∪ {b}, by
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hcond.2.2.1, hcond.1]
      omega⟩
    let T₁ := fiberCount hr_pos U F₁
    let T₂ := fiberCount hr_pos U F₂
    let R₁ := (Nat.min (p_a - 1) (Nat.min T₁ T₂) : ℝ)
    ∃ (correction : ℝ), correction ≤ (min T₁ T₂ : ℝ) ∧
      R₁ = (min T₁ T₂ : ℝ) - correction := by
  intro hr_pos K a b hcond compK pos p_a F₁ F₂ T₁ T₂ R₁
  by_cases h : p_a - 1 ≥ Nat.min T₁ T₂
  · -- Case `p_a - 1 ≥ min T₁ T₂`: `R₁ = min T₁ T₂`
    use 0
    constructor
    · simp
    · have h1 : Nat.min (p_a - 1) (Nat.min T₁ T₂) = Nat.min T₁ T₂ := by grind
      have h2 : ((Nat.min (p_a - 1) (Nat.min T₁ T₂)) : ℝ) = (Nat.min T₁ T₂ : ℝ) := by rw [h1]
      have h3 : (Nat.min T₁ T₂ : ℝ) = min (T₁ : ℝ) (T₂ : ℝ) := by simp [Nat.cast_min]
      simp only [R₁, h2, h3, sub_zero]
  · -- Case `p_a - 1 < min T₁ T₂`: `R₁ = p_a - 1`
    use (Nat.min T₁ T₂ : ℝ) - (p_a - 1 : ℝ)
    constructor
    · have : T₁.min T₂ ≥ p_a - 1 := by omega
      push_cast
      simp_all
      grind
    · have h1 : Nat.min (p_a - 1) (Nat.min T₁ T₂) = p_a - 1 := by grind
      have h2 : ((Nat.min (p_a - 1) (Nat.min T₁ T₂)) : ℝ) = (p_a - 1 : ℝ) := by
        rw [h1]
        grind
      have h3 : (Nat.min T₁ T₂ : ℝ) = min (T₁ : ℝ) (T₂ : ℝ) := by simp [Nat.cast_min]
      have hp_pos : 1 ≤ p_a := by
        unfold p_a pos
        grind
      have h4 : (p_a - 1 : ℝ) = (p_a : ℝ) - 1 := by
        grind
      simp only [R₁, h2, h3]
      rw [h4]
      ring

/--
For `|K| = r - 2`, the complement `compK` of `K` has `N + 1` elements and contains
`C(N + 1, 2) = (N + 1) N / 2` pairs `(a, b)` with `a < b`.
-/
lemma _root_.Slice.UniqueTester.kr2_position_count
    {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r) (hrn : r < n) :
    let N : ℕ := n - r + 1
    ∀ K : Finset (Fin n), K.card = r - 2 →
    let compK := Finset.univ \ K
    compK.card = N + 1 ∧
    ({p : Fin n × Fin n | p.1 ∈ compK ∧ p.2 ∈ compK ∧ p.1 ≠ p.2 ∧ p.1 < p.2} : Set (Fin n × Fin n)).ncard =
      (N + 1) * N / 2 := by
  intro N K hK
  constructor
  · -- `|compK| = N + 1`
    have h : (Finset.univ \ K).card + K.card = (Finset.univ : Finset (Fin n)).card := by
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hK] at h
    omega
  · -- The pairs `a < b` in `compK`
    have h_card : (Finset.univ \ K).card = N + 1 := by
      have h : (Finset.univ \ K).card + K.card = (Finset.univ : Finset (Fin n)).card := by
        exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      rw [hK] at h
      omega
    let compK := Finset.univ \ K
    have h_pairs_finset : {p : Fin n × Fin n | p.1 ∈ compK ∧ p.2 ∈ compK ∧ p.1 ≠ p.2 ∧ p.1 < p.2} =
      {p | p ∈ (compK ×ˢ compK : Finset (Fin n × Fin n)) ∧ p.1 < p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_product, and_assoc]
      grind
    rw [h_pairs_finset]
    have h_count : ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card = (N + 1) * N / 2 := by
      have h_product_card : (compK ×ˢ compK).card = (N + 1) * (N + 1) := by
        simp only [Finset.card_product]
        grind
      -- `compK × compK` splits into the parts `a < b`, `a = b` and `a > b`
      have h_partition : (compK ×ˢ compK) =
        ((compK ×ˢ compK).filter (fun p => p.1 < p.2)) ∪
        ((compK ×ˢ compK).filter (fun p => p.1 = p.2)) ∪
        ((compK ×ˢ compK).filter (fun p => p.2 < p.1)) := by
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
      have h_disjoint_12 : Disjoint
        ((compK ×ˢ compK).filter (fun p => p.1 < p.2))
        ((compK ×ˢ compK).filter (fun p => p.1 = p.2)) := by
        simp only [Finset.disjoint_left, Finset.mem_filter]
        intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
        omega
      have h_disjoint_23 : Disjoint
        ((compK ×ˢ compK).filter (fun p => p.1 = p.2))
        ((compK ×ˢ compK).filter (fun p => p.2 < p.1)) := by
        simp only [Finset.disjoint_left, Finset.mem_filter]
        intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
        omega
      have h_disjoint_13 : Disjoint
        ((compK ×ˢ compK).filter (fun p => p.1 < p.2))
        ((compK ×ˢ compK).filter (fun p => p.2 < p.1)) := by
        simp only [Finset.disjoint_left, Finset.mem_filter]
        intro p ⟨_hp, h1⟩ ⟨_hq, h2⟩
        omega
      have h_diag_card : ((compK ×ˢ compK).filter (fun p => p.1 = p.2)).card = N + 1 := by
        have : ((compK ×ˢ compK).filter (fun p => p.1 = p.2)) = compK.image (fun a => (a, a)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · intro ⟨⟨h1, h2⟩, heq⟩
            use p.1
            exact ⟨h1, by cases p; simp; exact heq⟩
          · intro ⟨a, ha, heq⟩
            rw [← heq]
            simp [ha]
        rw [this, Finset.card_image_of_injective]
        · exact h_card
        · intro a b hab
          cases hab
          rfl
      have h_symm : ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card =
                    ((compK ×ˢ compK).filter (fun p => p.2 < p.1)).card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ p₂ _ _ heq
          ext <;> simp at heq <;> omega
        · intro q hq
          use (q.2, q.1)
          simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
          refine ⟨⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, ?_⟩
          cases q
          simp
      have h_sum : (N + 1) * (N + 1) =
        ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card +
        (N + 1) +
        ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card := by
        calc (N + 1) * (N + 1)
          = (compK ×ˢ compK).card := h_product_card.symm
        _ = ((compK ×ˢ compK).filter (fun p => p.1 < p.2) ∪
            ((compK ×ˢ compK).filter (fun p => p.1 = p.2)) ∪
            ((compK ×ˢ compK).filter (fun p => p.2 < p.1))).card := by rw [← h_partition]
        _ = (((compK ×ˢ compK).filter (fun p => p.1 < p.2)) ∪
            ((compK ×ˢ compK).filter (fun p => p.1 = p.2))).card +
            ((compK ×ˢ compK).filter (fun p => p.2 < p.1)).card := by
              rw [Finset.card_union_of_disjoint]
              simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_filter]
              intro p hp
              omega
        _ = ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card +
            ((compK ×ˢ compK).filter (fun p => p.1 = p.2)).card +
            ((compK ×ˢ compK).filter (fun p => p.2 < p.1)).card := by
              rw [Finset.card_union_of_disjoint h_disjoint_12]
        _ = ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card +
            (N + 1) +
            ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card := by rw [h_diag_card, h_symm]
      have h_eq : 2 * ((compK ×ˢ compK).filter (fun p => p.1 < p.2)).card = (N + 1) * N := by grind
      omega
    have : {p | p ∈ compK ×ˢ compK ∧ p.1 < p.2} = (↑((compK ×ˢ compK).filter (fun q => q.1 < q.2)) : Set (Fin n × Fin n)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    rw [this, Set.ncard_coe_finset]
    exact h_count

end
end Slice
