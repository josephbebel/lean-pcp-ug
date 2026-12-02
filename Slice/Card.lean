import Probability.Average.Basic
import Slice.Basic

/-!
# Cardinalities of Johnson slices

Binomial counts for the Johnson slice `Ω(n,m)`: its cardinality, the identity
`|Ω(n, m-1)| * (n - (m-1)) = m * |Ω(n, m)|`, and the number of slices containing or
avoiding one or two given coordinates.
-/

namespace Slice


/-- `|Ω(n, m-1)| * (n - (m-1)) = m * |Ω(n, m)|` for `0 < m`. -/
lemma slice_card_mul_identity (hm : 0 < m) :
    Fintype.card (Slice n (m - 1)) * (n - (m - 1)) = m * Fintype.card (Slice n m) := by
  have h1 : Fintype.card (Slice n (m - 1)) = Nat.choose n (m - 1) := by
    rw [Fintype.card_finset_len]
    simp [Fintype.card_fin]
  have h2 : Fintype.card (Slice n m) = Nat.choose n m := by
    rw [Fintype.card_finset_len]
    simp [Fintype.card_fin]

  rw [h1, h2]

  -- Both sides equal `C(n-1, m-1) * n`, by `Nat.choose_mul_succ_eq` and
  -- `Probability.choose_mul_eq_of_pos`.

  by_cases hn : m ≤ n
  · -- Case `m ≤ n`
    by_cases hn_pos : 0 < n
    · -- Case `0 < n`
      have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm

      have eq1 := Nat.choose_mul_succ_eq (n - 1) (m - 1)
      simp only [hn_sub] at eq1

      have eq2 := Probability.choose_mul_eq_of_pos hn_pos hm
      rw [mul_comm] at eq2

      rw [← eq1, eq2, mul_comm]
    · -- `n = 0` contradicts `0 < m ≤ n`
      omega
  · -- Case `n < m`: both sides are `0`
    push Not at hn
    have h_n_lt_r : n < m := hn
    have h_r : Nat.choose n m = 0 := Nat.choose_eq_zero_of_lt h_n_lt_r
    -- Either `n < m - 1`, so `C(n, m-1) = 0`, or `n = m - 1`, so `n - (m-1) = 0`
    by_cases h_case : n < m - 1
    · -- `n < m - 1`
      have h_l : Nat.choose n (m - 1) = 0 := Nat.choose_eq_zero_of_lt h_case
      simp [h_l, h_r]
    · -- `n = m - 1`
      push Not at h_case
      have h_n_eq : n = m - 1 := by omega
      rw [h_n_eq]
      have lhs_zero : (m - 1) - (m - 1) = 0 := Nat.sub_self (m - 1)
      have rhs_choose_zero : Nat.choose (m - 1) m = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      rw [lhs_zero, rhs_choose_zero]
      simp

/-- Cardinality of the Johnson slice `Ω(n,r)` equals the binomial coefficient `C(n,r)`. -/
lemma slice_card_eq_choose : Fintype.card (Slice n r) = Nat.choose n r := by
  rw [Fintype.card_finset_len]
  simp [Fintype.card_fin]

/-- The number of `(r-1)`-slices not containing coordinate `i` is `C(n-1, r-1)`, independent
of `i`. -/
lemma card_fibers_not_containing (i : Fin n) :
    ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.val)).card =
    Nat.choose (n - 1) (r - 1) := by
  classical
  -- Strategy: (r-1)-subsets not containing i are exactly (r-1)-subsets of (Fin n \ {i})
  -- This set has cardinality n-1, so the answer is C(n-1, r-1)

  have h_card_complement : (Finset.univ : Finset (Fin n)).card = n := by
    simp [Fintype.card_fin]
  have h_card_minus_one : ((Finset.univ : Finset (Fin n)) \ {i}).card = n - 1 := by
    have : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
    rw [Finset.card_sdiff_of_subset this]
    simp [h_card_complement]

  -- Bijection between `(r-1)`-slices avoiding `i` and `(r-1)`-subsets of `univ \ {i}`
  have h_bij : ((Finset.univ : Finset (Slice n (r - 1))).filter (fun F => i ∉ F.val)).card =
               (Finset.powersetCard (r - 1) ((Finset.univ : Finset (Fin n)) \ {i})).card := by
    apply Finset.card_bij (fun F hF => F.val)
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      simp only [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and]
        intro h_eq
        subst h_eq
        exact hF hx
      · exact F.property
    -- Injectivity
    · intro F₁ hF₁ F₂ hF₂ h_eq
      exact Subtype.ext h_eq
    -- Surjectivity
    · intro s hs
      simp only [Finset.mem_powersetCard] at hs
      refine ⟨⟨s, hs.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h_mem
      have : i ∈ (Finset.univ : Finset (Fin n)) \ {i} := hs.1 h_mem
      simp at this

  rw [h_bij]
  rw [Finset.card_powersetCard]
  rw [h_card_minus_one]

/-- For `0 < m`, the number of `m`-slices containing coordinate `i` is `C(n-1, m-1)`. -/
lemma card_slices_containing (hm : 0 < m) (i : Fin n) :
    ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card =
    Nat.choose (n - 1) (m - 1) := by
  classical

  have h_card_complement : (Finset.univ : Finset (Fin n)).card = n := by
    simp [Fintype.card_fin]
  have h_card_minus_one : ((Finset.univ : Finset (Fin n)) \ {i}).card = n - 1 := by
    have : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
    rw [Finset.card_sdiff_of_subset this]
    simp [h_card_complement]

  -- `Slice.card_filter_mem`: the slices containing `i` correspond to the `(m-1)`-subsets
  -- of `univ \ {i}`
  calc ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card
      = (Finset.powersetCard (m - 1) ((Finset.univ : Finset (Fin n)) \ {i})).card := by
        exact Slice.card_filter_mem i hm
    _ = Nat.choose ((Finset.univ : Finset (Fin n)) \ {i}).card (m - 1) := by
        exact Finset.card_powersetCard (m - 1) _
    _ = Nat.choose (n - 1) (m - 1) := by
        rw [h_card_minus_one]

/--
**Cardinality of slices not containing a given element.**

For `m < n`, the number of `m`-subsets of `Fin n` that do not contain a given element `i` is
`C(n-1, m)`. The proof subtracts the count `card_slices_containing` from `C(n, m)` and applies
Pascal's rule.
-/
lemma card_slices_not_containing (hmn : m < n) (i : Fin n) :
    ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∉ S.1)).card =
    Nat.choose (n - 1) m := by
  classical
  have h_card_complement : (Finset.univ : Finset (Fin n)).card = n := by
    simp [Fintype.card_fin]
  have h_card_minus_one : ((Finset.univ : Finset (Fin n)) \ {i}).card = n - 1 := by
    have : ({i} : Finset (Fin n)) ⊆ Finset.univ := by simp
    rw [Finset.card_sdiff_of_subset this]
    simp [h_card_complement]
  -- Complement counting: not containing = total - containing
  have h_total : (Finset.univ : Finset (Slice n m)).card = Nat.choose n m := by
    simp [Fintype.card_finset_len]
  -- Handle m = 0 case separately
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · -- The only `0`-slice is `∅`, which does not contain `i`
    subst hm0
    have h_filter_eq : (Finset.univ : Finset (Slice n 0)).filter (fun S => i ∉ S.1) = Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        have hcard : S.1.card = 0 := S.2
        rw [Finset.card_eq_zero] at hcard
        rw [hcard]
        exact Finset.notMem_empty i
    rw [h_filter_eq, h_total, Nat.choose_zero_right, Nat.choose_zero_right]
  have h_containing : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card =
      Nat.choose (n - 1) (m - 1) := card_slices_containing hm_pos i
  -- Use disjoint union: univ = containing ∪ not_containing
  have h_disjoint : Disjoint
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1))
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∉ S.1)) := by
    simp only [Finset.disjoint_filter]
    intro S _ hi hni
    exact hni hi
  have h_union : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)) ∪
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∉ S.1)) = Finset.univ := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_card_sum : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card +
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∉ S.1)).card =
      (Finset.univ : Finset (Slice n m)).card := by
    rw [← Finset.card_union_of_disjoint h_disjoint, h_union]
  -- Pascal's rule: `C(n, m) = C(n-1, m-1) + C(n-1, m)`
  rw [h_total, h_containing] at h_card_sum
  have h_pascal : Nat.choose n m = Nat.choose (n - 1) (m - 1) + Nat.choose (n - 1) m := by
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le hm_pos (le_of_lt hmn)
    have h' := Nat.choose_succ_succ (n - 1) (m - 1)
    have hn_eq : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hn_pos
    have hm_eq : (m - 1).succ = m := Nat.succ_pred_eq_of_pos hm_pos
    rw [hn_eq, hm_eq] at h'
    exact h'
  omega


/--
For `1 < m` and distinct coordinates `i ≠ j`, the number of `m`-slices containing both `i` and
`j` is `C(n-2, m-2)`.

The proof is a bijection `S ↦ S \ {i, j}` with the `(m-2)`-subsets of `Fin n \ {i, j}`, as in
`card_slices_containing`.
-/
lemma card_slices_containing_pair (hm : 1 < m) (i j : Fin n) (hij : i ≠ j) :
    ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1 ∧ j ∈ S.1)).card =
    Nat.choose (n - 2) (m - 2) := by
  classical

  -- First, show that card (univ \ {i, j}) = n - 2
  have h_card_complement : (Finset.univ : Finset (Fin n)).card = n := by
    simp [Fintype.card_fin]
  have h_card_pair : ({i, j} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hij]
  have h_card_minus_two : ((Finset.univ : Finset (Fin n)) \ {i, j}).card = n - 2 := by
    have : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := by simp
    rw [Finset.card_sdiff_of_subset this, h_card_complement, h_card_pair]

  -- Bijection `S ↦ S \ {i, j}` with the `(m-2)`-subsets of `univ \ {i, j}`
  have h_bij : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1 ∧ j ∈ S.1)).card =
      (Finset.powersetCard (m - 2) ((Finset.univ : Finset (Fin n)) \ {i, j})).card := by
    apply Finset.card_bij (fun S hS => S.val \ {i, j})
    · intro S hS
      rw [Finset.mem_filter] at hS
      simp only [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · have hi : i ∈ S.val := hS.2.1
        have hj : j ∈ S.val := hS.2.2
        have h_subset : {i, j} ⊆ S.val := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hi
          · exact hj
        rw [Finset.card_sdiff_of_subset h_subset, S.property, h_card_pair]
    · -- Injectivity
      intro S₁ hS₁ S₂ hS₂ h_eq
      rw [Finset.mem_filter] at hS₁ hS₂
      apply Subtype.ext
      ext x
      by_cases hxi : x = i
      · subst hxi; simp [hS₁.2.1, hS₂.2.1]
      by_cases hxj : x = j
      · subst hxj; simp [hS₁.2.2, hS₂.2.2]
      · have : x ∈ S₁.val \ {i, j} ↔ x ∈ S₂.val \ {i, j} := by rw [h_eq]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
        tauto
    · -- Surjectivity: `T ↦ insert i (insert j T)`
      intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have h_i_notin : i ∉ T := by
        intro hi
        have := hT.1 hi
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
        tauto
      have h_j_notin : j ∉ T := by
        intro hj
        have := hT.1 hj
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
        tauto
      have h_card : (insert i (insert j T)).card = m := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem h_j_notin, hT.2]
        · omega
        · intro h
          simp only [Finset.mem_insert] at h
          rcases h with rfl | hi
          · exact hij rfl
          · exact h_i_notin hi
      use ⟨insert i (insert j T), h_card⟩
      constructor
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          rcases h1 with rfl | rfl | hx
          · simp at h2
          · simp at h2
          · exact hx
        · intro hx
          constructor
          · right; right; exact hx
          · push Not
            exact ⟨fun h => h_i_notin (h ▸ hx), fun h => h_j_notin (h ▸ hx)⟩
      · rw [Finset.mem_filter]
        constructor
        · exact Finset.mem_univ _
        · constructor
          · exact Finset.mem_insert_self i _
          · apply Finset.mem_insert_of_mem
            exact Finset.mem_insert_self j T

  calc ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1 ∧ j ∈ S.1)).card
      = (Finset.powersetCard (m - 2) ((Finset.univ : Finset (Fin n)) \ {i, j})).card := h_bij
    _ = Nat.choose ((Finset.univ : Finset (Fin n)) \ {i, j}).card (m - 2) :=
        Finset.card_powersetCard (m - 2) _
    _ = Nat.choose (n - 2) (m - 2) := by rw [h_card_minus_two]
end Slice
