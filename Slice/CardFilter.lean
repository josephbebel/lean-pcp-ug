import Slice.Basic

/-!
# Counting coordinates inside and outside a slice

For `S : Slice n r`, the number of coordinates in `S` other than a given `a ∈ S` is `r - 1`, and
the number of coordinates outside `S` other than a given `b ∉ S` is `n - r - 1`.
-/

namespace Slice


/-- The number of coordinates `i ∈ S` with `i ≠ a` is `r - 1`, when `a ∈ S`. -/
lemma card_filter_in_ne (S : Slice n r) (a : Fin n) (ha : a ∈ S.val) :
    (Finset.univ.filter (fun i => i ∈ S.val ∧ i ≠ a)).card = r - 1 := by
  have h_eq : Finset.univ.filter (fun i => i ∈ S.val ∧ i ≠ a) = S.val.erase a := by
    ext i
    simp [Finset.mem_erase]
    constructor
    · intro ⟨hi_in, hi_ne⟩
      exact ⟨hi_ne, hi_in⟩
    · intro ⟨hi_ne, hi_in⟩
      exact ⟨hi_in, hi_ne⟩
  rw [h_eq, Finset.card_erase_of_mem ha, S.property]

/-- The number of coordinates `i ∉ S` with `i ≠ b` is `n - r - 1`, when `b ∉ S`. -/
lemma card_filter_out_ne (S : Slice n r) (b : Fin n) (hb : b ∉ S.val) :
    (Finset.univ.filter (fun i => i ∉ S.val ∧ i ≠ b)).card = n - r - 1 := by
  let compl_S := Finset.univ \ S.val
  have hb_in_compl : b ∈ compl_S := by
    simp only [compl_S, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hb
  have h_card_compl : compl_S.card = n - r := by
    have h_sub : S.val ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset h_sub, Finset.card_univ, Fintype.card_fin, S.property]
  have h_eq : Finset.univ.filter (fun i => i ∉ S.val ∧ i ≠ b) = compl_S.erase b := by
    ext i
    simp [compl_S, Finset.mem_erase, Finset.mem_sdiff]
    tauto
  rw [h_eq, Finset.card_erase_of_mem hb_in_compl, h_card_compl]
end Slice
