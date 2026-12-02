import Slice.Fourier.Monomial.LexOrder

/-!
# Slices with small extras

A subset `I` with `min(I) ≥ k - d` extends to a slice `S = I ∪ extras` whose extra elements are
all smaller than `min(I)` (`exists_slice_with_small_extra`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- If `min I ≥ k - d` (when `I` is nonempty), some slice `S ⊇ I` has every element of `S \ I`
below every element of `I`: there are `min I ≥ k - d` elements below `min I`. -/
lemma exists_slice_with_small_extra (m k d : ℕ) (_hk : 0 < k) (hkm : k < m) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d)
    (hI_min_large : ∀ (hne : I.Nonempty), (I.min' hne).val ≥ k - d) :
    ∃ S : Slice m k, I ⊆ S.val ∧ (∀ x ∈ S.val \ I, ∀ y ∈ I, x < y) := by
  classical
  -- `d = 0`: any slice works.
  by_cases hd0 : d = 0
  · subst hd0
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI
    have h_bound : k ≤ Fintype.card (Fin m) := by simp; omega
    obtain ⟨S_val, _, hS_card⟩ := Finset.exists_subset_card_eq h_bound
    refine ⟨⟨S_val, hS_card⟩, ?_, ?_⟩
    · simp [hI_empty]
    · intro x _ y hy; simp [hI_empty] at hy

  -- `d ≥ 1`: take `k - d` of the `min I` elements below `min I`.
  push Not at hd0
  have hI_nonempty : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    rw [h_empty, Finset.card_empty] at hI
    exact hd0 hI.symm

  let minI := I.min' hI_nonempty

  have h_minI_bound : minI.val ≥ k - d := hI_min_large hI_nonempty

  let below_minI := (Finset.univ : Finset (Fin m)).filter (fun x => x < minI)

  have h_below_card : below_minI.card = minI.val := by
    have h_eq : below_minI = Finset.Iio minI := by
      ext x
      simp only [below_minI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rw [h_eq, Fin.card_Iio]

  have h_enough : k - d ≤ below_minI.card := by
    rw [h_below_card]
    exact h_minI_bound

  obtain ⟨extra, h_extra_sub, h_extra_card⟩ := Finset.exists_subset_card_eq h_enough

  let S_val := I ∪ extra

  have h_disj : Disjoint I extra := by
    rw [Finset.disjoint_left]
    intro a ha ha_extra
    have h_a_below : a ∈ below_minI := h_extra_sub ha_extra
    simp only [below_minI, Finset.mem_filter] at h_a_below
    have h_a_lt : a < minI := h_a_below.2
    have h_a_ge : minI ≤ a := I.min'_le a ha
    exact not_lt.mpr h_a_ge h_a_lt

  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj, hI, h_extra_card]
    omega

  let S : Slice m k := ⟨S_val, hS_card⟩

  refine ⟨S, ?_, ?_⟩
  · exact Finset.subset_union_left
  · intro x hx y hy
    simp only [Finset.mem_sdiff] at hx
    obtain ⟨hx_in, hx_not_I⟩ := hx
    have hx_union : x ∈ I ∪ extra := hx_in
    rw [Finset.mem_union] at hx_union
    rcases hx_union with hx_I | hx_extra
    · exact (hx_not_I hx_I).elim
    · have h_x_below : x ∈ below_minI := h_extra_sub hx_extra
      simp only [below_minI, Finset.mem_filter] at h_x_below
      have h_x_lt_minI : x < minI := h_x_below.2
      have h_y_ge_minI : minI ≤ y := I.min'_le y hy
      exact lt_of_lt_of_le h_x_lt_minI h_y_ge_minI

end Slice.Fourier
