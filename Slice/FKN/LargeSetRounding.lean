import Slice.FKN.ConditionalRounding

/-!
# Complementing a large marked set on a fibre

This file proves the transform behind Corollary 4.9 of Filmus, *Friedgut–Kalai–Naor theorem for
slices of the Boolean cube*, on a fibre `T ∩ B = W`. A marked set `S` occupying more than half of
the coordinates outside `B` is replaced by its complement `C = (B ∪ S)ᶜ` outside `B`, and the
Boolean function `F` by `1 - F`; the mean-square error is unchanged, with the affine constant
adjusted by an amount depending on `k`, `m` and `|W|`. This is used in Case 2 of the large-error
argument.
-/

noncomputable section

namespace Slice.FKN

/-- `(B ∪ S)ᶜ`, the coordinates outside both the conditioning set `B` and the marked set `S`. -/
def sliceLargeComplement {n : ℕ} (B S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (B ∪ S)

/-- For disjoint `B` and `S`, `|(B ∪ S)ᶜ| = n - |B| - |S|`. -/
theorem card_sliceLargeComplement {n : ℕ} (B S : Finset (Fin n))
    (hBS : Disjoint B S) :
    (sliceLargeComplement B S).card = n - B.card - S.card := by
  rw [sliceLargeComplement, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hBS]
  simp
  omega

/-- `B` is disjoint from `(B ∪ S)ᶜ`. -/
theorem disjoint_sliceLargeComplement_left {n : ℕ} (B S : Finset (Fin n)) :
    Disjoint B (sliceLargeComplement B S) := by
  rw [Finset.disjoint_left]
  intro x hxB hxC
  exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left S hxB)

/-- On the fibre `T ∩ B = W`, with `S` disjoint from `B`,
`|T ∩ S| + |T ∩ (B ∪ S)ᶜ| = k - |W|`. -/
theorem inter_card_add_largeComplement_card_eq_sub
    {n k : ℕ} (B W S : Finset (Fin n)) (hBS : Disjoint B S)
    (T : Slice n k) (hT : T ∈ sliceFixedIntersectionFiber B W) :
    (T.val ∩ S).card + (T.val ∩ sliceLargeComplement B S).card = k - W.card := by
  have hTB : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
  have hinsideDisjoint : Disjoint (T.val ∩ B) (T.val ∩ S) :=
    hBS.mono Finset.inter_subset_right Finset.inter_subset_right
  have hinsideCard :
      (T.val ∩ (B ∪ S)).card = W.card + (T.val ∩ S).card := by
    rw [Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint hinsideDisjoint, hTB]
  have houtside :
      T.val ∩ sliceLargeComplement B S = T.val \ (B ∪ S) := by
    ext x
    simp [sliceLargeComplement]
  have hsplit := Finset.card_inter_add_card_sdiff T.val (B ∪ S)
  rw [hinsideCard, T.property] at hsplit
  rw [houtside]
  omega

/-- If `S` is disjoint from `B` and occupies more than half of the `n - |B|` coordinates outside
`B`, then `|(B ∪ S)ᶜ| ≤ (n - |B|)/2`. -/
theorem card_sliceLargeComplement_le_half
    {n : ℕ} (B S : Finset (Fin n)) (hBS : Disjoint B S)
    (hlarge : (n - B.card) / 2 < S.card) :
    (sliceLargeComplement B S).card ≤ (n - B.card) / 2 := by
  rw [card_sliceLargeComplement B S hBS]
  have hunionCard : B.card + S.card ≤ n := by
    have hle := Finset.card_le_univ (B ∪ S)
    rw [Finset.card_union_of_disjoint hBS] at hle
    simpa only [Fintype.card_fin] using hle
  omega

/-- The square transform of Filmus Corollary 4.9 on the fibre `T ∩ B = W`. With
`C = (B ∪ S)ᶜ`, the expressions `F - (|T ∩ S| - |W| + m)` and
`(1 - F) - |T ∩ C| - (1 - k - m + 2|W|)` are negatives of each other on the fibre, so their
mean squares over the fibre agree. -/
theorem avgOn_largeSet_signedError_eq_complementError
    {n k : ℕ} (B W S : Finset (Fin n)) (hBS : Disjoint B S)
    (F : Slice n k → ℝ) (m : ℝ) :
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
      (F T - (((T.val ∩ S).card : ℝ) - (W.card : ℝ) + m)) ^ 2) =
    Probability.avgOn (sliceFixedIntersectionFiber (k := k) B W) (fun T =>
      ((1 - F T) - ((T.val ∩ sliceLargeComplement B S).card : ℝ) -
        (1 - (k : ℝ) - m + 2 * (W.card : ℝ))) ^ 2) := by
  classical
  unfold Probability.avgOn
  split_ifs with hfiber
  · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro T hT
    have hcount := inter_card_add_largeComplement_card_eq_sub B W S hBS T hT
    have hTB : T.val ∩ B = W := (Finset.mem_filter.mp hT).2
    have hWk : W.card ≤ k := by
      have hle := Finset.card_le_card (Finset.inter_subset_left : T.val ∩ B ⊆ T.val)
      rw [hTB, T.property] at hle
      exact hle
    have hcountReal :
        ((T.val ∩ S).card : ℝ) +
            ((T.val ∩ sliceLargeComplement B S).card : ℝ) =
          (k : ℝ) - (W.card : ℝ) := by
      rw [← Nat.cast_add, hcount, Nat.cast_sub hWk]
    have hlinear :
        (1 - F T) - ((T.val ∩ sliceLargeComplement B S).card : ℝ) -
            (1 - (k : ℝ) - m + 2 * (W.card : ℝ)) =
          -(F T - (((T.val ∩ S).card : ℝ) - (W.card : ℝ) + m)) := by
      nlinarith [hcountReal]
    rw [hlinear]
    ring

end Slice.FKN
