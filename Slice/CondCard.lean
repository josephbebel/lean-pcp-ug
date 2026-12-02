import Slice.Basic

/-!
# Slices containing a fixed set

For a set `A` of size `J ≤ r`, the number of `r`-slices containing `A` is `C(n-J, r-J)`.
-/

namespace Slice


/-- For `A` of size `J ≤ r`, the number of `r`-slices containing `A` is `C(n-J, r-J)`:
`S ↦ S \ A` is a bijection onto the `(r-J)`-subsets of the complement of `A`. -/
lemma slice_cond_card {n r J : ℕ} (A : Finset (Fin n)) (hA : A.card = J)
    (hJr : J ≤ r) :
    Fintype.card {S : Slice n r // A ⊆ S.1} = Nat.choose (n - J) (r - J) := by
  classical
  set Ac := Finset.univ \ A with hAc_def
  -- The complement of A in univ has card n - J
  have hAc_card : Ac.card = n - J := by
    rw [hAc_def, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp [hA]
  set target := (Ac.powersetCard (r - J)) with htarget_def
  have h_card_target : target.card = Nat.choose (n - J) (r - J) := by
    rw [htarget_def, Finset.card_powersetCard, hAc_card]
  -- Helper: disjointness between A and subsets of Ac
  have hDisj : ∀ T : Finset (Fin n), T ⊆ Ac → Disjoint A T := by
    intro T hTsub
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    have hbAc : b ∈ Ac := hTsub hb
    simp only [hAc_def, Finset.mem_sdiff, Finset.mem_univ, true_and] at hbAc
    intro heq
    rw [← heq] at hbAc
    exact hbAc ha
  -- Forward map: S ↦ S.1 \ A
  have fwd : ∀ (x : {S : Slice n r // A ⊆ S.1}), x.1.1 \ A ∈ target := by
    intro ⟨S, hSup⟩
    rw [htarget_def, Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp only [hAc_def, Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hSup, S.2, hA]
  -- Backward map: T ↦ A ∪ T
  have bwd : ∀ (x : target), (A ∪ x.1).card = r := by
    intro ⟨T, hT⟩
    have hTsub : T ⊆ Ac := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = r - J := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.card_union_of_disjoint (hDisj T hTsub), hA, hTcard]
    omega
  have bwd_sub : ∀ (x : target), A ⊆ A ∪ x.1 := fun _ => Finset.subset_union_left
  -- Build the equivalence
  let e : {S : Slice n r // A ⊆ S.1} ≃ target :=
    { toFun := fun x => ⟨x.1.1 \ A, fwd x⟩
      invFun := fun x => ⟨⟨A ∪ x.1, bwd x⟩, bwd_sub x⟩
      left_inv := fun ⟨S, hSup⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.union_sdiff_of_subset hSup
      right_inv := fun ⟨T, hT⟩ => by
        apply Subtype.ext
        have hTsub : T ⊆ Ac := (Finset.mem_powersetCard.mp hT).1
        exact Finset.union_sdiff_cancel_left (hDisj T hTsub) }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_coe, h_card_target]

/-- Filter-card form of `slice_cond_card`: the number of `S` in
`(Finset.univ : Finset (Slice n r)).filter (fun S => A ⊆ S.1)` is `C(n-J, r-J)`. -/
lemma slice_cond_card_filter {n r J : ℕ} (A : Finset (Fin n)) (hA : A.card = J)
    (hJr : J ≤ r) :
    ((Finset.univ : Finset (Slice n r)).filter (fun S => A ⊆ S.1)).card =
      Nat.choose (n - J) (r - J) := by
  simpa [Fintype.card_subtype] using (slice_cond_card (n := n) (r := r) (J := J) A hA hJr)
end Slice
