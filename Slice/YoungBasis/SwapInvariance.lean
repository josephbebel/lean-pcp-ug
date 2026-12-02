import Slice.YoungBasis.Swap
import Slice.Harmonic.L2Orthogonality
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Orthogonality of Young-basis products via a swap involution

If some pair `(a_j, b_j)` of the matching of `A` with `B` lies outside `A' ∪ B'`, then exchanging
the coordinates `a_j` and `b_j` negates the slice restriction of `chiAB A B`
(`restrictSlice_chiAB_swap_pair_eq_neg`) and fixes that of `chiAB A' B'`
(`restrictSlice_chiAB_swap_outside_eq_self`), so their inner product on the slice is zero
(`sliceInner_chiAB_eq_zero_of_pair_outside`). Such a pair exists whenever
`|(A ∪ B) ∩ (A' ∪ B')| < |A|`, which gives `sliceInner_chiAB_eq_zero_of_union_card_inter_lt`.
-/

section SwapInvariance

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- If `(A ∪ B) ∩ C` has fewer than `|A|` elements, then some pair `(a_j, b_j)` of the sorted
matching of the disjoint sets `A`, `B` has both elements outside `C`. -/
lemma exists_pair_outside_of_card_inter_lt {A B C : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (hcard_inter : ((A ∪ B) ∩ C).card < A.card) :
    ∃ j : Fin A.card,
      A.orderEmbOfFin rfl j ∉ C ∧ B.orderEmbOfFin hcard.symm j ∉ C := by
  classical
  by_contra hno
  have hcover :
      ∀ j : Fin A.card,
        A.orderEmbOfFin rfl j ∈ C ∨ B.orderEmbOfFin hcard.symm j ∈ C := by
    intro j
    by_cases ha : A.orderEmbOfFin rfl j ∈ C
    · exact Or.inl ha
    · by_cases hb : B.orderEmbOfFin hcard.symm j ∈ C
      · exact Or.inr hb
      · exact (hno ⟨j, ha, hb⟩).elim
  -- Define an injective choice from each pair into `(A ∪ B) ∩ C`.
  let f : Fin A.card → Fin n :=
    fun j => if h : A.orderEmbOfFin rfl j ∈ C then A.orderEmbOfFin rfl j
      else B.orderEmbOfFin hcard.symm j
  have hf_mem : ∀ j : Fin A.card, f j ∈ (A ∪ B) ∩ C := by
    intro j
    by_cases ha : A.orderEmbOfFin rfl j ∈ C
    · have hA : A.orderEmbOfFin rfl j ∈ A := Finset.orderEmbOfFin_mem A rfl j
      simp [f, ha, hA, Finset.mem_union, Finset.mem_inter]
    · have hb : B.orderEmbOfFin hcard.symm j ∈ C := by
        cases hcover j with
        | inl h => cases ha h
        | inr h => exact h
      have hB : B.orderEmbOfFin hcard.symm j ∈ B := Finset.orderEmbOfFin_mem B hcard.symm j
      simp [f, ha, hb, hB, Finset.mem_union, Finset.mem_inter]
  have hf_inj : Function.Injective f := by
    intro i j hfj
    by_cases hi : A.orderEmbOfFin rfl i ∈ C
    · have hfi : f i = A.orderEmbOfFin rfl i := by simp [f, hi]
      by_cases hj : A.orderEmbOfFin rfl j ∈ C
      · have hfj' : f j = A.orderEmbOfFin rfl j := by simp [f, hj]
        have : A.orderEmbOfFin rfl i = A.orderEmbOfFin rfl j := by
          simpa [hfi, hfj'] using hfj
        exact (A.orderEmbOfFin rfl).injective this
      · have hfj' : f j = B.orderEmbOfFin hcard.symm j := by simp [f, hj]
        have hmemA : A.orderEmbOfFin rfl i ∈ A := Finset.orderEmbOfFin_mem A rfl i
        have hmemB : B.orderEmbOfFin hcard.symm j ∈ B := Finset.orderEmbOfFin_mem B hcard.symm j
        have hEq : A.orderEmbOfFin rfl i = B.orderEmbOfFin hcard.symm j := by
          simp [hfi, hfj'] at hfj
          exact hfj
        have hmemB' : A.orderEmbOfFin rfl i ∈ B := by
          have hmemB' := hmemB
          rw [← hEq] at hmemB'
          exact hmemB'
        exact False.elim ((Finset.disjoint_left.mp hdisj) hmemA hmemB')
    · have hfi : f i = B.orderEmbOfFin hcard.symm i := by simp [f, hi]
      by_cases hj : A.orderEmbOfFin rfl j ∈ C
      · have hfj' : f j = A.orderEmbOfFin rfl j := by simp [f, hj]
        have hmemA : A.orderEmbOfFin rfl j ∈ A := Finset.orderEmbOfFin_mem A rfl j
        have hmemB : B.orderEmbOfFin hcard.symm i ∈ B := Finset.orderEmbOfFin_mem B hcard.symm i
        have hEq : A.orderEmbOfFin rfl j = B.orderEmbOfFin hcard.symm i := by
          simp [hfi, hfj'] at hfj
          exact hfj.symm
        have hmemB' : A.orderEmbOfFin rfl j ∈ B := by
          have hmemB' := hmemB
          rw [← hEq] at hmemB'
          exact hmemB'
        exact False.elim ((Finset.disjoint_left.mp hdisj) hmemA hmemB')
      · have hfj' : f j = B.orderEmbOfFin hcard.symm j := by simp [f, hj]
        have : B.orderEmbOfFin hcard.symm i = B.orderEmbOfFin hcard.symm j := by
          simpa [hfi, hfj'] using hfj
        exact (B.orderEmbOfFin hcard.symm).injective this
  have hcard_image :
      (Finset.image f (Finset.univ : Finset (Fin A.card))).card = A.card := by
    simpa using
      (Finset.card_image_of_injective (f := f) (s := (Finset.univ : Finset (Fin A.card))) hf_inj)
  have hsubset :
      Finset.image f (Finset.univ : Finset (Fin A.card)) ⊆ (A ∪ B) ∩ C := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
    exact hf_mem j
  have hle : A.card ≤ ((A ∪ B) ∩ C).card := by
    have hcard_le := Finset.card_le_card hsubset
    simpa [hcard_image] using hcard_le
  exact (not_lt_of_ge hle) hcard_inter

lemma exists_pair_outside_of_union_card_inter_lt {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hcard_inter : ((A ∪ B) ∩ (A' ∪ B')).card < A.card) :
    ∃ j : Fin A.card,
      A.orderEmbOfFin rfl j ∉ A' ∪ B' ∧ B.orderEmbOfFin hcard.symm j ∉ A' ∪ B' := by
  simpa using
    (exists_pair_outside_of_card_inter_lt (n := n) (A := A) (B := B) (C := A' ∪ B')
      hcard hdisj hcard_inter)

lemma swapFinset_eq_of_not_mem {a b : Fin n} {S : Finset (Fin n)}
    (haS : a ∉ S) (hbS : b ∉ S) :
    YoungBasis.swapFinset (n := n) a b S = S := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  apply Finset.ext
  intro x
  by_cases hxa : x = a
  · subst hxa
    simp [haS, hbS]
  by_cases hxb : x = b
  · subst hxb
    simp [haS, hbS]
  -- For x ≠ a,b, membership is preserved.
  have hswap : Equiv.swap a b x = x := by
    simp [Equiv.swap_apply_def, hxa, hxb]
  constructor
  · intro hx
    have : (Equiv.swap a b x) ∈ S :=
      (YoungBasis.mem_swapFinset_iff (n := n) a b x S).1 hx
    simpa [hswap] using this
  · intro hx
    have : (Equiv.swap a b x) ∈ S := by
      simpa [hswap] using hx
    exact (YoungBasis.mem_swapFinset_iff (n := n) a b x S).2 this

/-- Exchanging two points `a`, `b` outside `A ∪ B` does not change the coefficients of
`chiAB A B`. -/
lemma chiAB_coeff_swap_outside {A B S : Finset (Fin n)} (hcard : A.card = B.card)
    {a b : Fin n} (ha : a ∉ A ∪ B) (hb : b ∉ A ∪ B) :
    YoungBasis.chiAB_coeff (n := n) A B
        (YoungBasis.swapFinset (n := n) a b S) =
      YoungBasis.chiAB_coeff (n := n) A B S := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  by_cases hcond : YoungBasis.chiABCond (n := n) A B hcard S
  · -- If `S` satisfies the condition, then `S ⊆ A ∪ B`, so `a,b ∉ S`.
    have hsub : S ⊆ A ∪ B := hcond.2.1
    have haS : a ∉ S := by
      intro haS
      exact ha (hsub haS)
    have hbS : b ∉ S := by
      intro hbS
      exact hb (hsub hbS)
    have hswap : YoungBasis.swapFinset (n := n) a b S = S :=
      swapFinset_eq_of_not_mem (n := n) haS hbS
    simp [hswap]
  · -- If `S` fails the condition, so does its swap (since `a,b` are outside `A∪B`).
    have hcond' :
        ¬ YoungBasis.chiABCond (n := n) A B hcard
            (YoungBasis.swapFinset (n := n) a b S) := by
      intro h
      -- From `h`, we get that the swapped set is contained in `A ∪ B`,
      -- hence contains neither `a` nor `b`, so `swap` is the identity and `hcond` holds.
      have hsub :
          YoungBasis.swapFinset (n := n) a b S ⊆ A ∪ B :=
        h.2.1
      have haS : a ∉ YoungBasis.swapFinset (n := n) a b S := by
        intro haS
        exact ha (hsub haS)
      have hbS : b ∉ YoungBasis.swapFinset (n := n) a b S := by
        intro hbS
        exact hb (hsub hbS)
      have hbS' : b ∉ S := by
        intro hbS'
        have : a ∈ YoungBasis.swapFinset (n := n) a b S :=
          (YoungBasis.mem_swapFinset_left_iff (n := n) (a := a) (b := b) (S := S)).2 hbS'
        exact haS this
      have haS' : a ∉ S := by
        intro haS'
        have : b ∈ YoungBasis.swapFinset (n := n) a b S :=
          (YoungBasis.mem_swapFinset_right_iff (n := n) (a := a) (b := b) (S := S)).2 haS'
        exact hbS this
      have hswap : YoungBasis.swapFinset (n := n) a b S = S :=
        swapFinset_eq_of_not_mem (n := n) haS' hbS'
      have hcondS : YoungBasis.chiABCond (n := n) A B hcard S := by
        simpa [hswap] using h
      exact hcond hcondS
    have hzero :
        YoungBasis.chiAB_coeff (n := n) A B S = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B) (S := S)
        hcard hcond
    have hzero' :
        YoungBasis.chiAB_coeff (n := n) A B
            (YoungBasis.swapFinset (n := n) a b S) = 0 :=
      YoungBasis.chiAB_coeff_eq_zero_of_not_chiABCond (n := n) (A := A) (B := B)
        (S := YoungBasis.swapFinset (n := n) a b S) hcard hcond'
    simp [hzero, hzero']

/-- Permuting the variables of `chiAB A B` by a transposition of two points outside `A ∪ B` leaves
it unchanged. -/
lemma chiAB_permute_swap_outside_eq_self {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {a b : Fin n} (ha : a ∉ A ∪ B) (hb : b ∉ A ∪ B) :
    MultilinearPoly.permute (Equiv.swap a b) (YoungBasis.chiAB (n := n) A B) =
      YoungBasis.chiAB (n := n) A B := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst
  ext S
  -- `swap` is its own inverse; `image σ.symm` is `swapFinset`.
  have hsymm : (Equiv.swap a b)⁻¹ = Equiv.swap a b := by
    ext x
    simp [Equiv.swap_apply_def]
  have hcoeff :
      YoungBasis.chiAB_coeff (n := n) A B
          (YoungBasis.swapFinset (n := n) a b S) =
        YoungBasis.chiAB_coeff (n := n) A B S :=
    chiAB_coeff_swap_outside (n := n) (A := A) (B := B) (S := S) hcard ha hb
  simpa [MultilinearPoly.coeff_permute, YoungBasis.chiAB, YoungBasis.swapFinset, hsymm] using hcoeff

/-- The slice restriction of `chiAB A B` is invariant under exchanging two coordinates outside
`A ∪ B`. -/
lemma restrictSlice_chiAB_swap_outside_eq_self {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {a b : Fin n} (ha : a ∉ A ∪ B) (hb : b ∉ A ∪ B) (S : Slice n r) :
    restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
        (YoungBasis.swapSlice (n := n) (r := r) a b S) =
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S := by
  -- Use the permutation action on `restrictSlice` and the invariance of `chiAB`.
  have hperm :=
    restrictSlice_swapSlice_eq_permute (n := n) (r := r)
      (p := YoungBasis.chiAB (n := n) A B) (a := a) (b := b) S
  have hinv :=
      chiAB_permute_swap_outside_eq_self (n := n) (A := A) (B := B) hcard ha hb
  simpa [hinv] using hperm

/-- If the `j`-th pair `(a_j, b_j)` of `A` and `B` lies outside `A' ∪ B'`, the restrictions of
`chiAB A B` and `chiAB A' B'` to the slice are orthogonal. -/
lemma sliceInner_chiAB_eq_zero_of_pair_outside {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B)
    (j : Fin A.card)
    (ha' : A.orderEmbOfFin rfl j ∉ A' ∪ B')
    (hb' : B.orderEmbOfFin hcard.symm j ∉ A' ∪ B') :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')) = 0 := by
  -- Apply the swap anti-invariance/invariance criterion.
  refine sliceInner_eq_zero_of_swap_neg_invariant (n := n) (r := r)
    (a := A.orderEmbOfFin rfl j) (b := B.orderEmbOfFin hcard.symm j)
    (f := restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B))
    (g := restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')) ?_ ?_
  · intro S
    -- `chiAB` is anti-invariant under swapping its own pair.
    simpa using
      (restrictSlice_chiAB_swap_pair_eq_neg (n := n) (r := r)
        (A := A) (B := B) hcard hdisj j S)
  · intro S
    -- `chiAB` is invariant if the swapped pair is outside `A' ∪ B'`.
    have ha : A.orderEmbOfFin rfl j ∉ A' ∪ B' := ha'
    have hb : B.orderEmbOfFin hcard.symm j ∉ A' ∪ B' := hb'
    simpa using
      (restrictSlice_chiAB_swap_outside_eq_self (n := n) (r := r)
        (A := A') (B := B') hcard' (a := A.orderEmbOfFin rfl j)
        (b := B.orderEmbOfFin hcard.symm j) ha hb S)

/-- If `|(A ∪ B) ∩ (A' ∪ B')| < |A|` (with `A`, `B` disjoint of equal size and
`|A'| = |B'|`), the restrictions of `chiAB A B` and `chiAB A' B'` to the slice are orthogonal. -/
lemma sliceInner_chiAB_eq_zero_of_union_card_inter_lt {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B)
    (hinter : ((A ∪ B) ∩ (A' ∪ B')).card < A.card) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')) = 0 := by
  classical
  obtain ⟨j, ha, hb⟩ :=
    exists_pair_outside_of_union_card_inter_lt (n := n) (A := A) (B := B)
      (A' := A') (B' := B') hcard hdisj hinter
  exact
    sliceInner_chiAB_eq_zero_of_pair_outside (n := n) (r := r)
      (A := A) (B := B) (A' := A') (B' := B') hcard hcard' hdisj j ha hb

end SwapInvariance
