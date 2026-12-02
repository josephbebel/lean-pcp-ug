import Slice.YoungBasis.Basic
import Slice.YoungBasis.Involution.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Paired matchings

For disjoint finsets `A = {a_1 < ... < a_k}` and `B = {b_1 < ... < b_k}` of equal size, the
matching pairs `A` and `B` in order: `a_i ↔ b_i`. This file proves counting lemmas about how the
pairs meet a second union `A' ∪ B'`, used in Young-basis orthogonality.

## Main results
* `pairwise_xor_of_inter_card_eq_of_no_pair_outside`: if every pair meets `A' ∪ B'` and
  `(A ∪ B) ∩ (A' ∪ B')` has exactly `k` elements, then every pair meets `A' ∪ B'` in exactly one
  element.
* `partnerAB_mem_union_iff_not_mem_union_of_pairwise_xor`: under that conclusion, the partner
  of a vertex of `A ∪ B` lies in `A' ∪ B'` exactly when the vertex does not.
-/

section PairOutside

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The `i`-th matching pair `{a_i, b_i}`, where `a_i` and `b_i` are the `i`-th smallest elements
of `A` and `B`. -/
noncomputable def pairSet (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (i : Fin A.card) : Finset (Fin n) :=
  {A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i}

lemma pairSet_disjoint_of_ne {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {i j : Fin A.card} (hij : i ≠ j) :
    Disjoint (pairSet (n := n) A B hcard i) (pairSet (n := n) A B hcard j) := by
  classical
  -- Two distinct pairs are disjoint.
  refine Finset.disjoint_left.mpr ?_
  intro x hxI hxJ
  rcases (by simpa [pairSet] using hxI) with hxI | hxI <;>
    rcases (by simpa [pairSet] using hxJ) with hxJ | hxJ
  · -- A_i = A_j
    have : i = j := (A.orderEmbOfFin rfl).injective (by simpa [pairSet] using hxI.symm.trans hxJ)
    exact (hij this).elim
  · -- A_i = B_j
    have hxA : x ∈ A := by
      simp [hxI]
    have hxB : x ∈ B := by
      have := Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) j
      simp [hxJ]
    exact (Finset.disjoint_left.mp hdisj) hxA hxB
  · -- B_i = A_j
    have hxB : x ∈ B := by
      have := Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) i
      simp [hxI]
    have hxA : x ∈ A := by
      have := Finset.orderEmbOfFin_mem (s := A) (h := rfl) j
      simp [hxJ]
    exact (Finset.disjoint_left.mp hdisj) hxA hxB
  · -- B_i = B_j
    have : i = j := (B.orderEmbOfFin hcard.symm).injective (by simpa [pairSet] using hxI.symm.trans hxJ)
    exact (hij this).elim

/-- A choice of one element of the `i`-th pair: `a_i` if it lies in `A' ∪ B'`, and `b_i`
otherwise. -/
noncomputable def pairChoice (A B A' B' : Finset (Fin n)) (hcard : A.card = B.card)
    (i : Fin A.card) : Fin n :=
  if _hAi : A.orderEmbOfFin rfl i ∈ A' ∪ B' then
    A.orderEmbOfFin rfl i
  else
    B.orderEmbOfFin hcard.symm i

lemma pairChoice_mem_inter {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card)
    (hno : ∀ i : Fin A.card,
      A.orderEmbOfFin rfl i ∈ A' ∪ B' ∨ B.orderEmbOfFin hcard.symm i ∈ A' ∪ B')
    (i : Fin A.card) :
    pairChoice (n := n) A B A' B' hcard i ∈ (A ∪ B) ∩ (A' ∪ B') := by
  classical
  by_cases hAi : A.orderEmbOfFin rfl i ∈ A' ∪ B'
  · have hA : A.orderEmbOfFin rfl i ∈ A := by
      simp
    have hA' : A.orderEmbOfFin rfl i ∈ A' ∪ B' := hAi
    simp [pairChoice, hAi, hA]
  · have hBi : B.orderEmbOfFin hcard.symm i ∈ A' ∪ B' := by
      cases hno i with
      | inl h => exact (hAi h).elim
      | inr h => exact h
    have hB : B.orderEmbOfFin hcard.symm i ∈ B := by
      simp
    simp [pairChoice, hAi, hB, hBi]

lemma matchingPairChoice_injective {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    Function.Injective (pairChoice (n := n) A B A' B' hcard) := by
  classical
  intro i j hEq
  by_contra hij
  have hdisj' := pairSet_disjoint_of_ne (n := n) (A := A) (B := B) hcard hdisj hij
  have hmemi : pairChoice (n := n) A B A' B' hcard i ∈
      pairSet (n := n) A B hcard i := by
    by_cases hAi : A.orderEmbOfFin rfl i ∈ A' ∪ B'
    · simp [pairChoice, pairSet, hAi]
    · simp [pairChoice, pairSet, hAi]
  have hmemj : pairChoice (n := n) A B A' B' hcard j ∈
      pairSet (n := n) A B hcard j := by
    by_cases hAj : A.orderEmbOfFin rfl j ∈ A' ∪ B'
    · simp [pairChoice, pairSet, hAj]
    · simp [pairChoice, pairSet, hAj]
  have hmem : pairChoice (n := n) A B A' B' hcard i ∈
      pairSet (n := n) A B hcard i ∩ pairSet (n := n) A B hcard j := by
    refine Finset.mem_inter.mpr ?_
    refine ⟨hmemi, ?_⟩
    simpa [hEq] using hmemj
  have hmem' : pairChoice (n := n) A B A' B' hcard i ∈ pairSet (n := n) A B hcard i ∧
      pairChoice (n := n) A B A' B' hcard i ∈ pairSet (n := n) A B hcard j :=
    (Finset.mem_inter.mp hmem)
  exact (Finset.disjoint_left.mp hdisj') hmem'.1 hmem'.2

lemma matchingPairChoiceImage_card {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    (Finset.image (pairChoice (n := n) A B A' B' hcard)
        (Finset.univ : Finset (Fin A.card))).card = A.card := by
  classical
  simpa using
    (Finset.card_image_of_injective
      (f := pairChoice (n := n) A B A' B' hcard)
      (s := (Finset.univ : Finset (Fin A.card)))
      (matchingPairChoice_injective (n := n) (A := A) (B := B) (A' := A') (B' := B') hcard hdisj))

/-- If every matching pair `{a_i, b_i}` meets `A' ∪ B'` and `(A ∪ B) ∩ (A' ∪ B')` has exactly
`A.card` elements, then each pair meets `A' ∪ B'` in exactly one element. -/
lemma pairwise_xor_of_inter_card_eq_of_no_pair_outside
    {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hinter : ((A ∪ B) ∩ (A' ∪ B')).card = A.card)
    (hno : ∀ i : Fin A.card,
      A.orderEmbOfFin rfl i ∈ A' ∪ B' ∨ B.orderEmbOfFin hcard.symm i ∈ A' ∪ B') :
    ∀ i : Fin A.card,
      Xor (A.orderEmbOfFin rfl i ∈ A' ∪ B')
           (B.orderEmbOfFin hcard.symm i ∈ A' ∪ B') := by
  classical
  intro i
  -- It is impossible for both elements of a pair to be inside the intersection.
  have hAin : A.orderEmbOfFin rfl i ∈ A' ∪ B' ∨ B.orderEmbOfFin hcard.symm i ∈ A' ∪ B' := hno i
  by_cases hAi : A.orderEmbOfFin rfl i ∈ A' ∪ B'
  · by_cases hBi : B.orderEmbOfFin hcard.symm i ∈ A' ∪ B'
    · -- Suppose both are in; then the intersection has size ≥ A.card + 1.
      have hboth : B.orderEmbOfFin hcard.symm i ∈ A' ∪ B' := hBi
      -- Build the choice image and insert the "other" element from the pair.
      let choiceSet : Finset (Fin n) :=
        Finset.image (pairChoice (n := n) A B A' B' hcard)
          (Finset.univ : Finset (Fin A.card))
      have hchoice_card : choiceSet.card = A.card :=
        matchingPairChoiceImage_card (n := n) (A := A) (B := B) (A' := A') (B' := B') hcard hdisj
      have hchoice_subset : choiceSet ⊆ (A ∪ B) ∩ (A' ∪ B') := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact pairChoice_mem_inter (n := n) (A := A) (B := B) (A' := A') (B' := B') hcard hno j
      have hother_mem : B.orderEmbOfFin hcard.symm i ∈ (A ∪ B) ∩ (A' ∪ B') := by
        have hB : B.orderEmbOfFin hcard.symm i ∈ B := by
          simp
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr hB), hboth⟩
      have hnot_mem_choice : B.orderEmbOfFin hcard.symm i ∉ choiceSet := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
        by_cases hAj : A.orderEmbOfFin rfl j ∈ A' ∪ B'
        · -- choice j = A_j
          have hchoice : pairChoice (n := n) A B A' B' hcard j = A.orderEmbOfFin rfl j := by
            simp [pairChoice, hAj]
          have hBj : A.orderEmbOfFin rfl j = B.orderEmbOfFin hcard.symm i := by
            simpa [hchoice] using hEq
          have hAi : A.orderEmbOfFin rfl j ∈ A := by
            simp
          have hBi' : B.orderEmbOfFin hcard.symm i ∈ B := by
            simp
          -- Contradiction with disjointness.
          have hAiB : A.orderEmbOfFin rfl j ∈ B := by
            simp [hBj]
          exact (Finset.disjoint_left.mp hdisj) hAi hAiB
        · -- choice j = B_j
          have hchoice : pairChoice (n := n) A B A' B' hcard j = B.orderEmbOfFin hcard.symm j := by
            simp [pairChoice, hAj]
          have hBj' : B.orderEmbOfFin hcard.symm j = B.orderEmbOfFin hcard.symm i := by
            simpa [hchoice] using hEq
          have hBj : B.orderEmbOfFin hcard.symm i = B.orderEmbOfFin hcard.symm j := hBj'.symm
          have : i = j := (B.orderEmbOfFin hcard.symm).injective hBj
          subst this
          -- Then choice i would be B_i, contradicting hAi.
          have hAi_mem : A.orderEmbOfFin rfl i ∈ A := by
            simp
          have hBi_mem : B.orderEmbOfFin hcard.symm i ∈ B := by
            simp
          have hEq' : A.orderEmbOfFin rfl i = B.orderEmbOfFin hcard.symm i := by
            simpa [pairChoice, hAi] using hchoice
          have hAi_memB : A.orderEmbOfFin rfl i ∈ B := by
            simp [hEq']
          exact (Finset.disjoint_left.mp hdisj) hAi_mem hAi_memB
      -- Insert the "other" element into the choice set to get size A.card + 1.
      have hbig : (insert (B.orderEmbOfFin hcard.symm i) choiceSet).card = A.card + 1 := by
        simp [Finset.card_insert_of_notMem, hnot_mem_choice, hchoice_card]
      have hbig_subset : insert (B.orderEmbOfFin hcard.symm i) choiceSet ⊆
          (A ∪ B) ∩ (A' ∪ B') := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · simpa [hx] using hother_mem
        · exact hchoice_subset hx
      have hcard_le : A.card + 1 ≤ ((A ∪ B) ∩ (A' ∪ B')).card := by
        have := Finset.card_le_card hbig_subset
        simpa [hbig] using this
      have hlt : A.card < ((A ∪ B) ∩ (A' ∪ B')).card := by
        exact lt_of_lt_of_le (Nat.lt_succ_self _) hcard_le
      have : A.card < A.card := by simp only [hinter, lt_self_iff_false] at hlt
      exact (False.elim (lt_irrefl _ this))
    · -- Otherwise, `B_i` is not in the intersection.
      exact Or.inl ⟨hAi, hBi⟩
  · -- If A_i not in, then B_i must be in by hno.
    have hBi : B.orderEmbOfFin hcard.symm i ∈ A' ∪ B' := by
      cases hAin with
      | inl h => exact (hAi h).elim
      | inr h => exact h
    exact Or.inr ⟨hBi, hAi⟩

end PairOutside

section PartnerFlip

variable {n : ℕ} [DecidableEq (Fin n)]

/-- If each matching pair meets `A' ∪ B'` in exactly one element, then for `x ∈ A ∪ B` the
partner `partnerAB A B hcard x` lies in `A' ∪ B'` if and only if `x` does not. -/
lemma partnerAB_mem_union_iff_not_mem_union_of_pairwise_xor
    {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hxor : ∀ i : Fin A.card,
      Xor (A.orderEmbOfFin rfl i ∈ A' ∪ B')
           (B.orderEmbOfFin hcard.symm i ∈ A' ∪ B')) {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerAB (n := n) A B hcard x ∈ A' ∪ B' ↔ x ∉ A' ∪ B' := by
  classical
  rcases Finset.mem_union.mp hx with hxA | hxB
  · -- x ∈ A
    let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
    have hx_eq : A.orderEmbOfFin rfl i = x := by
      have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxA⟩
      have hval := congrArg Subtype.val hsymm
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    have hpartner : partnerAB (n := n) A B hcard x = B.orderEmbOfFin hcard.symm i := by
      simp [partnerAB, hxA, i]
    have hxor_i := hxor i
    -- XOR gives the flip between the two endpoints.
    constructor
    · intro hx'
      -- If x were in the union, XOR would force the partner out.
      by_contra hx_in
      have hxA' : A.orderEmbOfFin rfl i ∈ A' ∪ B' := by simpa [hx_eq] using hx_in
      cases hxor_i with
      | inl h =>
          exact (h.2 (by simpa [hpartner] using hx')).elim
      | inr h =>
          exact (h.2 hxA').elim
    · intro hxnot
      -- If x not in, XOR forces the partner in.
      have hxA' : A.orderEmbOfFin rfl i ∉ A' ∪ B' := by
        simpa [hx_eq] using hxnot
      cases hxor_i with
      | inl h =>
          exact (hxA' h.1).elim
      | inr h =>
          simpa [hpartner] using h.1
  · -- x ∈ B
    let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩
    have hx_eq : B.orderEmbOfFin hcard.symm i = x := by
      have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hxB⟩
      have hval := congrArg Subtype.val hsymm
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    have hxA' : x ∉ A := by
      intro hxA'
      exact (Finset.disjoint_left.mp hdisj) hxA' hxB
    have hpartner : partnerAB (n := n) A B hcard x = A.orderEmbOfFin rfl i := by
      simp [partnerAB, hxA', hxB, i]
    have hxor_i := hxor i
    constructor
    · intro hx'
      by_contra hx_in
      have hxB' : B.orderEmbOfFin hcard.symm i ∈ A' ∪ B' := by simpa [hx_eq] using hx_in
      cases hxor_i with
      | inl h =>
          exact (h.2 hxB').elim
      | inr h =>
          exact (h.2 (by simpa [hpartner] using hx')).elim
    · intro hxnot
      have hxB' : B.orderEmbOfFin hcard.symm i ∉ A' ∪ B' := by
        simpa [hx_eq] using hxnot
      cases hxor_i with
      | inl h =>
          simpa [hpartner] using h.1
      | inr h =>
          exact (hxB' h.1).elim

end PartnerFlip

end Slice
