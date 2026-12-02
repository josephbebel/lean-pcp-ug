import Slice.YoungBasis.Expansion
import Slice.YoungBasis.Orthogonality.Swap
import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Same-degree orthogonality: reduction to hard terms

A step in the proof that Young basis elements of the same degree are orthogonal on the slice
(Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*).

For top sets `B, B'`, the inner product of `χ_B` and `χ_{B'}` expands as a double sum of inner
products of the quadratic products `χ_{A,B}` and `χ_{A',B'}`. A term vanishes by the swap
criterion `sliceInner_restrictSlice_chiAB_orthogonal_of_union_card_inter_lt` whenever
`|(A ∪ B) ∩ (A' ∪ B')| < |A|`. This file drops those terms
(`sliceInner_restrictSlice_chiB_eq_hardSum`); the remaining "hard" terms are handled by the
sign-reversing involution of the paper.
-/

section HardReduction

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-! ## Dropping the terms killed by the swap criterion -/

/-- The pair of quadratic products `(χ_{A,B}, χ_{A',B'})` is *hard* if the swap criterion does not
apply, that is, `|(A ∪ B) ∩ (A' ∪ B')| ≥ |A|`. -/
noncomputable def hardQuadTerm (B B' : TopSet n d) (A A' : Finset (Fin n)) : Prop :=
  ¬ (((A ∪ B.val) ∩ (A' ∪ B'.val)).card < A.card)

/-- `hardQuadTerm` is a negated comparison of two naturals, hence decidable; unfolding
the `def` lets instance resolution see that, so the `Finset.filter`s below need no classical
decidability. -/
instance hardQuadTermDecidable (B B' : TopSet n d) (A A' : Finset (Fin n)) :
    Decidable (hardQuadTerm (n := n) (d := d) B B' A A') := by
  unfold hardQuadTerm
  infer_instance

/-- For `A < B` and `A' < B'`, the slice inner product of `χ_{A,B}` and `χ_{A',B'}` vanishes
unless the pair is hard. -/
lemma sliceInner_restrictSlice_chiAB_eq_zero_of_not_hard
    (B B' : TopSet n d) {A A' : Finset (Fin n)}
    (hA : A ∈ YoungBasis.belowSets B.val) (hA' : A' ∈ YoungBasis.belowSets B'.val)
    (hnot : ¬ hardQuadTerm (n := n) (d := d) B B' A A') :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) = 0 := by
  classical
  have hcard : A.card = B.val.card :=
    YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B.val) hA
  have hcard' : A'.card = B'.val.card :=
    YoungBasis.mem_belowSets_card_eq (n := n) (A := A') (B := B'.val) hA'
  have hdisj : Disjoint A B.val :=
    YoungBasis.mem_belowSets_disjoint (n := n) (A := A) (B := B.val) hA
  have hdisj' : Disjoint A' B'.val :=
    YoungBasis.mem_belowSets_disjoint (n := n) (A := A') (B := B'.val) hA'
  have hinter : (((A ∪ B.val) ∩ (A' ∪ B'.val)).card < A.card) := by
    -- `hnot` says we are *not* in the hard case, i.e. the strict inequality holds.
    dsimp [hardQuadTerm] at hnot
    exact by
      exact Classical.not_not.mp hnot
  simpa using
    (sliceInner_restrictSlice_chiAB_orthogonal_of_union_card_inter_lt (n := n) (r := r)
      (A := A) (B := B.val) (A' := A') (B' := B'.val) hcard hcard' hdisj hinter)

/-- The slice inner product of `χ_B` and `χ_{B'}` is the sum of the inner products
`⟨χ_{A,B}, χ_{A',B'}⟩` over the hard pairs `(A, A')` with `A < B` and `A' < B'`. -/
lemma sliceInner_restrictSlice_chiB_eq_hardSum
    (B B' : TopSet n d) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) =
      ∑ A ∈ YoungBasis.belowSets B.val,
        ∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
          hardQuadTerm (n := n) (d := d) B B' A A'),
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) := by
  classical
  -- Expand the `chiB` inner product into a double sum over `chiAB`.
  have hexpand :=
    sliceInner_restrictSlice_chiB_eq_sum (n := n) (r := r) (B := B) (B' := B')
  -- Filter the inner sum over `A'` into hard and non-hard terms.
  rw [hexpand]
  refine Finset.sum_congr rfl ?_
  intro A hA
  have hsplit :
      (∑ A' ∈ YoungBasis.belowSets B'.val,
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) =
        (∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
              hardQuadTerm (n := n) (d := d) B B' A A'),
            YoungBasis.sliceInner (n := n) (r := r)
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) +
          (∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
              ¬ hardQuadTerm (n := n) (d := d) B B' A A'),
            YoungBasis.sliceInner (n := n) (r := r)
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) := by
    -- Standard partition of a sum over a finset by predicate.
    have :
        (∑ A' ∈ YoungBasis.belowSets B'.val,
            YoungBasis.sliceInner (n := n) (r := r)
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) =
          (∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
                hardQuadTerm (n := n) (d := d) B B' A A'),
              YoungBasis.sliceInner (n := n) (r := r)
                (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
                (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) +
            ∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
                ¬ hardQuadTerm (n := n) (d := d) B B' A A'),
              YoungBasis.sliceInner (n := n) (r := r)
                (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
                (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) := by
      simp [Finset.sum_filter_add_sum_filter_not]
    exact this
  -- The non-hard filtered sum is zero termwise.
  have hzero :
      (∑ A' ∈ (YoungBasis.belowSets B'.val).filter (fun A' =>
            ¬ hardQuadTerm (n := n) (d := d) B B' A A'),
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro A' hA'
    have hA'mem : A' ∈ YoungBasis.belowSets B'.val := (Finset.mem_filter.mp hA').1
    have hnot : ¬ hardQuadTerm (n := n) (d := d) B B' A A' :=
      (Finset.mem_filter.mp hA').2
    simp [sliceInner_restrictSlice_chiAB_eq_zero_of_not_hard (n := n) (r := r) (d := d)
      (B := B) (B' := B') (hA := hA) (hA' := hA'mem) hnot]
  have := congrArg (fun t => t) hsplit
  simpa [hzero, add_zero] using hsplit

end HardReduction

end Slice
