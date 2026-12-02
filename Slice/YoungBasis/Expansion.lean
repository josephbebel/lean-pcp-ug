import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Expanding inner products of Young basis elements

Since `chiB B = ∑_{A ∈ belowSets B} chiAB A B`, the slice inner product of two Young basis
elements `χ_B`, `χ_{B'}` (restricted to the slice) is the double sum of the inner products of
the `χ_{A,B}` and `χ_{A',B'}` (`sliceInner_restrictSlice_chiB_eq_sum`); in particular it
vanishes when every such term does. These identities are the starting point of the
matching-involution proof of orthogonality of the Young basis in Filmus, *Orthogonal basis for
functions over a slice of the Boolean hypercube*.
-/

section ChiBExpansion

variable {n r d d' : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- The slice inner product is linear in its right argument over finite sums. -/
lemma sliceInner_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : Slice n r → ℝ) (g : ι → Slice n r → ℝ) :
    YoungBasis.sliceInner (n := n) (r := r) f (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i * YoungBasis.sliceInner (n := n) (r := r) f (g i) := by
  classical
  have hcomm :
      ∀ f g : Slice n r → ℝ,
        YoungBasis.sliceInner (n := n) (r := r) f g =
          YoungBasis.sliceInner (n := n) (r := r) g f := by
    intro f g
    unfold YoungBasis.sliceInner
    simp [mul_comm, ]
  calc
    YoungBasis.sliceInner (n := n) (r := r) f (∑ i ∈ s, c i • g i)
        = YoungBasis.sliceInner (n := n) (r := r) (∑ i ∈ s, c i • g i) f := by
            simpa using (hcomm f (∑ i ∈ s, c i • g i))
    _ = ∑ i ∈ s, c i * YoungBasis.sliceInner (n := n) (r := r) (g i) f := by
          simpa using
            (YoungBasis.sliceInner_sum_left (n := n) (r := r)
              (s := s) (c := c) (f := g) (g := f))
    _ = ∑ i ∈ s, c i * YoungBasis.sliceInner (n := n) (r := r) f (g i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have h := hcomm (g i) f
          simp [h]

omit [DecidableEq (Fin n)] in
/-- The slice inner product of two restricted Young basis elements `χ_B`, `χ_{B'}` is the double
sum over `A ∈ belowSets B`, `A' ∈ belowSets B'` of the inner products of `χ_{A,B}` and
`χ_{A',B'}`. -/
lemma sliceInner_restrictSlice_chiB_eq_sum
    (B : TopSet n d) (B' : TopSet n d') :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) =
      ∑ A ∈ YoungBasis.belowSets B.val,
        ∑ A' ∈ YoungBasis.belowSets B'.val,
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) := by
  classical
  -- Expand `chiB B = ∑ A ∈ belowSets B, chiAB A B` and use linearity in the left argument.
  have hleft :
      YoungBasis.sliceInner (n := n) (r := r)
          (∑ A ∈ YoungBasis.belowSets B.val,
              restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
          (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) =
        ∑ A ∈ YoungBasis.belowSets B.val,
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) := by
    simpa [YoungBasis.chiB, YoungBasis.sliceInner_sum_left] using
      (YoungBasis.sliceInner_sum_left
        (n := n) (r := r)
        (s := YoungBasis.belowSets B.val)
        (c := fun _ => (1 : ℝ))
        (f := fun A => restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
        (g := restrictSlice (n := n) (r := r) (YoungBasis.chiB B')))
  -- Expand `chiB B'` and use linearity in the right argument.
  have hright :
      ∀ A ∈ YoungBasis.belowSets B.val,
        YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) =
          ∑ A' ∈ YoungBasis.belowSets B'.val,
            YoungBasis.sliceInner (n := n) (r := r)
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) := by
    intro A hA
    simpa [YoungBasis.chiB, sliceInner_sum_right] using
      (sliceInner_sum_right (n := n) (r := r)
        (s := YoungBasis.belowSets B'.val)
        (c := fun _ => (1 : ℝ))
        (f := restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
        (g := fun A' =>
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)))
  calc
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B'))
        =
      YoungBasis.sliceInner (n := n) (r := r)
        (∑ A ∈ YoungBasis.belowSets B.val,
            restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) := by
          simp [YoungBasis.chiB]
    _ = ∑ A ∈ YoungBasis.belowSets B.val,
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) := hleft
    _ = ∑ A ∈ YoungBasis.belowSets B.val,
          ∑ A' ∈ YoungBasis.belowSets B'.val,
            YoungBasis.sliceInner (n := n) (r := r)
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
              (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        simpa using hright A hA

omit [DecidableEq (Fin n)] in
/-- If every inner product of `χ_{A,B}` and `χ_{A',B'}` (restricted to the slice) vanishes, then
`χ_B` and `χ_{B'}` are orthogonal on the slice. -/
lemma sliceInner_restrictSlice_chiB_eq_zero_of_pairwise_zero
    (B : TopSet n d) (B' : TopSet n d')
    (hzero :
      ∀ A ∈ YoungBasis.belowSets B.val,
        ∀ A' ∈ YoungBasis.belowSets B'.val,
          YoungBasis.sliceInner (n := n) (r := r)
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
            (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val)) = 0) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiB B')) = 0 := by
  classical
  have hsum :=
    sliceInner_restrictSlice_chiB_eq_sum (n := n) (r := r) (B := B) (B' := B')
  rw [hsum]
  refine Finset.sum_eq_zero ?_
  intro A hA
  have hinner :
      (∑ A' ∈ YoungBasis.belowSets B'.val,
        YoungBasis.sliceInner (n := n) (r := r)
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B.val))
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B'.val))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro A' hA'
    simp [hzero A hA A' hA']
  simp [hinner]

end ChiBExpansion

end Slice
