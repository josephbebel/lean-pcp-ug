import Slice.YoungBasis.Swap
import Slice.YoungBasis.SwapInvariance
import Boolean.Noise.Coordinate
open Finset

namespace Slice

open BigOperators

/-!
# Weighted orthogonality by swap cancellation

A sum `∑ x, g x` vanishes when an involution `σ` negates `g` (`sum_eq_zero_of_involutive_antisymm`).
On the slice, with `σ` the swap of two coordinates `a, b`, this gives
`∑_S w S · f S · g S = 0` whenever the swap fixes `w` and `g` and negates `f`
(`sum_weighted_eq_zero_of_swap_invariance`). Applied to the swap of the `j`-th pair of `(A, B)`,
which negates `χ_{A,B}` and fixes `χ_{A',B'}` when neither element of the pair lies in `A' ∪ B'`,
this shows that the weighted inner product of `χ_{A,B}` and `χ_{A',B'}` vanishes
(`sliceWeightedInner_chiAB_eq_zero_of_pair_outside`).
-/

section Involution

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- A sum vanishes when an involution negates the summand. -/
lemma sum_eq_zero_of_involutive_antisymm {α : Type*} [Fintype α]
    (σ : α → α) (hσ : Function.Involutive σ)
    (g : α → ℝ) (hanti : ∀ x, g (σ x) = - g x) :
    (∑ x, g x) = 0 := by
  classical
  have hsum :
      (∑ x, g x) =
        (1 / 2 : ℝ) * ∑ x, (g x + g (σ x)) :=
    Boolean.Cube.sum_symm_by_involution σ hσ g
  -- The summand is identically zero by antisymmetry.
  calc
    (∑ x, g x)
        = (1 / 2 : ℝ) * ∑ x, (g x + g (σ x)) := hsum
    _ = (1 / 2 : ℝ) * ∑ x : α, (0 : ℝ) := by
          simp [hanti]
    _ = 0 := by simp

omit [DecidableEq (Fin n)] in
lemma sum_eq_zero_of_swap_antisymm (a b : Fin n)
    (g : Slice n r → ℝ)
    (hanti : ∀ S, g (YoungBasis.swapSlice (n := n) (r := r) a b S) = - g S) :
    (∑ S, g S) = 0 := by
  classical
  refine sum_eq_zero_of_involutive_antisymm
      (σ := YoungBasis.swapSlice (n := n) (r := r) a b)
      (hσ := YoungBasis.swapSlice_involutive (n := n) (r := r) a b)
      (g := g) ?_
  exact hanti

omit [DecidableEq (Fin n)] in
/-- If the swap of `a` and `b` fixes `w` and `g` and negates `f`, then `∑_S w S · f S · g S = 0`. -/
lemma sum_weighted_eq_zero_of_swap_invariance (a b : Fin n)
    (w f g : Slice n r → ℝ)
    (hw : ∀ S, w (YoungBasis.swapSlice (n := n) (r := r) a b S) = w S)
    (hf : ∀ S, f (YoungBasis.swapSlice (n := n) (r := r) a b S) = - f S)
    (hg : ∀ S, g (YoungBasis.swapSlice (n := n) (r := r) a b S) = g S) :
    (∑ S, w S * f S * g S) = 0 := by
  classical
  have hanti :
      ∀ S, (w (YoungBasis.swapSlice (n := n) (r := r) a b S) *
          f (YoungBasis.swapSlice (n := n) (r := r) a b S) *
          g (YoungBasis.swapSlice (n := n) (r := r) a b S)) =
        - (w S * f S * g S) := by
    intro S
    simp [hw S, hf S, hg S, mul_comm, mul_left_comm]
  refine sum_eq_zero_of_swap_antisymm (n := n) (r := r) (a := a) (b := b)
      (g := fun S => w S * f S * g S) ?_
  intro S
  simp [hanti S]

end Involution

section ChiABWeighted

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- Let `(a, b)` be the `j`-th pair of the matching `(A, B)`. If neither `a` nor `b` lies in
`A' ∪ B'` and the weight `w` is invariant under swapping `a` and `b`, then
`∑_S w S · χ_{A,B}(S) · χ_{A',B'}(S) = 0`. -/
lemma sliceWeightedInner_chiAB_eq_zero_of_pair_outside
    {A B A' B' : Finset (Fin n)}
    (w : Slice n r → ℝ)
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B)
    (j : Fin A.card)
    (hw : ∀ S,
      w (YoungBasis.swapSlice (n := n) (r := r)
          (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) = w S)
    (ha' : A.orderEmbOfFin rfl j ∉ A' ∪ B')
    (hb' : B.orderEmbOfFin hcard.symm j ∉ A' ∪ B') :
    (∑ S,
        w S *
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S *
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B') S) = 0 := by
  classical
  have hanti :
      ∀ S,
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B)
            (YoungBasis.swapSlice (n := n) (r := r)
              (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
          - restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S := by
    intro S
    simpa using
      (_root_.Slice.restrictSlice_chiAB_swap_pair_eq_neg (n := n) (r := r) (A := A) (B := B)
        hcard hdisj j S)
  have hinv :
      ∀ S,
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')
            (YoungBasis.swapSlice (n := n) (r := r)
              (A.orderEmbOfFin rfl j) (B.orderEmbOfFin hcard.symm j) S) =
          restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B') S := by
    intro S
    simpa using
      (_root_.Slice.restrictSlice_chiAB_swap_outside_eq_self (n := n) (r := r) (A := A') (B := B')
        hcard' ha' hb' S)
  refine sum_weighted_eq_zero_of_swap_invariance (n := n) (r := r)
      (a := A.orderEmbOfFin rfl j) (b := B.orderEmbOfFin hcard.symm j)
      (w := w)
      (f := fun S =>
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S)
      (g := fun S =>
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B') S)
      ?_ ?_ ?_
  · intro S
    simpa using hw S
  · intro S
    simpa using hanti S
  · intro S
    simpa using hinv S

end ChiABWeighted

end Slice
