import Slice.YoungBasis.SwapInvariance
import Slice.YoungBasis.Orthogonality.Basic
open Finset

namespace Slice
open Probability

open BigOperators

/-!
# Parseval-style identities for Young-basis sums

For pairwise orthogonal functions `v i` on the slice, the squared norm of `∑ v i` is
`∑ ‖v i‖²` (`sliceInner_sum_orthogonal`), with a weighted variant
(`sliceInner_sum_weighted_orthogonal`). Applied to the restrictions of polynomials `χ_{A_i,B_i}`
with `|(A_i ∪ B_i) ∩ (A_j ∪ B_j)| < |A_i|` for `i ≠ j`, this gives the Parseval identity for their
sum (`sliceInner_sum_chiAB_orthogonal_of_union_card_inter_lt`). A sum of `χ_{A_i,B_i}` with all
`|A_i|` odd has mean zero on the slice (`avg_sum_restrictSlice_chiAB_eq_zero_of_all_odd`).
-/

section Parseval

variable {n r : ℕ}

/-- For pairwise orthogonal `v i` (`i ∈ S`), `⟪∑ v i, ∑ v j⟫ = ∑ ⟪v i, v i⟫` in the slice inner
product. -/
lemma sliceInner_sum_orthogonal {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (v : ι → Slice n r → ℝ)
    (hortho : ∀ i j : ι, i ∈ S → j ∈ S → i ≠ j →
      YoungBasis.sliceInner (n := n) (r := r) (v i) (v j) = 0) :
    YoungBasis.sliceInner (n := n) (r := r) (∑ i ∈ S, v i) (∑ j ∈ S, v j) =
      ∑ i ∈ S, YoungBasis.sliceInner (n := n) (r := r) (v i) (v i) := by
  classical
  -- Apply the generic orthogonal-sum lemma with `sliceInner`.
  refine
    bilinear_sum_orthogonal (B := fun f g =>
      YoungBasis.sliceInner (n := n) (r := r) f g)
      (hB_linear_left := ?_) (hB_linear_right := ?_) v hortho
  · intro u v' w
    -- `sliceInner` is linear in the left argument.
    unfold YoungBasis.sliceInner
    simp [Finset.sum_add_distrib, add_mul]
  · intro u v' w
    -- `sliceInner` is linear in the right argument.
    unfold YoungBasis.sliceInner
    simp [Finset.sum_add_distrib, mul_add]

/-- For pairwise orthogonal `v i` (`i ∈ S`), `⟪∑ v i, ∑ c j • v j⟫ = ∑ c i ⟪v i, v i⟫`. -/
lemma sliceInner_sum_weighted_orthogonal {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (v : ι → Slice n r → ℝ) (c : ι → ℝ)
    (hortho : ∀ i j : ι, i ∈ S → j ∈ S → i ≠ j →
      YoungBasis.sliceInner (n := n) (r := r) (v i) (v j) = 0) :
    YoungBasis.sliceInner (n := n) (r := r) (∑ i ∈ S, v i) (∑ j ∈ S, c j • v j) =
      ∑ i ∈ S, c i * YoungBasis.sliceInner (n := n) (r := r) (v i) (v i) := by
  classical
  refine
    bilinear_sum_weighted_orthogonal (B := fun f g =>
      YoungBasis.sliceInner (n := n) (r := r) f g)
      (hB_linear_left := ?_) (hB_linear_right := ?_) (hB_scalar_right := ?_)
      v c hortho
  · intro u v' w
    unfold YoungBasis.sliceInner
    simp [Finset.sum_add_distrib, add_mul]
  · intro u v' w
    unfold YoungBasis.sliceInner
    simp [Finset.sum_add_distrib, mul_add]
  · intro a u v'
    unfold YoungBasis.sliceInner
    simp [Finset.mul_sum, mul_left_comm]

/-- If `|(A i ∪ B i) ∩ (A j ∪ B j)| < |A i|` for distinct `i, j ∈ S`, the squared norm on the slice
of `∑_{i ∈ S} χ_{A i, B i}` is the sum of the squared norms of its terms. -/
lemma sliceInner_sum_chiAB_orthogonal_of_union_card_inter_lt
    {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (A B : ι → Finset (Fin n))
    (hcard : ∀ i, (A i).card = (B i).card)
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hinter : ∀ i j, i ∈ S → j ∈ S → i ≠ j →
      ((A i ∪ B i) ∩ (A j ∪ B j)).card < (A i).card) :
    YoungBasis.sliceInner (n := n) (r := r)
        (∑ i ∈ S, restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)))
        (∑ j ∈ S, restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A j) (B j))) =
      ∑ i ∈ S,
        YoungBasis.sliceInner (n := n) (r := r)
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)))
          (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i))) := by
  classical
  refine
    sliceInner_sum_orthogonal (n := n) (r := r)
      (v := fun i => restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)))
      (S := S) ?_
  intro i j hi hj hne
  have hcardi := hcard i
  have hcardj := hcard j
  have hdisji := hdisj i
  have hdisjj := hdisj j
  have hinter' := hinter i j hi hj hne
  exact
    sliceInner_chiAB_eq_zero_of_union_card_inter_lt (n := n) (r := r)
      (A := A i) (B := B i) (A' := A j) (B' := B j)
      hcardi hcardj hdisji hinter'

/-- If `|A i|` is odd for every `i ∈ T`, then `∑_{i ∈ T} χ_{A i, B i}` has mean zero on the
slice. -/
lemma avg_sum_restrictSlice_chiAB_eq_zero_of_all_odd
    {ι : Type*} [DecidableEq ι] {T : Finset ι}
    (A B : ι → Finset (Fin n))
    (hcard : ∀ i, (A i).card = (B i).card)
    (hdisj : ∀ i, Disjoint (A i) (B i))
    (hodd : ∀ i ∈ T, Odd (A i).card) :
    avg (fun S : Slice n r =>
        ∑ i ∈ T, restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S) = 0 := by
  classical
  -- Swap the sums and apply the odd-degree mean-zero lemma termwise.
  have hsum :
      (∑ S : Slice n r,
          ∑ i ∈ T,
            restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S) = 0 := by
    have hswap :
        (∑ S : Slice n r,
            ∑ i ∈ T,
              restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S) =
          ∑ i ∈ T,
            ∑ S : Slice n r,
              restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S := by
      simpa using
        (Finset.sum_comm
          (s := (Finset.univ : Finset (Slice n r)))
          (t := T)
          (f := fun S i =>
            restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S))
    rw [hswap]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hsum_i :
        (∑ S : Slice n r,
            restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) (A i) (B i)) S) = 0 :=
      sum_restrictSlice_chiAB_eq_zero_of_odd (n := n) (r := r) (A := A i) (B := B i)
        (hcard i) (hdisj i) (hodd i hi)
    simp [hsum_i]
  unfold avg
  simp [hsum]

end Parseval

end Slice
