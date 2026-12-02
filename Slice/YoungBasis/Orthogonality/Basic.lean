import Slice.YoungBasis.Basic
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Slice.Harmonic.L2Orthogonality
import Slice.YoungBasis.Involution.Basic
import Slice.YoungBasis.MatchingPairs
import Slice.YoungBasis.PartnerPermSign
import Slice.YoungBasis.Orthogonality.PermSign
open Finset

namespace Slice
open Probability Boolean

open BigOperators

/-!
# Basic Young-basis orthogonality on the slice

Elementary facts about the restrictions of the polynomials `χ_{A,B}` (`YoungBasis.chiAB`) to the
slice `Slice n r`:

* the squared norm of `χ_{A,B}` on the slice in terms of its coefficients, which sum in square to
  `2^|A|` (`avg_restrictSlice_chiAB_sq_eq_coeff_sum`, `sum_coeff_sq_chiAB`);
* for odd `|A|`, `χ_{A,B}` has mean zero on the slice (`avg_restrictSlice_chiAB_eq_zero_of_odd`);
* `χ_{A,B}` lies in the degree-`|A|` eigenspace `Slice.Fourier.Edeg n r |A|`, so elements of
  different degrees are orthogonal (`sliceInner_restrictSlice_chiAB_orthogonal_of_degree_ne`);
* two elements are orthogonal when one permutation negates the first and fixes the second
  (`sliceInner_restrictSlice_chiAB_orthogonal_of_perm_sign`), or when swapping two coordinates
  negates their product (`sliceInner_swapSlice_neg_eq_zero`).

Orthogonality of distinct elements of the same degree needs the sign-reversing involution of
Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*; it is proved in
`Slice.YoungBasis.Orthogonality.SameDegree`.
-/

section ChiABOrthogonal

variable {n r : ℕ}

/-- The coefficients of `χ_{A,B}` have squared sum `2^|A|`. -/
lemma sum_coeff_sq_chiAB (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    (∑ S : Finset (Fin n), (YoungBasis.chiAB_coeff (n := n) A B S) ^ 2) =
      (2 ^ A.card : ℝ) := by
  classical
  -- Use the weighted coefficient sum formula with constant weight.
  simpa using
    (YoungBasis.sum_weight_mul_chiAB_coeff_sq (n := n) (A := A) (B := B)
      hcard hdisj (w := fun _ => (1 : ℝ)))

/-- The mean of `χ_{A,B}²` on `Slice n r` (for `|A| ≤ r`) is `C(n - 2|A|, r - |A|) / C(n, r)` times
the sum of the squared coefficients of `χ_{A,B}`. -/
lemma avg_restrictSlice_chiAB_sq_eq_coeff_sum
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B) (hr : A.card ≤ r) :
    avg (fun S : Slice n r =>
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) ^ 2) =
      (((Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) / (Nat.choose n r : ℝ)) *
        (∑ S : Finset (Fin n), (YoungBasis.chiAB_coeff (n := n) A B S) ^ 2)) := by
  classical
  -- Use the exact slice L2 formula and rewrite the coefficient sum.
  have havg :=
    YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := r) (A := A) (B := B) hcard hdisj hr
  -- Replace the coefficient sum using the constant value `2^|A|`.
  have hsum := sum_coeff_sq_chiAB (n := n) (A := A) (B := B) hcard hdisj
  calc
    avg (fun S : Slice n r =>
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) ^ 2)
        = ((2 ^ A.card : ℝ) *
            (Nat.choose (n - 2 * A.card) (r - A.card) : ℝ)) / (Nat.choose n r : ℝ) := havg
    _ = ((Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) / (Nat.choose n r : ℝ)) *
          (2 ^ A.card : ℝ) := by
          simp [div_eq_mul_inv, mul_comm, mul_assoc]
    _ = ((Nat.choose (n - 2 * A.card) (r - A.card) : ℝ) / (Nat.choose n r : ℝ)) *
          (∑ S : Finset (Fin n), (YoungBasis.chiAB_coeff (n := n) A B S) ^ 2) := by
          simp only [hsum]

/-- For odd `|A|`, the sum of `χ_{A,B}` over `Slice n r` is zero: the partner permutation of
`(A, B)` negates `χ_{A,B}` and permutes the slice. -/
lemma sum_restrictSlice_chiAB_eq_zero_of_odd
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hodd : Odd A.card) :
    (∑ S : Slice n r,
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) = 0 := by
  classical
  -- Use antisymmetry under the partner permutation and exchangeable weights.
  set f : Slice n r → ℝ :=
    fun S => restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S
  have hw : ExchangeableWeight (n := n) (r := r) (fun _ : Slice n r => (1 : ℝ)) := by
    intro σ S
    simp only
  have hsign : (-1 : ℝ) ^ A.card = -1 := by
    simpa using (Odd.neg_one_pow (α := ℝ) hodd)
  have hanti :
      ∀ S,
        f (permOnSlice (n := n) (r := r)
          (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) S) = - f S := by
    intro S
    have hperm :=
      restrictSlice_chiAB_partnerPerm_eq_sign (n := n) (r := r)
        (A := A) (B := B) hcard hdisj S
    -- Rewrite the `restrictSlice` identity in terms of `f` and use `(-1)^|A| = -1`.
    simpa [f, hsign] using hperm
  have hsum :
      (∑ S, (1 : ℝ) * f S) = 0 :=
    sum_weighted_eq_zero_of_perm_antisymm (n := n) (r := r)
      (w := fun _ : Slice n r => (1 : ℝ)) (f := f) hw
      (σ := partnerPerm (n := n) (A := A) (B := B) hcard hdisj) hanti
  simpa only [Slice, one_mul] using hsum

/-- For odd `|A|`, `χ_{A,B}` has mean zero on `Slice n r`. -/
lemma avg_restrictSlice_chiAB_eq_zero_of_odd
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hodd : Odd A.card) :
    avg (fun S : Slice n r =>
        restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B) S) = 0 := by
  classical
  unfold avg
  simp [sum_restrictSlice_chiAB_eq_zero_of_odd (n := n) (r := r) (A := A) (B := B) hcard hdisj hodd]

/-- For `0 < r < n` and `|A| ≤ min r (n - r)`, the restriction of `χ_{A,B}` to `Slice n r` lies in
the degree-`|A|` eigenspace `Slice.Fourier.Edeg n r |A|`. -/
lemma restrictSlice_chiAB_mem_Edeg {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdeg : A.card ≤ min r (n - r)) :
    restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B) ∈
      Slice.Fourier.Edeg n r A.card := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- `chiAB` is harmonic and has pure degree `A.card`.
  have hharm : MultilinearPoly.harmonicOp (n := n) (YoungBasis.chiAB A B) = 0 := by
    simpa using YoungBasis.chiAB_harmonic (n := n) A B
  have hpure : MultilinearPoly.hasPureDegree (n := n) (YoungBasis.chiAB A B) A.card := by
    simpa [hcard] using YoungBasis.chiAB_hasPureDegree (n := n) (A := A) (B := B)
  exact
    YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree (n := n) (r := r) (d := A.card)
      hr hrn (YoungBasis.chiAB A B) hharm hpure hdeg

/-- Restrictions of `χ_{A,B}` and `χ_{A',B'}` with `|A| ≠ |A'|` are orthogonal on the slice. -/
lemma sliceInner_restrictSlice_chiAB_orthogonal_of_degree_ne
    (hr : 0 < r) (hrn : r < n)
    (A B A' B' : Finset (Fin n)) (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdeg : A.card ≤ min r (n - r)) (hdeg' : A'.card ≤ min r (n - r))
    (hne : A.card ≠ A'.card) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB A' B')) = 0 := by
  -- Reduce to orthogonality of distinct eigenspaces.
  have hmem :
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B) ∈
        Slice.Fourier.Edeg n r A.card :=
    restrictSlice_chiAB_mem_Edeg (n := n) (r := r) hr hrn A B hcard hdeg
  have hmem' :
      restrictSlice (n := n) (r := r) (YoungBasis.chiAB A' B') ∈
        Slice.Fourier.Edeg n r A'.card :=
    restrictSlice_chiAB_mem_Edeg (n := n) (r := r) hr hrn A' B' hcard' hdeg'
  exact
    YoungBasis.sliceInner_Edeg_orthogonal (n := n) (r := r) (i := A.card) (j := A'.card)
      hrn hdeg hdeg' hne hmem hmem'

end ChiABOrthogonal

section ChiABOrthogonalPermSign

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- If a permutation `σ` negates `χ_{A,B}` and fixes `χ_{A',B'}`, their restrictions are
orthogonal on the slice. -/
lemma sliceInner_restrictSlice_chiAB_orthogonal_of_perm_sign
    {A B A' B' : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n))
    (hσ : MultilinearPoly.permute σ (YoungBasis.chiAB (n := n) A B) =
      - YoungBasis.chiAB (n := n) A B)
    (hσ' : MultilinearPoly.permute σ (YoungBasis.chiAB (n := n) A' B') =
      YoungBasis.chiAB (n := n) A' B') :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A B))
        (restrictSlice (n := n) (r := r) (YoungBasis.chiAB (n := n) A' B')) = 0 := by
  exact
    sliceInner_restrictSlice_chiAB_eq_zero_of_perm_sign (n := n) (r := r)
      (A := A) (B := B) (A' := A') (B' := B') σ hσ hσ'

end ChiABOrthogonalPermSign

section PairwiseXor

variable {n : ℕ} [DecidableEq (Fin n)]

lemma partnerPerm_mem_union_iff_not_mem_union_of_pairwise_xor
    {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hxor : ∀ i : Fin A.card,
      Xor (A.orderEmbOfFin rfl i ∈ A' ∪ B')
           (B.orderEmbOfFin hcard.symm i ∈ A' ∪ B')) {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerPerm (n := n) (A := A) (B := B) hcard hdisj x ∈ A' ∪ B' ↔ x ∉ A' ∪ B' := by
  simpa [partnerPerm_apply] using
    (partnerAB_mem_union_iff_not_mem_union_of_pairwise_xor (n := n)
      (A := A) (B := B) (A' := A') (B' := B') hcard hdisj hxor (x := x) hx)

lemma partnerPerm_mem_union_iff_not_mem_union_of_inter_card_eq_of_no_pair_outside
    {A B A' B' : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (hinter : ((A ∪ B) ∩ (A' ∪ B')).card = A.card)
    (hno : ∀ i : Fin A.card,
      A.orderEmbOfFin rfl i ∈ A' ∪ B' ∨ B.orderEmbOfFin hcard.symm i ∈ A' ∪ B') {x : Fin n}
    (hx : x ∈ A ∪ B) :
    partnerPerm (n := n) (A := A) (B := B) hcard hdisj x ∈ A' ∪ B' ↔ x ∉ A' ∪ B' := by
  have hxor :=
    pairwise_xor_of_inter_card_eq_of_no_pair_outside (n := n) (A := A) (B := B)
      (A' := A') (B' := B') hcard hdisj hinter hno
  exact
    partnerPerm_mem_union_iff_not_mem_union_of_pairwise_xor (n := n) (A := A) (B := B)
      (A' := A') (B' := B') hcard hdisj hxor (x := x) hx

end PairwiseXor

section SwapNeg

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma restrictSlice_swapSlice_eq_permute (p : MultilinearPoly n) (a b : Fin n) (S : Slice n r) :
    restrictSlice (n := n) (r := r) p (YoungBasis.swapSlice (n := n) (r := r) a b S) =
      restrictSlice (n := n) (r := r) (MultilinearPoly.permute (Equiv.swap a b) p) S := by
  -- Use equivariance of `restrictSlice` and that `swapSlice = permOnSlice (swap)`.
  have hperm :=
    restrictSlice_permute (n := n) (r := r) (σ := Equiv.swap a b) (p := p)
  have h := congrArg (fun f => f S) hperm
  -- `permAct` uses `permOnSlice σ⁻¹`; for a swap, σ⁻¹ = σ.
  have hsymm : (Equiv.swap a b)⁻¹ = Equiv.swap a b := by
    ext x
    simp only [Equiv.swap_inv, Equiv.swap_apply_def]
  simp only [Slice, permAct, hsymm] at h
  simpa only [Slice, YoungBasis.swapSlice_eq_permOnSlice] using h.symm

omit [DecidableEq (Fin n)] in
/-- If swapping coordinates `a` and `b` negates `g`, then `g` sums to zero over the slice. -/
lemma sum_swapSlice_neg_eq_zero (a b : Fin n) (g : Slice n r → ℝ)
    (hneg : ∀ S, g (YoungBasis.swapSlice (n := n) (r := r) a b S) = - g S) :
    (∑ S : Slice n r, g S) = 0 := by
  classical
  -- Reindex the sum by the involution `swapSlice`.
  let e : Equiv.Perm (Slice n r) :=
    { toFun := YoungBasis.swapSlice (n := n) (r := r) a b
      invFun := YoungBasis.swapSlice (n := n) (r := r) a b
      left_inv := by
        intro S
        simpa using (YoungBasis.swapSlice_involutive (n := n) (r := r) a b S)
      right_inv := by
        intro S
        simpa using (YoungBasis.swapSlice_involutive (n := n) (r := r) a b S) }
  have hsum :
      (∑ S : Slice n r, g (YoungBasis.swapSlice (n := n) (r := r) a b S)) =
        ∑ S : Slice n r, g S := by
    simpa [e] using
      (Fintype.sum_equiv e
        (f := fun S : Slice n r => g (YoungBasis.swapSlice (n := n) (r := r) a b S))
        (g := fun T : Slice n r => g T)
        (by intro S; simp [e]))
  have hsum' :
      (∑ S : Slice n r, g (YoungBasis.swapSlice (n := n) (r := r) a b S)) =
        - ∑ S : Slice n r, g S := by
    have htmp :
        (∑ S : Slice n r, g (YoungBasis.swapSlice (n := n) (r := r) a b S)) =
          ∑ S : Slice n r, - g S := by
      refine Finset.sum_congr rfl ?_
      intro S _
      simpa using hneg S
    calc
      (∑ S : Slice n r, g (YoungBasis.swapSlice (n := n) (r := r) a b S)) =
          ∑ S : Slice n r, - g S := htmp
      _ = - ∑ S : Slice n r, g S := by
        simp only [Slice, Finset.sum_neg_distrib]
  -- Therefore sum = -sum.
  have : (∑ S : Slice n r, g S) = - (∑ S : Slice n r, g S) := by
    calc
      (∑ S : Slice n r, g S)
          = ∑ S : Slice n r, g (YoungBasis.swapSlice (n := n) (r := r) a b S) := hsum.symm
      _ = - ∑ S : Slice n r, g S := hsum'
  linarith

omit [DecidableEq (Fin n)] in
lemma avg_swapSlice_neg_eq_zero (a b : Fin n) (g : Slice n r → ℝ)
    (hneg : ∀ S, g (YoungBasis.swapSlice (n := n) (r := r) a b S) = - g S) :
    avg g = 0 := by
  unfold avg
  simp [sum_swapSlice_neg_eq_zero (n := n) (r := r) a b g hneg]

omit [DecidableEq (Fin n)] in
/-- If swapping coordinates `a` and `b` negates `f · g`, then `f` and `g` are orthogonal. -/
lemma sliceInner_swapSlice_neg_eq_zero (a b : Fin n) (f g : Slice n r → ℝ)
    (hneg : ∀ S,
      f (YoungBasis.swapSlice (n := n) (r := r) a b S) *
        g (YoungBasis.swapSlice (n := n) (r := r) a b S) =
        - (f S * g S)) :
    YoungBasis.sliceInner (n := n) (r := r) f g = 0 := by
  unfold YoungBasis.sliceInner
  simpa using
    (sum_swapSlice_neg_eq_zero (n := n) (r := r) a b (fun S => f S * g S) hneg)

omit [DecidableEq (Fin n)] in
lemma sliceInner_eq_zero_of_swap_neg_invariant (a b : Fin n) (f g : Slice n r → ℝ)
    (hf : ∀ S, f (YoungBasis.swapSlice (n := n) (r := r) a b S) = - f S)
    (hg : ∀ S, g (YoungBasis.swapSlice (n := n) (r := r) a b S) = g S) :
    YoungBasis.sliceInner (n := n) (r := r) f g = 0 := by
  refine sliceInner_swapSlice_neg_eq_zero (n := n) (r := r) a b f g ?_
  intro S
  simp only [hf S, hg S, mul_comm, mul_neg]

end SwapNeg

end Slice
