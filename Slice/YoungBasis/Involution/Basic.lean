import Slice.PermAction
import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Partner maps and exchangeable weights

Permutations and weights used in the interval-reversal involution proof of orthogonality of the
Young basis (Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*).

This file defines the partner map of a matching `A → B` (`partnerAB`, `partnerPerm`) and the
composite of two partner maps (`altPerm`), the order reversal of a finite set (`reverseOnSet`,
`reverseOnIcc`), and exchangeable weights on the slice, for which a weighted sum is invariant
under permuting the coordinates (`sum_weighted_permOnSlice_eq`) and vanishes for a
sign-reversed integrand (`sum_weighted_eq_zero_of_perm_antisymm`).
-/

section Partner

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The partner map of the matching that pairs the `i`-th smallest element of `A` with the `i`-th
smallest element of `B`: it sends each element of `A` to its partner in `B`, each element of `B`
(not in `A`) to its partner in `A`, and fixes everything else. -/
noncomputable def partnerAB (A B : Finset (Fin n)) (hcard : A.card = B.card) (x : Fin n) : Fin n :=
  if hxA : x ∈ A then
    B.orderEmbOfFin hcard.symm ((A.orderIsoOfFin rfl).symm ⟨x, hxA⟩)
  else if hxB : x ∈ B then
    A.orderEmbOfFin rfl ((B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩)
  else
    x

lemma partnerAB_mem_of_mem_left {A B : Finset (Fin n)} (hcard : A.card = B.card) {x : Fin n}
    (hx : x ∈ A) :
    partnerAB (n := n) A B hcard x ∈ B := by
  classical
  simp [partnerAB, hx]

lemma partnerAB_mem_of_mem_right {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ B) :
    partnerAB (n := n) A B hcard x ∈ A := by
  classical
  have hxA : x ∉ A := by
    intro hxA
    exact (Finset.disjoint_left.mp hdisj) hxA hx
  simp [partnerAB, hxA, hx]

lemma partnerAB_eq_of_not_mem_union {A B : Finset (Fin n)} (hcard : A.card = B.card) {x : Fin n}
    (hx : x ∉ A ∪ B) :
    partnerAB (n := n) A B hcard x = x := by
  classical
  have hxA : x ∉ A := by
    intro hxA
    exact hx (Finset.mem_union.mpr (Or.inl hxA))
  have hxB : x ∉ B := by
    intro hxB
    exact hx (Finset.mem_union.mpr (Or.inr hxB))
  simp [partnerAB, hxA, hxB]

lemma partnerAB_mem_union_of_mem_union {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerAB (n := n) A B hcard x ∈ A ∪ B := by
  classical
  rcases Finset.mem_union.mp hx with hxA | hxB
  · exact Finset.mem_union.mpr (Or.inr (partnerAB_mem_of_mem_left (n := n) (A := A) (B := B) hcard hxA))
  · exact Finset.mem_union.mpr
      (Or.inl (partnerAB_mem_of_mem_right (n := n) (A := A) (B := B) hcard hdisj hxB))

lemma partnerAB_involutive_on_union {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerAB (n := n) A B hcard (partnerAB (n := n) A B hcard x) = x := by
  classical
  rcases Finset.mem_union.mp hx with hxA | hxB
  · let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
    let y : Fin n := partnerAB (n := n) A B hcard x
    have hyB : y ∈ B := by
      have hy : y = B.orderEmbOfFin hcard.symm i := by
        simp [y, partnerAB, hxA, i]
      simp [hy]
    have hyA : y ∉ A := by
      exact (Finset.disjoint_right.mp hdisj) hyB
    have hidx : (B.orderIsoOfFin hcard.symm).symm ⟨y, hyB⟩ = i := by
      have hB :
          (B.orderIsoOfFin hcard.symm) i = ⟨y, hyB⟩ := by
        apply Subtype.ext
        simp [Finset.coe_orderIsoOfFin_apply, y, partnerAB, hxA, i]
      simpa [hB] using (B.orderIsoOfFin hcard.symm).symm_apply_apply i
    have hback : partnerAB (n := n) A B hcard y = A.orderEmbOfFin rfl i := by
      have hyA' : y ∉ A := hyA
      have hyB' : y ∈ B := hyB
      simp [partnerAB, hyA', hyB', hidx]
    have hA : A.orderEmbOfFin rfl i = x := by
      have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxA⟩
      have hval := congrArg Subtype.val hsymm
      -- `orderEmbOfFin` is the coercion of `orderIsoOfFin`
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    simp [y, hback, hA]
  · let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hxB⟩
    have hxA' : x ∉ A := by
      intro hxA'
      exact (Finset.disjoint_left.mp hdisj) hxA' hxB
    let y : Fin n := partnerAB (n := n) A B hcard x
    have hpartner : y = A.orderEmbOfFin rfl i := by
      dsimp [y, partnerAB]
      simp [hxA', hxB, i]
    have hyA : y ∈ A := by
      simp [hpartner]
    have hyB : y ∉ B := by
      exact (Finset.disjoint_left.mp hdisj) hyA
    have hidx :
        (A.orderIsoOfFin rfl).symm ⟨y, hyA⟩ = i := by
      have hA :
          (A.orderIsoOfFin rfl) i = ⟨y, hyA⟩ := by
        apply Subtype.ext
        simp [Finset.coe_orderIsoOfFin_apply, hpartner, y]
      simpa [hA] using (A.orderIsoOfFin rfl).symm_apply_apply i
    have hback : partnerAB (n := n) A B hcard y = B.orderEmbOfFin hcard.symm i := by
      have hyA' : y ∈ A := hyA
      have hyB' : y ∉ B := hyB
      simp [partnerAB, hyA', hidx]
    have hB : B.orderEmbOfFin hcard.symm i = x := by
      have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hxB⟩
      have hval := congrArg Subtype.val hsymm
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact hval
    simp [y, hback, hB]

lemma partnerAB_involutive {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    Function.Involutive (partnerAB (n := n) A B hcard) := by
  classical
  intro x
  by_cases hx : x ∈ A ∪ B
  · exact partnerAB_involutive_on_union (n := n) (A := A) (B := B) hcard hdisj hx
  · have hx' : partnerAB (n := n) A B hcard x = x :=
      partnerAB_eq_of_not_mem_union (n := n) (A := A) (B := B) hcard hx
    simp only [hx']

lemma partnerAB_ne_self_of_mem_union {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {x : Fin n} (hx : x ∈ A ∪ B) :
    partnerAB (n := n) A B hcard x ≠ x := by
  classical
  rcases Finset.mem_union.mp hx with hxA | hxB
  · have hmem : partnerAB (n := n) A B hcard x ∈ B :=
      partnerAB_mem_of_mem_left (n := n) (A := A) (B := B) hcard hxA
    intro hEq
    have : x ∈ B := by simpa [hEq] using hmem
    exact (Finset.disjoint_left.mp hdisj) hxA this
  · have hmem : partnerAB (n := n) A B hcard x ∈ A :=
      partnerAB_mem_of_mem_right (n := n) (A := A) (B := B) hcard hdisj hxB
    intro hEq
    have : x ∈ A := by simpa [hEq] using hmem
    exact (Finset.disjoint_left.mp hdisj) this hxB

/-- `partnerAB A B` as a permutation; for disjoint `A`, `B` it is an involution. -/
noncomputable def partnerPerm {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (partnerAB (n := n) A B hcard)
    (Function.Involutive.bijective (partnerAB_involutive (n := n) (A := A) (B := B) hcard hdisj))

lemma partnerPerm_apply {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (x : Fin n) :
    partnerPerm (n := n) (A := A) (B := B) hcard hdisj x =
      partnerAB (n := n) A B hcard x := by
  rfl

lemma partnerPerm_eq_of_not_mem_union {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) {x : Fin n} (hx : x ∉ A ∪ B) :
    partnerPerm (n := n) (A := A) (B := B) hcard hdisj x = x := by
  simp [partnerPerm_apply, partnerAB_eq_of_not_mem_union (n := n) (A := A) (B := B) hcard hx]

/-- The composite `partnerPerm A' B' * partnerPerm A B`: first apply the partner map of `A → B`,
then that of `A' → B'`. -/
noncomputable def altPerm {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B') : Equiv.Perm (Fin n) :=
  (partnerPerm (n := n) (A := A') (B := B') hcard' hdisj') *
    (partnerPerm (n := n) (A := A) (B := B) hcard hdisj)

lemma altPerm_apply_of_not_mem_union_right {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B') {x : Fin n} (hx : x ∉ A' ∪ B')
    (hx' : partnerAB (n := n) A B hcard x ∉ A' ∪ B') :
    altPerm (n := n) (A := A) (B := B) (A' := A') (B' := B') hcard hcard' hdisj hdisj' x =
      partnerAB (n := n) A B hcard x := by
  classical
  -- `partnerPerm A' B'` fixes points outside `A' ∪ B'`.
  have hx0 :
      partnerPerm (n := n) (A := A') (B := B') hcard' hdisj' x = x := by
    simpa using
      (partnerPerm_eq_of_not_mem_union (n := n) (A := A') (B := B') hcard' hdisj' (x := x) hx)
  have hx1 :
      partnerPerm (n := n) (A := A') (B := B') hcard' hdisj'
          (partnerAB (n := n) A B hcard x) =
        partnerAB (n := n) A B hcard x := by
    simpa using
      (partnerPerm_eq_of_not_mem_union (n := n) (A := A') (B := B') hcard' hdisj'
        (x := partnerAB (n := n) A B hcard x) hx')
  -- Unfold the product.
  simp [altPerm, Equiv.Perm.mul_apply, hx1, partnerPerm_apply]

lemma altPerm_apply_of_not_mem_union_left {A B A' B' : Finset (Fin n)}
    (hcard : A.card = B.card) (hcard' : A'.card = B'.card)
    (hdisj : Disjoint A B) (hdisj' : Disjoint A' B') {x : Fin n} (hx : x ∉ A ∪ B)
    (hx' : partnerAB (n := n) A' B' hcard' x ∉ A ∪ B) :
    altPerm (n := n) (A := A) (B := B) (A' := A') (B' := B') hcard hcard' hdisj hdisj' x =
      partnerAB (n := n) A' B' hcard' x := by
  classical
  -- `partnerPerm A B` fixes points outside `A ∪ B`.
  have hx0 :
      partnerPerm (n := n) (A := A) (B := B) hcard hdisj x = x := by
    simpa using
      (partnerPerm_eq_of_not_mem_union (n := n) (A := A) (B := B) hcard hdisj (x := x) hx)
  have hx1 :
      partnerPerm (n := n) (A := A) (B := B) hcard hdisj
          (partnerAB (n := n) A' B' hcard' x) =
        partnerAB (n := n) A' B' hcard' x := by
    simpa using
      (partnerPerm_eq_of_not_mem_union (n := n) (A := A) (B := B) hcard hdisj
        (x := partnerAB (n := n) A' B' hcard' x) hx')
  -- Unfold the product.
  simp [altPerm, Equiv.Perm.mul_apply, hx0, partnerPerm_apply]

end Partner

section ReverseOnSet

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The order reversal of `I`: the `k`-th smallest element of `I` is sent to the `k`-th largest,
and points outside `I` are fixed. -/
noncomputable def reverseOnSet (I : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun x =>
    if hx : x ∈ I then
      I.orderEmbOfFin rfl (Fin.rev ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩))
    else
      x
  Equiv.ofBijective f (by
    classical
    -- `f` is involutive, hence bijective.
    refine Function.Involutive.bijective ?_
    intro x
    by_cases hx : x ∈ I
    · have hx' : f x ∈ I := by
        -- `f x` is an element of `I` by construction.
        simp [f, hx]
      -- unwrap the definitions and use involutivity of `Fin.rev`
      have hidx :
          (I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩ =
            Fin.rev ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩) := by
        -- apply `orderIsoOfFin` to both sides
        apply (I.orderIsoOfFin rfl).injective
        apply Subtype.ext
        simp [f, hx, Finset.coe_orderIsoOfFin_apply]
      have hrev :
          Fin.rev ((I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩) =
            (I.orderIsoOfFin rfl).symm ⟨x, hx⟩ := by
        simp [hidx]
      -- evaluate `f (f x)`
      have : f (f x) = x := by
        calc
          f (f x)
              = I.orderEmbOfFin rfl
                  (Fin.rev ((I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩)) := by
                    simp [f, hx']
          _ = I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩) := by
                    simp [hrev]
          _ = x := by
                    have hsymm := (I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩
                    have hval := congrArg Subtype.val hsymm
                    rw [← Finset.coe_orderIsoOfFin_apply]
                    exact hval
      exact this
    · -- outside `I`, `f` is the identity
      simp [f, hx])

lemma reverseOnSet_involutive {I : Finset (Fin n)} :
    Function.Involutive (reverseOnSet (n := n) I) := by
  classical
  intro x
  -- Reprove the involution by unfolding `reverseOnSet` and using the same `f` as in its definition.
  let f : Fin n → Fin n := fun x =>
    if hx : x ∈ I then
      I.orderEmbOfFin rfl (Fin.rev ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩))
    else
      x
  have hf : reverseOnSet (n := n) I x = f x := by
    rfl
  have hff : f (f x) = x := by
    by_cases hx : x ∈ I
    · have hx' : f x ∈ I := by
        simp [f, hx]
      have hidx :
          (I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩ =
            Fin.rev ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩) := by
        apply (I.orderIsoOfFin rfl).injective
        apply Subtype.ext
        simp [f, hx, Finset.coe_orderIsoOfFin_apply]
      have hrev :
          Fin.rev ((I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩) =
            (I.orderIsoOfFin rfl).symm ⟨x, hx⟩ := by
        simp [hidx]
      calc
        f (f x)
            = I.orderEmbOfFin rfl
                (Fin.rev ((I.orderIsoOfFin rfl).symm ⟨f x, hx'⟩)) := by
                  simp [f, hx']
        _ = I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨x, hx⟩) := by
                  simp [hrev]
        _ = x := by
                  have hsymm := (I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩
                  have hval := congrArg Subtype.val hsymm
                  rw [← Finset.coe_orderIsoOfFin_apply]
                  exact hval
    · simp [f, hx]
  simpa [reverseOnSet, hf] using hff

lemma reverseOnSet_eq_of_not_mem {I : Finset (Fin n)} {x : Fin n} (hx : x ∉ I) :
    reverseOnSet (n := n) I x = x := by
  classical
  simp [reverseOnSet, hx]

end ReverseOnSet

section ReverseOnInterval

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The order reversal of the interval `[a, b]` (`reverseOnSet` of `Finset.Icc a b`). -/
noncomputable def reverseOnIcc (a b : Fin n) : Equiv.Perm (Fin n) :=
  reverseOnSet (n := n) (Finset.Icc a b)

lemma reverseOnIcc_eq_of_not_mem {a b x : Fin n} (hx : x ∉ Finset.Icc a b) :
    reverseOnIcc (n := n) a b x = x := by
  simpa [reverseOnIcc] using (reverseOnSet_eq_of_not_mem (n := n) (I := Finset.Icc a b) (x := x) hx)

lemma reverseOnIcc_involutive (a b : Fin n) :
    Function.Involutive (reverseOnIcc (n := n) a b) := by
  simpa [reverseOnIcc] using
    (reverseOnSet_involutive (n := n) (I := Finset.Icc a b))

end ReverseOnInterval

section ExchangeableWeight

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- A weight on the slice is exchangeable when it is invariant under every permutation of the
coordinates. -/
def ExchangeableWeight (w : Slice n r → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ S, w (permOnSlice (n := n) (r := r) σ S) = w S

lemma exchangeable_weight_partnerPerm {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (w : Slice n r → ℝ)
    (hw : ExchangeableWeight (n := n) (r := r) w) (S : Slice n r) :
    w (permOnSlice (n := n) (r := r) (partnerPerm (n := n) (A := A) (B := B) hcard hdisj) S) = w S :=
  hw _ _

omit [DecidableEq (Fin n)] in
lemma sum_weighted_permOnSlice_eq (w f : Slice n r → ℝ) (hw : ExchangeableWeight (n := n) (r := r) w)
    (σ : Equiv.Perm (Fin n)) :
    (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S)) =
      ∑ S, w S * f S := by
  classical
  -- Reindex by the bijection `permOnSlice σ⁻¹`.
  let e : Equiv (Slice n r) (Slice n r) :=
    { toFun := permOnSlice (n := n) (r := r) σ
      invFun := permOnSlice (n := n) (r := r) σ⁻¹
      left_inv := by
        intro S
        simpa using (permOnSlice_inv (m := n) (k := r) σ S)
      right_inv := by
        intro S
        simpa using (permOnSlice_inv' (m := n) (k := r) σ S) }
  have hsum :
      (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S)) =
        ∑ S, w (permOnSlice (n := n) (r := r) σ⁻¹ S) * f S := by
    simpa [e] using
      (Fintype.sum_equiv e
        (f := fun S => w S * f (permOnSlice (n := n) (r := r) σ S))
        (g := fun T => w (permOnSlice (n := n) (r := r) σ⁻¹ T) * f T)
        (by
          intro S
          simp [e, permOnSlice_inv] ))
  calc
    (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S))
        = ∑ S, w (permOnSlice (n := n) (r := r) σ⁻¹ S) * f S := hsum
    _ = ∑ S, w S * f S := by
        refine Finset.sum_congr rfl ?_
        intro S _
        simp [hw (σ := σ⁻¹) (S := S)]

omit [DecidableEq (Fin n)] in
/-- If `w` is exchangeable and some coordinate permutation `σ` negates `f`, then the weighted sum
`∑ S, w S * f S` vanishes. -/
lemma sum_weighted_eq_zero_of_perm_antisymm
    (w f : Slice n r → ℝ) (hw : ExchangeableWeight (n := n) (r := r) w)
    (σ : Equiv.Perm (Fin n))
    (hanti : ∀ S, f (permOnSlice (n := n) (r := r) σ S) = - f S) :
    (∑ S, w S * f S) = 0 := by
  classical
  have hperm :=
    sum_weighted_permOnSlice_eq (n := n) (r := r) (w := w) (f := f) hw σ
  have hneg :
      (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S)) =
        - ∑ S, w S * f S := by
    have h' :
        (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S)) =
          ∑ S, - (w S * f S) := by
      refine Finset.sum_congr rfl ?_
      intro S _
      simp [hanti S]
    have h'' :
        (∑ S, - (w S * f S)) = - ∑ S, w S * f S := by
      simp only [Slice, Finset.sum_neg_distrib]
    exact h'.trans h''
  have hsum : (∑ S, w S * f S) = - (∑ S, w S * f S) := by
    calc
      (∑ S, w S * f S)
          = ∑ S, w S * f (permOnSlice (n := n) (r := r) σ S) := by
              simpa using hperm.symm
      _ = - ∑ S, w S * f S := hneg
  linarith

end ExchangeableWeight

end Slice
