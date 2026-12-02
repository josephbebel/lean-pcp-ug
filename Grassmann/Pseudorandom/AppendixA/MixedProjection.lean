import Grassmann.Pseudorandom.AppendixA.MixedComplement

/-!
# Matching the two projections of a mixed product block

For a mixed block `M ≤ A × B` that is disjoint from both coordinate axes, the
first and second projections of `M` are linearly equivalent: `a` corresponds to the unique `b`
with `(a, b) ∈ M`.  This matches the indices needed in Lemma 4.6 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): the same
mixed basis can be read from the first rowspace and from the second rowspace.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/--
For `M` meeting both coordinate axes trivially, the linear equivalence from the first projection
of `M` to its second projection sending `a` to the unique `b` with `(a, b) ∈ M`.
-/
def productFstSndRangeEquiv (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    productFstRange M ≃ₗ[R] productSndRange M :=
  (productFstRangeEquiv M hMInr).symm.trans (productSndRangeEquiv M hMInl)

/--
The inverse equivalence, from the second projection of a mixed product block to
its first projection.
-/
def productSndFstRangeEquiv (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    productSndRange M ≃ₗ[R] productFstRange M :=
  (productSndRangeEquiv M hMInl).symm.trans (productFstRangeEquiv M hMInr)

@[simp] theorem productFstSndRangeEquiv_apply_coe
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (a : productFstRange M) :
    ((productFstSndRangeEquiv M hMInr hMInl a : productSndRange M) : B) =
      productFstRangeGraphMap M hMInr a :=
  rfl

@[simp] theorem productSndFstRangeEquiv_apply_coe
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (b : productSndRange M) :
    ((productSndFstRangeEquiv M hMInr hMInl b : productFstRange M) : A) =
      productSndRangeReverseGraphMap M hMInl b :=
  rfl

@[simp] theorem productFstSndRangeEquiv_symm
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    (productFstSndRangeEquiv M hMInr hMInl).symm =
      productSndFstRangeEquiv M hMInr hMInl :=
  rfl

@[simp] theorem productSndFstRangeEquiv_symm
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    (productSndFstRangeEquiv M hMInr hMInl).symm =
      productFstSndRangeEquiv M hMInr hMInl :=
  rfl

/--
The basis of the second projection of `M` obtained from a basis of the first projection by
`productFstSndRangeEquiv`.
-/
def productFstSndRangeBasis (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (m : Basis ι R (productFstRange M)) : Basis ι R (productSndRange M) :=
  m.map (productFstSndRangeEquiv M hMInr hMInl)

/--
The basis of the first projection of `M` obtained from a basis of the second projection by
`productSndFstRangeEquiv`.
-/
def productSndFstRangeBasis (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (m : Basis ι R (productSndRange M)) : Basis ι R (productFstRange M) :=
  m.map (productSndFstRangeEquiv M hMInr hMInl)

@[simp] theorem productFstSndRangeBasis_apply_coe
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (m : Basis ι R (productFstRange M)) (i : ι) :
    ((productFstSndRangeBasis M hMInr hMInl m i : productSndRange M) : B) =
      productFstRangeGraphMap M hMInr (m i) := by
  simp [productFstSndRangeBasis]

@[simp] theorem productSndFstRangeBasis_apply_coe
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (m : Basis ι R (productSndRange M)) (i : ι) :
    ((productSndFstRangeBasis M hMInr hMInl m i : productFstRange M) : A) =
      productSndRangeReverseGraphMap M hMInl (m i) := by
  simp [productSndFstRangeBasis]

/--
Reading a mixed vector through the transported second-projection basis gives
the same product vector as reading it through the original first-projection
basis.
-/
theorem productSndRangeReverseGraphLift_fstSndRangeEquiv
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (a : productFstRange M) :
    productSndRangeReverseGraphLift M hMInl (productFstSndRangeEquiv M hMInr hMInl a) =
      productFstRangeGraphLift M hMInr a := by
  ext
  · simp [productFstSndRangeEquiv, productSndRangeReverseGraphMap]
    exact congrArg Subtype.val ((productFstRangeEquiv M hMInr).apply_symm_apply a)
  · rfl

/--
Reading a mixed vector through the transported first-projection basis gives the
same product vector as reading it through the original second-projection basis.
-/
theorem productFstRangeGraphLift_sndFstRangeEquiv
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (b : productSndRange M) :
    productFstRangeGraphLift M hMInr (productSndFstRangeEquiv M hMInr hMInl b) =
      productSndRangeReverseGraphLift M hMInl b := by
  ext
  · rfl
  · simp [productSndFstRangeEquiv, productFstRangeGraphMap]
    exact congrArg Subtype.val ((productSndRangeEquiv M hMInl).apply_symm_apply b)

@[simp] theorem productA1SndFamily_fstSndRangeBasis
    (C M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productPureLeftCoord C))
    (v : Basis κ R (productPureRightCoord C))
    (m : Basis τ R (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1SndFamily C M hMInl u v (productFstSndRangeBasis M hMInr hMInl m) s =
      productA1FstFamily C M hMInr u v m s := by
  cases s with
  | inl p =>
      rfl
  | inr t =>
      exact productSndRangeReverseGraphLift_fstSndRangeEquiv M hMInr hMInl (m t)

@[simp] theorem productA1SndSubmoduleFamily_fstSndRangeBasis
    {C M : Submodule R (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productPureLeftCoord C))
    (v : Basis κ R (productPureRightCoord C))
    (m : Basis τ R (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1SndSubmoduleFamily hM hMInl u v
        (productFstSndRangeBasis M hMInr hMInl m) s =
      productA1FstSubmoduleFamily hM hMInr u v m s := by
  apply Subtype.ext
  exact productA1SndFamily_fstSndRangeBasis C M hMInr hMInl u v m s

@[simp] theorem productA1FstFamily_sndFstRangeBasis
    (C M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productPureLeftCoord C))
    (v : Basis κ R (productPureRightCoord C))
    (m : Basis τ R (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1FstFamily C M hMInr u v (productSndFstRangeBasis M hMInr hMInl m) s =
      productA1SndFamily C M hMInl u v m s := by
  cases s with
  | inl p =>
      rfl
  | inr t =>
      exact productFstRangeGraphLift_sndFstRangeEquiv M hMInr hMInl (m t)

@[simp] theorem productA1FstSubmoduleFamily_sndFstRangeBasis
    {C M : Submodule R (A × B)}
    (hM : M ≤ C)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productPureLeftCoord C))
    (v : Basis κ R (productPureRightCoord C))
    (m : Basis τ R (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    productA1FstSubmoduleFamily hM hMInr u v
        (productSndFstRangeBasis M hMInr hMInl m) s =
      productA1SndSubmoduleFamily hM hMInl u v m s := by
  apply Subtype.ext
  exact productA1FstFamily_sndFstRangeBasis C M hMInr hMInl u v m s

end Grassmann.Pseudorandom
