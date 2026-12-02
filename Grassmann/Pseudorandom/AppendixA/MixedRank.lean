import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Grassmann.Pseudorandom.AppendixA.MixedProjection

/-!
# Rank consequences for mixed product blocks

The proof of Lemma A.3 in Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), repeatedly changes matched bases in two coordinate
spaces. The fact behind those changes is that a mixed product block `M ≤ A × B`, disjoint from
both coordinate axes, has linearly equivalent first and second projection ranges
(`Grassmann.Pseudorandom.AppendixA.MixedProjection`).  This file derives the rank, finrank and
basis-cardinality consequences, and shows that the pairs `(u i, u' i)` of a basis `u` of one
projection and its matched basis `u'` of the other form a basis of `M`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y}
variable [DivisionRing R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/--
The two projection ranges of a mixed product block have equal rank.  Since the
two ambient coordinate types may live in different universes, this is stated in
the universe-polymorphic lifted form.
-/
theorem lift_rank_productFstRange_eq_productSndRange (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    Cardinal.lift.{w} (Module.rank R (productFstRange M)) =
      Cardinal.lift.{v} (Module.rank R (productSndRange M)) :=
  (productFstSndRangeEquiv M hMInr hMInl).lift_rank_eq

/--
The two projection ranges of a mixed product block have equal `finrank`.
-/
theorem finrank_productFstRange_eq_productSndRange (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B))) :
    Module.finrank R (productFstRange M) = Module.finrank R (productSndRange M) :=
  (productFstSndRangeEquiv M hMInr hMInl).finrank_eq

/--
Any two finite bases of the two projection ranges of a mixed product block have
the same number of vectors.
-/
theorem card_productFstRange_basis_eq_productSndRange_basis [Fintype ι] [Fintype κ]
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M))
    (v : Basis κ R (productSndRange M)) :
    Fintype.card ι = Fintype.card κ :=
  (Module.finrank_eq_card_basis u).symm.trans
    ((finrank_productFstRange_eq_productSndRange M hMInr hMInl).trans
      (Module.finrank_eq_card_basis v))

/--
An equivalence between the index types of finite bases of the two projection ranges of a mixed
product block (they have the same cardinality).
-/
def productFstSndRangeBasisIndexEquiv [Fintype ι] [Fintype κ]
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M))
    (v : Basis κ R (productSndRange M)) : ι ≃ κ :=
  Fintype.equivOfCardEq
    (card_productFstRange_basis_eq_productSndRange_basis M hMInr hMInl u v)

/--
The pairs `(u i, u' i)`, where `u` is a basis of the first projection of `M` and `u'` the matched
basis `productFstSndRangeBasis` of the second projection.
-/
def productFstSndRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) : ι → A × B :=
  fun i =>
    (((u i : productFstRange M) : A),
      ((productFstSndRangeBasis M hMInr hMInl u i : productSndRange M) : B))

/--
The pairs `(v' k, v k)`, where `v` is a basis of the second projection of `M` and `v'` the matched
basis `productSndFstRangeBasis` of the first projection.
-/
def productSndFstRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) : κ → A × B :=
  fun k =>
    (((productSndFstRangeBasis M hMInr hMInl v k : productFstRange M) : A),
      ((v k : productSndRange M) : B))

/--
With the matched second-projection basis, the graph lift of `u i` is the pair of the `i`-th first
and second projection basis vectors.
-/
theorem productFstRangeGraphLift_eq_fst_sndRangeBasis (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) (i : ι) :
    productFstRangeGraphLift M hMInr (u i) =
      (((u i : productFstRange M) : A),
        ((productFstSndRangeBasis M hMInr hMInl u i : productSndRange M) : B)) := by
  ext <;> simp [productFstRangeGraphLift_apply]

/-- The first-to-second matched pair family is the first-projection graph family. -/
theorem productFstSndRangeBasisPairFamily_eq_graphLift (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) :
    productFstSndRangeBasisPairFamily M hMInr hMInl u =
      fun i => productFstRangeGraphLift M hMInr (u i) := by
  funext i
  exact (productFstRangeGraphLift_eq_fst_sndRangeBasis M hMInr hMInl u i).symm

/-- The first-to-second matched pair vectors lie in the mixed product block. -/
theorem productFstSndRangeBasisPairFamily_mem (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) (i : ι) :
    productFstSndRangeBasisPairFamily M hMInr hMInl u i ∈ M := by
  rw [productFstSndRangeBasisPairFamily_eq_graphLift M hMInr hMInl u]
  have hmem :
      productFstRangeGraphLift M hMInr (u i) ∈
        LinearMap.range (productFstRangeGraphLift M hMInr) :=
    ⟨u i, rfl⟩
  rwa [range_productFstRangeGraphLift M hMInr] at hmem

/--
The first-to-second matched pair family is linearly independent.
-/
theorem linearIndependent_productFstSndRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) :
    LinearIndependent R (productFstSndRangeBasisPairFamily M hMInr hMInl u) := by
  rw [productFstSndRangeBasisPairFamily_eq_graphLift M hMInr hMInl u]
  exact linearIndependent_productFstRangeGraphLift M hMInr u.linearIndependent

/--
The first-to-second matched pair family spans the mixed product block.
-/
theorem span_productFstSndRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productFstRange M)) :
    Submodule.span R (Set.range (productFstSndRangeBasisPairFamily M hMInr hMInl u)) =
      M := by
  rw [productFstSndRangeBasisPairFamily_eq_graphLift M hMInr hMInl u]
  let f : productFstRange M →ₗ[R] A × B := productFstRangeGraphLift M hMInr
  calc
    Submodule.span R (Set.range (fun i => f (u i))) =
        (Submodule.span R (Set.range u)).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨u i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule R (productFstRange M)).map f := by
          rw [u.span_eq]
    _ = LinearMap.range f := by
          rw [Submodule.map_top]
    _ = M := range_productFstRangeGraphLift M hMInr

/--
With the matched first-projection basis, the reverse graph lift of `v k` is the pair of the `k`-th
first and second projection basis vectors.
-/
theorem productSndRangeReverseGraphLift_eq_fstRangeBasis_snd
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) (k : κ) :
    productSndRangeReverseGraphLift M hMInl (v k) =
      (((productSndFstRangeBasis M hMInr hMInl v k : productFstRange M) : A),
        ((v k : productSndRange M) : B)) := by
  ext <;> simp [productSndRangeReverseGraphLift_apply]

/-- The second-to-first matched pair family is the reverse graph family. -/
theorem productSndFstRangeBasisPairFamily_eq_reverseGraphLift
    (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) :
    productSndFstRangeBasisPairFamily M hMInr hMInl v =
      fun k => productSndRangeReverseGraphLift M hMInl (v k) := by
  funext k
  exact (productSndRangeReverseGraphLift_eq_fstRangeBasis_snd M hMInr hMInl v k).symm

/-- The second-to-first matched pair vectors lie in the mixed product block. -/
theorem productSndFstRangeBasisPairFamily_mem (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) (k : κ) :
    productSndFstRangeBasisPairFamily M hMInr hMInl v k ∈ M := by
  rw [productSndFstRangeBasisPairFamily_eq_reverseGraphLift M hMInr hMInl v]
  have hmem :
      productSndRangeReverseGraphLift M hMInl (v k) ∈
        LinearMap.range (productSndRangeReverseGraphLift M hMInl) :=
    ⟨v k, rfl⟩
  rwa [range_productSndRangeReverseGraphLift M hMInl] at hmem

/--
The second-to-first matched pair family is linearly independent.
-/
theorem linearIndependent_productSndFstRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) :
    LinearIndependent R (productSndFstRangeBasisPairFamily M hMInr hMInl v) := by
  rw [productSndFstRangeBasisPairFamily_eq_reverseGraphLift M hMInr hMInl v]
  exact linearIndependent_productSndRangeReverseGraphLift M hMInl v.linearIndependent

/--
The second-to-first matched pair family spans the mixed product block.
-/
theorem span_productSndFstRangeBasisPairFamily (M : Submodule R (A × B))
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr R A B)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl R A B)))
    (v : Basis κ R (productSndRange M)) :
    Submodule.span R (Set.range (productSndFstRangeBasisPairFamily M hMInr hMInl v)) =
      M := by
  rw [productSndFstRangeBasisPairFamily_eq_reverseGraphLift M hMInr hMInl v]
  let f : productSndRange M →ₗ[R] A × B := productSndRangeReverseGraphLift M hMInl
  calc
    Submodule.span R (Set.range (fun k => f (v k))) =
        (Submodule.span R (Set.range v)).map f := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨v k, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨b, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
    _ = (⊤ : Submodule R (productSndRange M)).map f := by
          rw [v.span_eq]
    _ = LinearMap.range f := by
          rw [Submodule.map_top]
    _ = M := range_productSndRangeReverseGraphLift M hMInl

end Grassmann.Pseudorandom
