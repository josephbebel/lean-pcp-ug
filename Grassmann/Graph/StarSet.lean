import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Grassmann.Graph.Vertex

/-!
# The set `S*` of Khot–Minzer–Safra, Section 2.2

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Section 2.2: for a set `S` of Grassmann vertices the paper considers

```
S* = { (x₁,…,x_ℓ) | dim (Span (x₁,…,x_ℓ)) = ℓ  ∧  Span (x₁,…,x_ℓ) ∈ S } ⊆ H_{k,ℓ},
```

and observes that `S*` is basis-invariant in the sense of Definition 2.12.  This
file defines `S*` through its indicator `grStar`, proves that invariance
(`grStar_basisInvariant`), and computes its size and density from the count `orderedBasisCount`
of ordered bases (`sum_grStar`, `avg_grStar`).

The basis-invariance is what lets Theorem 2.6 (`Grassmann.Pseudorandom.FourCorrelation.theorem26`)
take `grStar S` as its input table.
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-! ## The primal coordinate action preserves spans and independence -/

/-- Every coordinate of a transformed tuple lies in the span of the original tuple. -/
theorem tupleLinearMapAction_apply_mem_spanTuple
    (A : (Fin ell → F2) →ₗ[F2] (Fin ell → F2)) (x : HVertex (Fin ell) V) (k : Fin ell) :
    tupleLinearMapAction A x k ∈ spanTuple x := by
  rw [spanTuple, ← range_frequencyCombination]
  exact ⟨A (Pi.single k 1), rfl⟩

/-- A coordinate change cannot enlarge the span of a tuple. -/
theorem spanTuple_tupleLinearMapAction_le
    (A : (Fin ell → F2) →ₗ[F2] (Fin ell → F2)) (x : HVertex (Fin ell) V) :
    spanTuple (tupleLinearMapAction A x) ≤ spanTuple x := by
  rw [spanTuple, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact tupleLinearMapAction_apply_mem_spanTuple A x k

/-- An invertible coordinate change preserves the span of a tuple. -/
theorem spanTuple_tupleLinearEquivAction
    (A : (Fin ell → F2) ≃ₗ[F2] (Fin ell → F2)) (x : HVertex (Fin ell) V) :
    spanTuple (tupleLinearEquivAction A x) = spanTuple x := by
  refine le_antisymm (spanTuple_tupleLinearMapAction_le _ _) ?_
  have h := spanTuple_tupleLinearMapAction_le A.symm.toLinearMap (tupleLinearEquivAction A x)
  rwa [show tupleLinearMapAction A.symm.toLinearMap (tupleLinearEquivAction A x) = x from
    (tupleLinearEquivActionEquiv A).left_inv x] at h

/-- An invertible coordinate change preserves linear independence of a tuple. -/
theorem indepTuple_tupleLinearEquivAction
    (A : (Fin ell → F2) ≃ₗ[F2] (Fin ell → F2)) {x : HVertex (Fin ell) V}
    (hx : IndepTuple x) : IndepTuple (tupleLinearEquivAction A x) := by
  rw [IndepTuple, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    show Set.finrank F2 (Set.range (tupleLinearEquivAction A x)) =
      Module.finrank F2 (spanTuple (tupleLinearEquivAction A x)) from rfl,
    spanTuple_tupleLinearEquivAction, finrank_spanTuple hx]

/-- Linear independence of a tuple is invariant under invertible coordinate changes. -/
theorem indepTuple_tupleLinearEquivAction_iff
    (A : (Fin ell → F2) ≃ₗ[F2] (Fin ell → F2)) (x : HVertex (Fin ell) V) :
    IndepTuple (tupleLinearEquivAction A x) ↔ IndepTuple x := by
  refine ⟨fun h => ?_, indepTuple_tupleLinearEquivAction A⟩
  have := indepTuple_tupleLinearEquivAction A.symm h
  rwa [show tupleLinearEquivAction A.symm (tupleLinearEquivAction A x) = x from
    (tupleLinearEquivActionEquiv A).left_inv x] at this

/-! ## The set `S*` -/

section Star

variable [Finite V]

open Classical in
/-- The indicator of the set `S*` of TR18-006 Section 2.2: the tuples that are
ordered bases of a subspace belonging to `S`. -/
def grStar (S : Finset (GrVertex ell V)) : HVertex (Fin ell) V → ℝ :=
  grPullback fun L => if L ∈ S then 1 else 0

open Classical in
theorem grStar_of_indep (S : Finset (GrVertex ell V)) {x : HVertex (Fin ell) V}
    (hx : IndepTuple x) :
    grStar S x = if grVertexOfIndep hx ∈ S then 1 else 0 :=
  grPullback_of_indep _ hx

theorem grStar_of_not_indep (S : Finset (GrVertex ell V)) {x : HVertex (Fin ell) V}
    (hx : ¬ IndepTuple x) : grStar S x = 0 :=
  grPullback_of_not_indep _ hx

/-- `S*` is the indicator of a set: it takes only the values `0` and `1`. -/
theorem grStar_boolean (S : Finset (GrVertex ell V)) (x : HVertex (Fin ell) V) :
    grStar S x = 0 ∨ grStar S x = 1 := by
  classical
  by_cases hx : IndepTuple x
  · rw [grStar_of_indep S hx]
    by_cases hmem : grVertexOfIndep hx ∈ S
    · exact Or.inr (ite_eq_left hmem)
    · exact Or.inl (ite_eq_right hmem)
  · exact Or.inl (grStar_of_not_indep S hx)

/-- **TR18-006 Definition 2.12 for `S*`.**  The set `S*` is basis-invariant: it
depends on a tuple only through its span. -/
theorem grStar_basisInvariant (S : Finset (GrVertex ell V)) :
    BasisInvariant (grStar S) := by
  classical
  intro A x
  by_cases hx : IndepTuple x
  · have hAx : IndepTuple (tupleLinearEquivAction A x) :=
      indepTuple_tupleLinearEquivAction A hx
    rw [grStar_of_indep S hAx, grStar_of_indep S hx]
    have hspan : grVertexOfIndep hAx = grVertexOfIndep hx :=
      Subtype.ext (spanTuple_tupleLinearEquivAction A x)
    rw [hspan]
  · have hAx : ¬ IndepTuple (tupleLinearEquivAction A x) := fun h =>
      hx ((indepTuple_tupleLinearEquivAction_iff A x).1 h)
    rw [grStar_of_not_indep S hAx, grStar_of_not_indep S hx]

variable [Fintype V] [DecidableEq V]

/-- The number of ordered bases lying over `S`, i.e. the size of `S*`. -/
theorem sum_grStar (S : Finset (GrVertex ell V)) :
    ∑ x : HVertex (Fin ell) V, grStar S x = (orderedBasisCount ell : ℝ) * S.card := by
  classical
  rw [grStar, sum_grPullback]
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The density of `S*` in `H_{k,ℓ}`. -/
theorem avg_grStar (S : Finset (GrVertex ell V)) :
    Probability.avg (grStar S) =
      (orderedBasisCount ell : ℝ) * S.card /
        (Fintype.card (HVertex (Fin ell) V) : ℝ) := by
  rw [Probability.avg, sum_grStar]

end Star

end Grassmann
