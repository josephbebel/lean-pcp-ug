import Mathlib.LinearAlgebra.Basis.Basic
import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.Pseudorandom.AppendixA.PartialGraph
import Grassmann.Pseudorandom.AppendixA.ProductDimension
import Grassmann.Pseudorandom.AppendixA.MixedComplement

/-!
# Appendix A.1: bases for product subspaces

Lemma A.1 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), describes a basis of a subspace `C ≤ A × B`. Once the pure
coordinate parts `C ∩ A` and `C ∩ B` are split off (`exists_mixedComplement`), the remaining
mixed piece is a graph over either of its projection ranges, and a basis of that range lifts
to a basis of the mixed piece (`fstGraphBasis`, `sndGraphBasis`). When `C` projects onto both
coordinates, the pure-left and mixed first coordinates form a basis of `A`, and similarly for
`B` (`mixedComplement_topProjections`); if moreover `dim A = dim B`, the pure-left and
pure-right blocks have the same size (`pureCoord_card_eq`).

The second half of the file proves linear independence and span statements for the explicit
families displayed in the lemma: `verticalGraphFamily` and `threeBlockFamily` (built on a graph
over `A`), and their mirror images `horizontalReverseGraphFamily` and `reverseThreeBlockFamily`
(built on a graph over `B`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace AppendixA1

open Module

universe u v w x y z

variable {R : Type u} {A : Type v} {B : Type w} {ι : Type x} {κ : Type y}
variable [Ring R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/--
TR18-006 Appendix Lemma A.1, graph case over the first projection.

If a product submodule `C ≤ A × B` has no vertical part, then a basis of the
first projection range lifts to a basis of `C`.
-/
def fstGraphBasis (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    (u : Basis ι R (productFstRange C)) : Basis ι R C :=
  u.map (productFstRangeEquiv C hdis).symm

/-- The basis vectors from the first-projection graph case are the embedded graph lifts. -/
@[simp] theorem fstGraphBasis_apply
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    (u : Basis ι R (productFstRange C)) (i : ι) :
    ((fstGraphBasis C hdis u i : C) : A × B) =
      productFstRangeGraphLift C hdis (u i) := by
  let e : C ≃ₗ[R] productFstRange C := productFstRangeEquiv C hdis
  let y : C := e.symm (u i)
  change (y : A × B) = ((u i : A), productFstRangeGraphMap C hdis (u i))
  have hy_fst_sub : productFstToRange C y = u i := by
    change e y = u i
    dsimp [y]
    exact e.apply_symm_apply (u i)
  have hy_fst : y.1.1 = (u i : A) := congrArg Subtype.val hy_fst_sub
  ext
  · exact hy_fst
  · rfl

/--
TR18-006 Appendix Lemma A.1, graph case over the first projection: the lifted
ambient vectors are linearly independent.
-/
theorem fstGraph_linearIndependent (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    (u : Basis ι R (productFstRange C)) :
    LinearIndependent R (fun i => productFstRangeGraphLift C hdis (u i)) :=
  linearIndependent_productFstRangeGraphLift C hdis u.linearIndependent

/--
TR18-006 Appendix Lemma A.1, graph case over the first projection: the lifted
ambient vectors span the mixed submodule.
-/
theorem fstGraph_span (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inr R A B)))
    (u : Basis ι R (productFstRange C)) :
    Submodule.span R (Set.range (fun i => productFstRangeGraphLift C hdis (u i))) = C := by
  calc
    Submodule.span R (Set.range (fun i => productFstRangeGraphLift C hdis (u i)))
        = (Submodule.span R (Set.range u)).map (productFstRangeGraphLift C hdis) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨u i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule R (productFstRange C)).map (productFstRangeGraphLift C hdis) := by
          rw [u.span_eq]
    _ = LinearMap.range (productFstRangeGraphLift C hdis) := by
          rw [Submodule.map_top]
    _ = C := range_productFstRangeGraphLift C hdis

/--
TR18-006 Appendix Lemma A.1, graph case over the second projection.

If a product submodule `C ≤ A × B` has no horizontal part, then a basis of the
second projection range lifts to a basis of `C`.
-/
def sndGraphBasis (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productSndRange C)) : Basis ι R C :=
  u.map (productSndRangeEquiv C hdis).symm

/-- The basis vectors from the second-projection graph case are the reverse graph lifts. -/
@[simp] theorem sndGraphBasis_apply
    (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productSndRange C)) (i : ι) :
    ((sndGraphBasis C hdis u i : C) : A × B) =
      productSndRangeReverseGraphLift C hdis (u i) := by
  let e : C ≃ₗ[R] productSndRange C := productSndRangeEquiv C hdis
  let y : C := e.symm (u i)
  change (y : A × B) = (productSndRangeReverseGraphMap C hdis (u i), (u i : B))
  have hy_snd_sub : productSndToRange C y = u i := by
    change e y = u i
    dsimp [y]
    exact e.apply_symm_apply (u i)
  have hy_snd : y.1.2 = (u i : B) := congrArg Subtype.val hy_snd_sub
  ext
  · rfl
  · exact hy_snd

/--
TR18-006 Appendix Lemma A.1, graph case over the second projection: the lifted
ambient vectors are linearly independent.
-/
theorem sndGraph_linearIndependent (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productSndRange C)) :
    LinearIndependent R (fun i => productSndRangeReverseGraphLift C hdis (u i)) :=
  linearIndependent_productSndRangeReverseGraphLift C hdis u.linearIndependent

/--
TR18-006 Appendix Lemma A.1, graph case over the second projection: the lifted
ambient vectors span the mixed submodule.
-/
theorem sndGraph_span (C : Submodule R (A × B))
    (hdis : Disjoint C (LinearMap.range (LinearMap.inl R A B)))
    (u : Basis ι R (productSndRange C)) :
    Submodule.span R (Set.range (fun i => productSndRangeReverseGraphLift C hdis (u i))) =
      C := by
  calc
    Submodule.span R (Set.range (fun i => productSndRangeReverseGraphLift C hdis (u i)))
        = (Submodule.span R (Set.range u)).map
            (productSndRangeReverseGraphLift C hdis) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨u i, ⟨i, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
    _ = (⊤ : Submodule R (productSndRange C)).map
          (productSndRangeReverseGraphLift C hdis) := by
          rw [u.span_eq]
    _ = LinearMap.range (productSndRangeReverseGraphLift C hdis) := by
          rw [Submodule.map_top]
    _ = C := range_productSndRangeReverseGraphLift C hdis

section ProductSplit

universe u₁ v₁ w₁

variable {K : Type u₁} {A₁ : Type v₁} {B₁ : Type w₁}
variable [DivisionRing K] [AddCommGroup A₁] [AddCommGroup B₁]
variable [Module K A₁] [Module K B₁]

/--
TR18-006 Appendix Lemma A.1, product-subspace split.

Every product submodule admits an internal mixed complement to its pure
coordinate part.  That complement is disjoint from both coordinate axes, and
therefore either projection gives the paper's displayed pure-left, pure-right,
mixed graph basis of the original submodule.
-/
theorem exists_mixedComplement
    (C : Submodule K (A₁ × B₁)) :
    ∃ M : Submodule K (A₁ × B₁),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A₁ B₁)) ∧
        Disjoint M (LinearMap.range (LinearMap.inr K A₁ B₁)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productFstRange M)),
          Nonempty (Basis ((ι ⊕ κ) ⊕ τ) K C)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productSndRange M)),
          Nonempty (Basis ((ι ⊕ κ) ⊕ τ) K C)) := by
  rcases exists_productMixedComplement_disjoint_axes C with
    ⟨M, hM, hPureDis, hSup, hInl, hInr⟩
  refine ⟨M, hM, hPureDis, hSup, hInl, hInr, ?_, ?_⟩
  · intro ι κ τ u v m
    exact ⟨productA1FstBasis hM hInr hPureDis hSup u v m⟩
  · intro ι κ τ u v m
    exact ⟨productA1SndBasis hM hInl hPureDis hSup u v m⟩

end ProductSplit

section ProductSplitMoreover

universe u₁ v₁ w₁

variable {K : Type u₁} {A₁ : Type v₁} {B₁ : Type w₁}
variable [DivisionRing K] [AddCommGroup A₁] [AddCommGroup B₁]
variable [Module K A₁] [Module K B₁]

/--
TR18-006 Appendix Lemma A.1, product-subspace split, moreover part.

If the product submodule projects onto both coordinates, then after choosing
the mixed complement, the pure-left plus mixed first-coordinate vectors form a
basis of the left coordinate space, and the pure-right plus the same mixed
block form a basis of the right coordinate space.
-/
theorem mixedComplement_topProjections
    (C : Submodule K (A₁ × B₁))
    (hfst : productFstRange C = ⊤)
    (hsnd : productSndRange C = ⊤) :
    ∃ M : Submodule K (A₁ × B₁),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A₁ B₁)) ∧
        Disjoint M (LinearMap.range (LinearMap.inr K A₁ B₁)) ∧
        (∀ {ι κ τ : Type*}
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productFstRange M)),
          Nonempty (Basis (ι ⊕ τ) K A₁) ∧ Nonempty (Basis (κ ⊕ τ) K B₁)) := by
  rcases exists_productMixedComplement_disjoint_axes C with
    ⟨M, hM, hPureDis, hSup, hInl, hInr⟩
  refine ⟨M, hM, hPureDis, hSup, hInl, hInr, ?_⟩
  intro ι κ τ u v m
  exact ⟨⟨productA1FstCoordinateBasisOfTop hfst hM hInr hPureDis hSup u v m⟩,
    ⟨productA1SndCoordinateBasisOfTop hsnd hM hInl hPureDis hSup u v
      (productFstSndRangeBasis M hInr hInl m)⟩⟩

/--
TR18-006 Appendix Lemma A.1, moreover dimension consequence.

If a top-projecting product submodule lives between coordinate spaces of the
same finite rank, then the pure left and pure right coordinate blocks in the
A.1 split have the same number of basis vectors.
-/
theorem pureCoord_card_eq
    (C : Submodule K (A₁ × B₁))
    (hfin : Module.finrank K A₁ = Module.finrank K B₁)
    (hfst : productFstRange C = ⊤)
    (hsnd : productSndRange C = ⊤) :
    ∃ M : Submodule K (A₁ × B₁),
      M ≤ C ∧
        Disjoint (productPurePart C) M ∧
        productPurePart C ⊔ M = C ∧
        Disjoint M (LinearMap.range (LinearMap.inl K A₁ B₁)) ∧
        Disjoint M (LinearMap.range (LinearMap.inr K A₁ B₁)) ∧
        (∀ {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
          (_ : Basis ι K (productPureLeftCoord C))
          (_ : Basis κ K (productPureRightCoord C))
          (_ : Basis τ K (productFstRange M)),
          Fintype.card ι = Fintype.card κ) := by
  rcases exists_productMixedComplement_disjoint_axes C with
    ⟨M, hM, hPureDis, hSup, hInl, hInr⟩
  refine ⟨M, hM, hPureDis, hSup, hInl, hInr, ?_⟩
  intro ι κ τ _ _ _ u v m
  exact card_productPureLeftCoord_basis_eq_productPureRightCoord_basis_of_top
    hfin hfst hsnd hM hInr hInl hPureDis hSup u v m

end ProductSplitMoreover


/--
The `b_j, a'_i + b'_i` block from TR18-006 Appendix Lemma A.1: a pure vertical
part together with a mixed graph part.
-/
def verticalGraphFamily (L : A →ₗ[R] B) (V : Submodule R B)
    (v : Basis κ R V) (u : Basis ι R A) : κ ⊕ ι → A × B :=
  Sum.elim (fun k => LinearMap.inr R A B ((v k : V) : B)) (fun i => graphLift L (u i))

/--
TR18-006 Appendix Lemma A.1, vertical-plus-graph case: the displayed
`b_j, a'_i + b'_i` family is linearly independent.
-/
theorem verticalGraph_linearIndependent
    (L : A →ₗ[R] B) (V : Submodule R B)
    (v : Basis κ R V) (u : Basis ι R A) :
    LinearIndependent R (verticalGraphFamily L V v u) := by
  have hvB : LinearIndependent R (fun k => ((v k : V) : B)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun k => v k) v.linearIndependent
        (f := V.subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  exact linearIndependent_inr_graphLift_sum L hvB u.linearIndependent

/--
TR18-006 Appendix Lemma A.1, vertical-plus-graph case: the displayed
`b_j, a'_i + b'_i` family spans exactly the sum of the vertical part and the
mixed graph.
-/
theorem verticalGraph_span
    (L : A →ₗ[R] B) (V : Submodule R B)
    (v : Basis κ R V) (u : Basis ι R A) :
    Submodule.span R (Set.range (verticalGraphFamily L V v u)) =
      V.map (LinearMap.inr R A B) ⊔ LinearMap.graph L := by
  let f : V →ₗ[R] A × B := (LinearMap.inr R A B).comp V.subtype
  have hleft :
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B ((v k : V) : B))) =
        V.map (LinearMap.inr R A B) := by
    calc
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B ((v k : V) : B)))
          = Submodule.span R (Set.range (fun k => f (v k))) := rfl
      _ = (Submodule.span R (Set.range (fun k => v k))).map f := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨k, rfl⟩
              exact ⟨v k, ⟨k, rfl⟩, rfl⟩
            · rintro ⟨b, ⟨k, rfl⟩, rfl⟩
              exact ⟨k, rfl⟩
      _ = (⊤ : Submodule R V).map f := by
            rw [v.span_eq]
      _ = V.map (LinearMap.inr R A B) := by
            ext x
            constructor
            · rintro ⟨b, _hb, rfl⟩
              exact ⟨b, b.2, rfl⟩
            · rintro ⟨b, hb, rfl⟩
              exact ⟨⟨b, hb⟩, trivial, rfl⟩
  have hright :
      Submodule.span R (Set.range (fun i => graphLift L (u i))) = LinearMap.graph L :=
    (graph_eq_span_graphLift_of_span_eq_top L u.span_eq).symm
  rw [verticalGraphFamily, Set.Sum.elim_range, Submodule.span_union,
    hleft, hright]

/--
The full `b_j, a_j, a'_i + b'_i` block from TR18-006 Appendix Lemma A.1: pure
vertical vectors, pure left vectors in the kernel of the graph map, and mixed
graph vectors.
-/
def threeBlockFamily (L : A →ₗ[R] B) (V : Submodule R B)
    {J : Type z} (v : Basis κ R V) (a : J → A) (u : ι → A) :
    κ ⊕ (J ⊕ ι) → A × B :=
  Sum.elim (fun k => LinearMap.inr R A B ((v k : V) : B))
    (Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i)))

/--
TR18-006 Appendix Lemma A.1, three-block case: the displayed
`b_j, a_j, a'_i + b'_i` family is linearly independent.
-/
theorem threeBlock_linearIndependent
    (L : A →ₗ[R] B) (V : Submodule R B) {J : Type z}
    (v : Basis κ R V) (a : J → A) (u : ι → A)
    (ha : ∀ j, L (a j) = 0)
    (hau : LinearIndependent R (Sum.elim a u)) :
    LinearIndependent R (threeBlockFamily L V v a u) := by
  have hvB : LinearIndependent R (fun k => ((v k : V) : B)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun k => v k) v.linearIndependent
        (f := V.subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  exact linearIndependent_inr_inl_graphLift_sum L hvB ha hau

/--
TR18-006 Appendix Lemma A.1, three-block case: if the pure-left and mixed
first-coordinate vectors span `A`, then the displayed
`b_j, a_j, a'_i + b'_i` family spans exactly the vertical part plus the graph.
-/
theorem threeBlock_span
    (L : A →ₗ[R] B) (V : Submodule R B) {J : Type z}
    (v : Basis κ R V) (a : J → A) (u : ι → A)
    (ha : ∀ j, L (a j) = 0)
    (hau_span : Submodule.span R (Set.range (Sum.elim a u)) = ⊤) :
    Submodule.span R (Set.range (threeBlockFamily L V v a u)) =
      V.map (LinearMap.inr R A B) ⊔ LinearMap.graph L := by
  let f : V →ₗ[R] A × B := (LinearMap.inr R A B).comp V.subtype
  have hleft :
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B ((v k : V) : B))) =
        V.map (LinearMap.inr R A B) := by
    calc
      Submodule.span R (Set.range (fun k => LinearMap.inr R A B ((v k : V) : B)))
          = Submodule.span R (Set.range (fun k => f (v k))) := rfl
      _ = (Submodule.span R (Set.range (fun k => v k))).map f := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨k, rfl⟩
              exact ⟨v k, ⟨k, rfl⟩, rfl⟩
            · rintro ⟨b, ⟨k, rfl⟩, rfl⟩
              exact ⟨k, rfl⟩
      _ = (⊤ : Submodule R V).map f := by
            rw [v.span_eq]
      _ = V.map (LinearMap.inr R A B) := by
            ext x
            constructor
            · rintro ⟨b, _hb, rfl⟩
              exact ⟨b, b.2, rfl⟩
            · rintro ⟨b, hb, rfl⟩
              exact ⟨⟨b, hb⟩, trivial, rfl⟩
  let rightFamily : J ⊕ ι → A × B :=
    Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i))
  have hrightFamily :
      rightFamily = fun s : J ⊕ ι => graphLift L (Sum.elim a u s) := by
    funext s
    cases s with
    | inl j =>
        simp [rightFamily, ha j]
    | inr i =>
        rfl
  have hright :
      Submodule.span R (Set.range rightFamily) = LinearMap.graph L := by
    rw [hrightFamily]
    exact (graph_eq_span_graphLift_of_span_eq_top L hau_span).symm
  rw [threeBlockFamily, Set.Sum.elim_range, Submodule.span_union,
    hleft, hright]

/--
TR18-006 Appendix Lemma A.1, coordinate-independence step for the pure-left plus
mixed graph block.  If the displayed `a_j, a'_i + b'_i` family is independent
and the pure-left vectors lie in `ker L`, then the first-coordinate vectors
`a_j, a'_i` are independent.
-/
theorem inlGraph_leftCoordinates_linearIndependent
    (L : A →ₗ[R] B) {J : Type z} (a : J → A) (u : ι → A)
    (ha : ∀ j, L (a j) = 0)
    (h :
      LinearIndependent R
        (Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i)))) :
    LinearIndependent R (Sum.elim a u) := by
  have hfamily :
      Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i)) =
        (fun s : J ⊕ ι => graphLift L (Sum.elim a u s)) := by
    funext s
    cases s with
    | inl j =>
        simp [ha j]
    | inr i =>
        rfl
  rw [hfamily] at h
  simpa [Function.comp_def] using LinearIndependent.of_comp (graphLift L) h

/--
TR18-006 Appendix Lemma A.1, coordinate-independence step for the full
`b_j, a_j, a'_i + b'_i` family.  The first-coordinate block `a_j, a'_i` is
independent whenever the displayed three-block family is independent and the
pure-left vectors lie in `ker L`.
-/
theorem threeBlock_leftCoordinates_linearIndependent
    (L : A →ₗ[R] B) (V : Submodule R B) {J : Type z}
    (v : Basis κ R V) (a : J → A) (u : ι → A)
    (ha : ∀ j, L (a j) = 0)
    (h : LinearIndependent R (threeBlockFamily L V v a u)) :
    LinearIndependent R (Sum.elim a u) := by
  have hright :
      LinearIndependent R
        (Sum.elim (fun j => LinearMap.inl R A B (a j)) (fun i => graphLift L (u i))) := by
    simpa [threeBlockFamily, Function.comp_def] using
      h.comp (fun s : J ⊕ ι => (Sum.inr s : κ ⊕ (J ⊕ ι))) (by
        intro x y hxy
        exact Sum.inr.inj hxy)
  exact inlGraph_leftCoordinates_linearIndependent L a u ha hright

/--
The dual `a_j, a'_i + b'_i` block from TR18-006 Appendix Lemma A.1: a pure
horizontal part together with a mixed reverse-graph part.
-/
def horizontalReverseGraphFamily (L : B →ₗ[R] A) (U : Submodule R A)
    (u : Basis ι R U) (v : Basis κ R B) : ι ⊕ κ → A × B :=
  Sum.elim (fun i => LinearMap.inl R A B ((u i : U) : A))
    (fun k => reverseGraphLift L (v k))

/--
TR18-006 Appendix Lemma A.1, horizontal-plus-reverse-graph case: the displayed
`a_j, a'_i + b'_i` family is linearly independent.
-/
theorem horizontalReverseGraph_linearIndependent
    (L : B →ₗ[R] A) (U : Submodule R A)
    (u : Basis ι R U) (v : Basis κ R B) :
    LinearIndependent R (horizontalReverseGraphFamily L U u v) := by
  have huA : LinearIndependent R (fun i => ((u i : U) : A)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun i => u i) u.linearIndependent
        (f := U.subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  have huInl :
      LinearIndependent R (fun i => LinearMap.inl R A B ((u i : U) : A)) := by
    have hker : LinearMap.ker (LinearMap.inl R A B) = ⊥ := by
      ext a
      constructor
      · intro ha
        exact congrArg Prod.fst ha
      · intro ha
        rw [Submodule.mem_bot] at ha
        rw [ha]
        simp
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun i => ((u i : U) : A)) huA
        (f := LinearMap.inl R A B) (by
          rw [hker]
          exact disjoint_bot_right)
  refine LinearIndependent.sum_type huInl
    (linearIndependent_reverseGraphLift L v.linearIndependent) ?_
  have hleft :
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A))) ≤
        LinearMap.range (LinearMap.inl R A B) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact ⟨((u i : U) : A), rfl⟩
  have hright :
      Submodule.span R (Set.range (fun k => reverseGraphLift L (v k))) ≤ reverseGraph L := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    exact reverseGraphLift_mem_reverseGraph L (v k)
  exact Disjoint.mono hleft hright (disjoint_range_inl_reverseGraph L)

/--
TR18-006 Appendix Lemma A.1, horizontal-plus-reverse-graph case: the displayed
`a_j, a'_i + b'_i` family spans exactly the horizontal part plus the reverse
graph.
-/
theorem horizontalReverseGraph_span
    (L : B →ₗ[R] A) (U : Submodule R A)
    (u : Basis ι R U) (v : Basis κ R B) :
    Submodule.span R (Set.range (horizontalReverseGraphFamily L U u v)) =
      U.map (LinearMap.inl R A B) ⊔ reverseGraph L := by
  let f : U →ₗ[R] A × B := (LinearMap.inl R A B).comp U.subtype
  have hleft :
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A))) =
        U.map (LinearMap.inl R A B) := by
    calc
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A)))
          = Submodule.span R (Set.range (fun i => f (u i))) := rfl
      _ = (Submodule.span R (Set.range (fun i => u i))).map f := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨u i, ⟨i, rfl⟩, rfl⟩
            · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
      _ = (⊤ : Submodule R U).map f := by
            rw [u.span_eq]
      _ = U.map (LinearMap.inl R A B) := by
            ext x
            constructor
            · rintro ⟨a, _ha, rfl⟩
              exact ⟨a, a.2, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ⟨⟨a, ha⟩, trivial, rfl⟩
  have hright :
      Submodule.span R (Set.range (fun k => reverseGraphLift L (v k))) = reverseGraph L :=
    (reverseGraph_eq_span_reverseGraphLift_of_span_eq_top L v.span_eq).symm
  rw [horizontalReverseGraphFamily, Set.Sum.elim_range, Submodule.span_union,
    hleft, hright]

/--
TR18-006 Appendix Lemma A.1, coordinate-independence step for the pure-right
plus mixed reverse-graph block.  If the displayed `b_j, a'_i + b'_i` family is
independent and the pure-right vectors lie in `ker L`, then the second-coordinate
vectors `b_j, b'_i` are independent.
-/
theorem inrReverseGraph_rightCoordinates_linearIndependent
    (L : B →ₗ[R] A) {J : Type z} (b : J → B) (v : κ → B)
    (hb : ∀ j, L (b j) = 0)
    (h :
      LinearIndependent R
        (Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k)))) :
    LinearIndependent R (Sum.elim b v) := by
  have hfamily :
      Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k)) =
        (fun s : J ⊕ κ => reverseGraphLift L (Sum.elim b v s)) := by
    funext s
    cases s with
    | inl j =>
        simp [hb j]
    | inr k =>
        rfl
  rw [hfamily] at h
  simpa [Function.comp_def] using LinearIndependent.of_comp (reverseGraphLift L) h

/--
The dual full `a_j, b_j, a'_i + b'_i` block from TR18-006 Appendix Lemma A.1:
pure horizontal vectors, pure right vectors in the kernel of the reverse-graph
map, and mixed reverse-graph vectors.
-/
def reverseThreeBlockFamily (L : B →ₗ[R] A) (U : Submodule R A)
    {J : Type z} (u : Basis ι R U) (b : J → B) (v : κ → B) :
    ι ⊕ (J ⊕ κ) → A × B :=
  Sum.elim (fun i => LinearMap.inl R A B ((u i : U) : A))
    (Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k)))

/--
TR18-006 Appendix Lemma A.1, dual three-block case: the displayed
`a_j, b_j, a'_i + b'_i` family is linearly independent.
-/
theorem reverseThreeBlock_linearIndependent
    (L : B →ₗ[R] A) (U : Submodule R A) {J : Type z}
    (u : Basis ι R U) (b : J → B) (v : κ → B)
    (hb : ∀ j, L (b j) = 0)
    (hbv : LinearIndependent R (Sum.elim b v)) :
    LinearIndependent R (reverseThreeBlockFamily L U u b v) := by
  have huA : LinearIndependent R (fun i => ((u i : U) : A)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun i => u i) u.linearIndependent
        (f := U.subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  have huInl :
      LinearIndependent R (fun i => LinearMap.inl R A B ((u i : U) : A)) := by
    have hker : LinearMap.ker (LinearMap.inl R A B) = ⊥ := by
      ext a
      constructor
      · intro ha
        exact congrArg Prod.fst ha
      · intro ha
        rw [Submodule.mem_bot] at ha
        rw [ha]
        simp
    simpa [Function.comp_def] using
      LinearIndependent.map (R := R) (v := fun i => ((u i : U) : A)) huA
        (f := LinearMap.inl R A B) (by
          rw [hker]
          exact disjoint_bot_right)
  have hreverse :
      LinearIndependent R
        (Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k))) := by
    have hfamily :
        Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k)) =
          (fun s : J ⊕ κ => reverseGraphLift L (Sum.elim b v s)) := by
      funext s
      cases s with
      | inl j =>
          simp [hb j]
      | inr k =>
          rfl
    rw [hfamily]
    exact linearIndependent_reverseGraphLift L hbv
  refine LinearIndependent.sum_type huInl hreverse ?_
  have hleft :
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A))) ≤
        LinearMap.range (LinearMap.inl R A B) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact ⟨((u i : U) : A), rfl⟩
  have hright :
      Submodule.span R
          (Set.range
            (Sum.elim (fun j => LinearMap.inr R A B (b j))
              (fun k => reverseGraphLift L (v k)))) ≤
        reverseGraph L := by
    rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    cases s with
    | inl j =>
        exact (inr_mem_reverseGraph_iff L (b j)).mpr (hb j)
    | inr k =>
        exact reverseGraphLift_mem_reverseGraph L (v k)
  exact Disjoint.mono hleft hright (disjoint_range_inl_reverseGraph L)

/--
TR18-006 Appendix Lemma A.1, dual three-block case: if the pure-right and mixed
second-coordinate vectors span `B`, then the displayed
`a_j, b_j, a'_i + b'_i` family spans exactly the horizontal part plus the
reverse graph.
-/
theorem reverseThreeBlock_span
    (L : B →ₗ[R] A) (U : Submodule R A) {J : Type z}
    (u : Basis ι R U) (b : J → B) (v : κ → B)
    (hb : ∀ j, L (b j) = 0)
    (hbv_span : Submodule.span R (Set.range (Sum.elim b v)) = ⊤) :
    Submodule.span R (Set.range (reverseThreeBlockFamily L U u b v)) =
      U.map (LinearMap.inl R A B) ⊔ reverseGraph L := by
  let f : U →ₗ[R] A × B := (LinearMap.inl R A B).comp U.subtype
  have hleft :
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A))) =
        U.map (LinearMap.inl R A B) := by
    calc
      Submodule.span R (Set.range (fun i => LinearMap.inl R A B ((u i : U) : A)))
          = Submodule.span R (Set.range (fun i => f (u i))) := rfl
      _ = (Submodule.span R (Set.range (fun i => u i))).map f := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨u i, ⟨i, rfl⟩, rfl⟩
            · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
      _ = (⊤ : Submodule R U).map f := by
            rw [u.span_eq]
      _ = U.map (LinearMap.inl R A B) := by
            ext x
            constructor
            · rintro ⟨a, _ha, rfl⟩
              exact ⟨a, a.2, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ⟨⟨a, ha⟩, trivial, rfl⟩
  let rightFamily : J ⊕ κ → A × B :=
    Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k))
  have hrightFamily :
      rightFamily = fun s : J ⊕ κ => reverseGraphLift L (Sum.elim b v s) := by
    funext s
    cases s with
    | inl j =>
        simp [rightFamily, hb j]
    | inr k =>
        rfl
  have hright :
      Submodule.span R (Set.range rightFamily) = reverseGraph L := by
    rw [hrightFamily]
    exact (reverseGraph_eq_span_reverseGraphLift_of_span_eq_top L hbv_span).symm
  rw [reverseThreeBlockFamily, Set.Sum.elim_range, Submodule.span_union,
    hleft, hright]

/--
TR18-006 Appendix Lemma A.1, coordinate-independence step for the dual full
`a_j, b_j, a'_i + b'_i` family.  The second-coordinate block `b_j, b'_i` is
independent whenever the displayed dual three-block family is independent and
the pure-right vectors lie in `ker L`.
-/
theorem reverseThreeBlock_rightCoordinates_linearIndependent
    (L : B →ₗ[R] A) (U : Submodule R A) {J : Type z}
    (u : Basis ι R U) (b : J → B) (v : κ → B)
    (hb : ∀ j, L (b j) = 0)
    (h : LinearIndependent R (reverseThreeBlockFamily L U u b v)) :
    LinearIndependent R (Sum.elim b v) := by
  have hright :
      LinearIndependent R
        (Sum.elim (fun j => LinearMap.inr R A B (b j)) (fun k => reverseGraphLift L (v k))) := by
    simpa [reverseThreeBlockFamily, Function.comp_def] using
      h.comp (fun s : J ⊕ κ => (Sum.inr s : ι ⊕ (J ⊕ κ))) (by
        intro x y hxy
        exact Sum.inr.inj hxy)
  exact inrReverseGraph_rightCoordinates_linearIndependent L b v hb hright

end AppendixA1
end Grassmann.Pseudorandom
