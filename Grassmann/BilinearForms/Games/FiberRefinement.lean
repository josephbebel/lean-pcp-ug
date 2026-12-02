import Grassmann.BilinearForms.Games.LinePlaneBridge

/-!
# Binary fiber refinements of projection games

This file builds a refinement for the refined split view `EdgeProjectionGame.refinedSplitView` of a
projection game whose fibers have binary affine coordinates: on each edge, a second-prover answer
`b` is identified with a pair `(proj e b, w)` with `w ∈ F₂^r`.  For each view `j` a nonzero
direction `h` partitions the vector coordinate `w` into the affine lines `w + span{h}`, and the
refinement records the line containing `w`, relabeled into a fixed quotient
`F₂^r / span{reference}`.  Every joint refined fiber then has exactly two answers, so the refined
split view is two-to-one (`refinedSplitView_isTwoToOne`).
-/

namespace Grassmann.BilinearForms

open Grassmann.Affine Grassmann.BilinearForms Games

noncomputable section

namespace AffineLinePlaneGame

variable {K V : Type*}
variable [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
variable [FiniteDimensional K V]

/-- The quotient map `V → V/W` followed by the relabeling `quotientRelabel W W₀` into the fixed
quotient `V/W₀`. -/
def quotientRelabelVectorMap {d : ℕ} (W W₀ : LinFlat K V d) :
    V →ₗ[K] (V ⧸ W₀.carrier) :=
  (quotientRelabel W W₀).toLinearMap.comp W.carrier.mkQ

omit [Fintype K] [Fintype V] in
@[simp]
theorem quotientRelabelVectorMap_apply {d : ℕ} (W W₀ : LinFlat K V d)
    (x : V) :
    quotientRelabelVectorMap W W₀ x =
      quotientRelabel W W₀ (Submodule.Quotient.mk x) := by
  rfl

omit [Fintype K] [Fintype V] in
/-- Relabeling does not change the kernel of the canonical quotient map. -/
theorem quotientRelabelVectorMap_ker {d : ℕ} (W W₀ : LinFlat K V d) :
    (quotientRelabelVectorMap W W₀).ker = W.carrier := by
  ext x
  simp [quotientRelabelVectorMap]

/-- An explicit fiber of the relabeled quotient map on ambient vectors. -/
def quotientRelabelVectorFiberFinset {d : ℕ} (W W₀ : LinFlat K V d)
    (z : V ⧸ W₀.carrier) : Finset V := by
  classical
  exact Finset.univ.filter fun x => quotientRelabelVectorMap W W₀ x = z

/-- The elements of `quotientRelabelVectorFiberFinset W W₀ z`, as a subtype of `V` cut out by the
equation `quotientRelabelVectorMap W W₀ x = z`. -/
def quotientRelabelVectorFiberSubtypeEquiv {d : ℕ}
    (W W₀ : LinFlat K V d) (z : V ⧸ W₀.carrier) :
    ↥(quotientRelabelVectorFiberFinset W W₀ z) ≃
      {x : V // quotientRelabelVectorMap W W₀ x = z} := by
  classical
  exact
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x =>
        ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype K] [Fintype V] in
/-- The relabeled quotient map is onto. -/
theorem quotientRelabelVectorMap_surjective {d : ℕ}
    (W W₀ : LinFlat K V d) :
    Function.Surjective (quotientRelabelVectorMap W W₀) := by
  intro z
  let q := (quotientRelabel W W₀).symm z
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective W.carrier q
  refine ⟨x, ?_⟩
  rw [quotientRelabelVectorMap_apply, hx]
  exact (quotientRelabel W W₀).apply_symm_apply z

/-- Every fiber of a relabeled dimension-`d` quotient has the cardinality of
the direction subspace, namely `|K|^d`. -/
theorem quotientRelabelVectorFiber_card {d : ℕ}
    (W W₀ : LinFlat K V d) (z : V ⧸ W₀.carrier) :
    (quotientRelabelVectorFiberFinset W W₀ z).card =
      Fintype.card K ^ d := by
  classical
  let x₀ := Classical.choose (quotientRelabelVectorMap_surjective W W₀ z)
  have hx₀ : quotientRelabelVectorMap W W₀ x₀ = z :=
    Classical.choose_spec (quotientRelabelVectorMap_surjective W W₀ z)
  calc
    (quotientRelabelVectorFiberFinset W W₀ z).card =
        Fintype.card ↥(quotientRelabelVectorFiberFinset W W₀ z) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {x : V // quotientRelabelVectorMap W W₀ x = z} :=
      Fintype.card_congr (quotientRelabelVectorFiberSubtypeEquiv W W₀ z)
    _ = Fintype.card (quotientRelabelVectorMap W W₀).ker :=
      Fintype.card_congr
        (linearMapFiberEquivKer (quotientRelabelVectorMap W W₀) z x₀ hx₀)
    _ = Fintype.card W.carrier := by
      apply Fintype.card_congr
      exact Set.equivOfEq (congrArg (fun S : Submodule K V => (S : Set V))
        (quotientRelabelVectorMap_ker W W₀))
    _ = Fintype.card K ^ Module.finrank K W.carrier :=
      Module.card_eq_pow_finrank
    _ = Fintype.card K ^ d := by
      rw [W.finrank_eq]

end AffineLinePlaneGame

namespace BinaryFiberRefinement

open Grassmann.BilinearForms.AffineLinePlaneGame EdgeProjectionGame

variable {X Y A B E J : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [Fintype J]

/-- The binary affine-line refinement: an answer `b` on edge `e` in view `j` is sent to the coset of
its vector coordinate `(coord e b).2` modulo the line spanned by the direction
`direction e j (proj e b)`, relabeled into the fixed quotient by the line of `reference`. -/
def refinement {r : ℕ} (G : EdgeProjectionGame X Y A B E)
    (coord : E → (B ≃ A × (Fin r → F2)))
    (direction : E → J → A → NonzeroVector r)
    (reference : NonzeroVector r) (e : E) (j : J) (b : B) :
    (Fin r → F2) ⧸ (binaryDirectionLine reference).carrier :=
  quotientRelabel
    (binaryDirectionLine (direction e j (G.proj e b)))
    (binaryDirectionLine reference)
    (Submodule.Quotient.mk ((coord e b).2))

/-- Binary affine fiber coordinates identify a refined game fiber with one affine
line in the binary vector coordinate. -/
def refinedFiberEquiv {r : ℕ} (G : EdgeProjectionGame X Y A B E)
    (coord : E → (B ≃ A × (Fin r → F2)))
    (hcoord : ∀ e b, G.proj e b = (coord e b).1)
    (direction : E → J → A → NonzeroVector r)
    (reference : NonzeroVector r) (e : E) (j : J) (a : A)
    (z : (Fin r → F2) ⧸ (binaryDirectionLine reference).carrier) :
    ↥(G.refinedSplitViewFiberFinset
      (refinement G coord direction reference) e j a z) ≃
      ↥(quotientRelabelVectorFiberFinset
        (binaryDirectionLine (direction e j a))
        (binaryDirectionLine reference) z) := by
  classical
  exact
    { toFun := fun b => ⟨(coord e b.1).2, by
        have hb := (Finset.mem_filter.mp b.2).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [quotientRelabelVectorMap_apply]
        have hrefine := hb.2
        change quotientRelabel
          (binaryDirectionLine (direction e j (G.proj e b.1)))
          (binaryDirectionLine reference)
          (Submodule.Quotient.mk (coord e b.1).2) = z at hrefine
        rw [hb.1] at hrefine
        exact hrefine⟩
      invFun := fun x => ⟨(coord e).symm (a, x.1), by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hround := (coord e).apply_symm_apply (a, x.1)
        have hproj : G.proj e ((coord e).symm (a, x.1)) = a := by
          rw [hcoord]
          exact congrArg Prod.fst hround
        refine ⟨hproj, ?_⟩
        change quotientRelabel
          (binaryDirectionLine
            (direction e j (G.proj e ((coord e).symm (a, x.1)))))
          (binaryDirectionLine reference)
          (Submodule.Quotient.mk ((coord e ((coord e).symm (a, x.1))).2)) = z
        rw [hproj]
        rw [show (coord e ((coord e).symm (a, x.1))).2 = x.1 from
          congrArg Prod.snd hround]
        rw [← quotientRelabelVectorMap_apply]
        exact (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun b => by
        apply Subtype.ext
        change (coord e).symm (a, (coord e b.1).2) = b.1
        apply (coord e).injective
        rw [(coord e).apply_symm_apply]
        apply Prod.ext
        · exact (Finset.mem_filter.mp b.2).2.1.symm.trans (hcoord e b.1)
        · rfl
      right_inv := fun x => by
        apply Subtype.ext
        exact congrArg Prod.snd ((coord e).apply_symm_apply (a, x.1)) }

/-- Every joint fiber of the binary affine-line refinement has exactly two
source answers. -/
theorem refinedFiber_card_two {r : ℕ}
    (G : EdgeProjectionGame X Y A B E)
    (coord : E → (B ≃ A × (Fin r → F2)))
    (hcoord : ∀ e b, G.proj e b = (coord e b).1)
    (direction : E → J → A → NonzeroVector r)
    (reference : NonzeroVector r) (e : E) (j : J) (a : A)
    (z : (Fin r → F2) ⧸ (binaryDirectionLine reference).carrier) :
    (G.refinedSplitViewFiberFinset
      (refinement G coord direction reference) e j a z).card = 2 := by
  classical
  calc
    (G.refinedSplitViewFiberFinset
        (refinement G coord direction reference) e j a z).card =
        Fintype.card ↥(G.refinedSplitViewFiberFinset
          (refinement G coord direction reference) e j a z) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ↥(quotientRelabelVectorFiberFinset
          (binaryDirectionLine (direction e j a))
          (binaryDirectionLine reference) z) :=
      Fintype.card_congr
        (refinedFiberEquiv G coord hcoord direction reference e j a z)
    _ = (quotientRelabelVectorFiberFinset
          (binaryDirectionLine (direction e j a))
          (binaryDirectionLine reference) z).card :=
      Fintype.card_coe _
    _ = Fintype.card F2 ^ 1 :=
      quotientRelabelVectorFiber_card
        (binaryDirectionLine (direction e j a))
        (binaryDirectionLine reference) z
    _ = 2 := by
      rw [pow_one, ZMod.card]

/-- For any projection game with binary affine fiber coordinates compatible with its projection,
the refined split view built from the binary affine-line refinement is two-to-one. -/
theorem refinedSplitView_isTwoToOne {r : ℕ}
    [Nonempty J]
    (G : EdgeProjectionGame X Y A B E)
    (coord : E → (B ≃ A × (Fin r → F2)))
    (hcoord : ∀ e b, G.proj e b = (coord e b).1)
    (direction : E → J → A → NonzeroVector r)
    (reference : NonzeroVector r) :
    (G.refinedSplitView J
      ((Fin r → F2) ⧸ (binaryDirectionLine reference).carrier)
      (refinement G coord direction reference)).IsDToOne 2 := by
  apply G.refinedSplitView_isDToOne_of_fiber_card
  exact refinedFiber_card_two G coord hcoord direction reference

end BinaryFiberRefinement

end

end Grassmann.BilinearForms
