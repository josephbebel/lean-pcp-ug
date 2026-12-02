import Grassmann.Pseudorandom.AppendixA.ProductDimension
import Grassmann.Pseudorandom.AppendixA.BoxCoordinates

/-!
# Lemma A.1 dimension count after restricting to a box

The proof of Lemma A.3 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the basis of `W ⊆ P ⊕ Q` used in §5.4 for the
families `A₈, …, A₁₁`, applies the product split of Lemma A.1 (pure-left vectors `(a, 0)`,
pure-right vectors `(0, b)` and mixed vectors `(a', b')`) after restricting to a coordinate box
`A₀ × B₀`. This file proves the resulting cardinality equality: when the
restricted submodule projects onto both `A₀` and `B₀` and these have the same finrank, the two
pure coordinate blocks of any Lemma A.1 split have the same number of vectors.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {A : Type v} {B : Type w}
variable {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup A] [AddCommGroup B]
variable [Module K A] [Module K B]

/--
The Lemma A.1 pure-coordinate cardinality equality in box coordinates. Let `C ≤ A × B`,
with `finrank A₀ = finrank B₀`, and suppose `productBoxRestriction C A₀ B₀` projects onto `A₀` and
onto `B₀`. Then for any Lemma A.1 split `M` of `D = productBoxCoordinates C A₀ B₀` (a complement
of the pure part of `D` inside `D`, meeting both axes trivially), bases of the left and right
pure-coordinate parts of `D` have the same cardinality.
-/
theorem card_productPureLeftCoord_productBoxCoordinates_basis_eq_productPureRightCoord_basis_of_top
    [Fintype ι] [Fintype κ] [Fintype τ]
    {C : Submodule K (A × B)} {A₀ : Submodule K A} {B₀ : Submodule K B}
    {M : Submodule K (A₀ × B₀)}
    (hfin : Module.finrank K A₀ = Module.finrank K B₀)
    (hfst : productFstRange (productBoxRestriction C A₀ B₀) = A₀)
    (hsnd : productSndRange (productBoxRestriction C A₀ B₀) = B₀)
    (hM : M ≤ productBoxCoordinates C A₀ B₀)
    (hMInr : Disjoint M (LinearMap.range (LinearMap.inr K A₀ B₀)))
    (hMInl : Disjoint M (LinearMap.range (LinearMap.inl K A₀ B₀)))
    (hPureDis : Disjoint (productPurePart (productBoxCoordinates C A₀ B₀)) M)
    (hSup : productPurePart (productBoxCoordinates C A₀ B₀) ⊔ M =
      productBoxCoordinates C A₀ B₀)
    (u : Basis ι K (productPureLeftCoord (productBoxCoordinates C A₀ B₀)))
    (v : Basis κ K (productPureRightCoord (productBoxCoordinates C A₀ B₀)))
    (m : Basis τ K (productFstRange M)) :
    Fintype.card ι = Fintype.card κ := by
  exact card_productPureLeftCoord_basis_eq_productPureRightCoord_basis_of_top
    (C := productBoxCoordinates C A₀ B₀) (M := M) hfin
    ((productFstRange_productBoxCoordinates_eq_top_iff C A₀ B₀).2 hfst)
    ((productSndRange_productBoxCoordinates_eq_top_iff C A₀ B₀).2 hsnd)
    hM hMInr hMInl hPureDis hSup u v m

end Grassmann.Pseudorandom
