import Grassmann.Subspace.DirectSumBasis
import Grassmann.Pseudorandom.ThreeRow.QuotientMoreover

/-!
# Shared/private bases for the three-row normal form

For Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): bases of the first two rowspaces `A` and `B`, each consisting of a
basis of the shared part `A ⊓ B` followed by private vectors pulled back from the bases that
Appendix Lemma A.1 produces in the quotient by `A ⊓ B`. These are the first two rowspace bases
of the Lemma 4.6 normal form.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} {E : Type v} {ω : Type w} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/--
The Lemma 4.6 first-rowspace basis: shared `A ⊓ B` vectors followed by the
private `A` vectors pulled back from the first-coordinate A.1 quotient basis.
-/
def quotientByInfA1FstFirstRowBasis {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : Basis (ω ⊕ (ι ⊕ τ)) K ↥A :=
  (submodulePairSumBasisSup (A ⊓ B) U hUdis w
      (quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        u v m)).map
    (LinearEquiv.ofEq _ _ hUsup)

@[simp] theorem quotientByInfA1FstFirstRowBasis_apply_shared
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (i : ω) :
    ((quotientByInfA1FstFirstRowBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        w u v m (Sum.inl i) : ↥A) : E) =
      w i := by
  simp [quotientByInfA1FstFirstRowBasis]

@[simp] theorem quotientByInfA1FstFirstRowBasis_apply_private
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : ι ⊕ τ) :
    ((quotientByInfA1FstFirstRowBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
        w u v m (Sum.inr s) : ↥A) : E) =
      quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup u v m s := by
  simp [quotientByInfA1FstFirstRowBasis]

/--
The Lemma 4.6 second-rowspace basis: shared `A ⊓ B` vectors followed by the
private `B` vectors pulled back from the second-coordinate A.1 quotient basis.
-/
def quotientByInfA1SndSecondRowBasis {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) : Basis (ω ⊕ (ι ⊕ τ)) K ↥B :=
  (submodulePairSumBasisSup (A ⊓ B) V hVdis w
      (quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        u v m)).map
    (LinearEquiv.ofEq _ _ hVsup)

@[simp] theorem quotientByInfA1SndSecondRowBasis_apply_shared
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (i : ω) :
    ((quotientByInfA1SndSecondRowBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        w u v m (Sum.inl i) : ↥B) : E) =
      w i := by
  simp [quotientByInfA1SndSecondRowBasis]

@[simp] theorem quotientByInfA1SndSecondRowBasis_apply_private
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (w : Basis ω K ↥(A ⊓ B))
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : ι ⊕ τ) :
    ((quotientByInfA1SndSecondRowBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
        w u v m (Sum.inr s) : ↥B) : E) =
      quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup u v m s := by
  simp [quotientByInfA1SndSecondRowBasis]

end Grassmann.Pseudorandom
