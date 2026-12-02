import Grassmann.Pseudorandom.AppendixA.MixedProjection
import Grassmann.Pseudorandom.ThreeRow.QuotientTransport

/-!
# Mixed-projection synchronization after quotienting

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), applies Appendix Lemma A.1 to the image of the third rowspace after
quotienting by `A ⊓ B`. The mixed block may be parametrized by either projection. This file
shows that transporting the mixed basis through the canonical first-to-second projection
equivalence (and back) gives the same quotient, image and lifted third-row families.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v x y z

variable {K : Type u} {E : Type v} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

@[simp] theorem quotientByInfA1SndFamily_fstSndRangeBasis
    {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1SndFamily M hMInl u v (productFstSndRangeBasis M hMInr hMInl m) s =
      quotientByInfA1FstFamily M hMInr u v m s := by
  simp [quotientByInfA1SndFamily, quotientByInfA1FstFamily]
  exact congrArg
    (submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B))
    (productA1SndFamily_fstSndRangeBasis
      (quotientByInfThirdPairCoordinates A B C) M hMInr hMInl u v m s)

@[simp] theorem quotientByInfA1FstFamily_sndFstRangeBasis
    {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1FstFamily M hMInr u v (productSndFstRangeBasis M hMInr hMInl m) s =
      quotientByInfA1SndFamily M hMInl u v m s := by
  simp [quotientByInfA1SndFamily, quotientByInfA1FstFamily]
  exact congrArg
    (submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B))
    (productA1FstFamily_sndFstRangeBasis
      (quotientByInfThirdPairCoordinates A B C) M hMInr hMInl u v m s)

@[simp] theorem quotientByInfA1SndImageFamily_fstSndRangeBasis
    {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1SndImageFamily M hMle hMInl u v
        (productFstSndRangeBasis M hMInr hMInl m) s =
      quotientByInfA1FstImageFamily M hMle hMInr u v m s := by
  ext
  simp [quotientByInfA1SndImageFamily, quotientByInfA1FstImageFamily]

@[simp] theorem quotientByInfA1FstImageFamily_sndFstRangeBasis
    {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1FstImageFamily M hMle hMInr u v
        (productSndFstRangeBasis M hMInr hMInl m) s =
      quotientByInfA1SndImageFamily M hMle hMInl u v m s := by
  ext
  simp [quotientByInfA1SndImageFamily, quotientByInfA1FstImageFamily]

@[simp] theorem quotientByInfA1SndLiftFamily_fstSndRangeBasis
    {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1SndLiftFamily hABC M hMle hMInl u v
        (productFstSndRangeBasis M hMInr hMInl m) s =
      quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m s := by
  simp [quotientByInfA1SndLiftFamily, quotientByInfA1FstLiftFamily]

@[simp] theorem quotientByInfA1FstLiftFamily_sndFstRangeBasis
    {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfA1FstLiftFamily hABC M hMle hMInr u v
        (productSndFstRangeBasis M hMInr hMInl m) s =
      quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m s := by
  simp [quotientByInfA1SndLiftFamily, quotientByInfA1FstLiftFamily]

end Grassmann.Pseudorandom
