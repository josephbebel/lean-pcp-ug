import Grassmann.Pseudorandom.AppendixA.ProductMoreover
import Grassmann.Pseudorandom.ThreeRow.PrivateQuotient

/-!
# Quotient transport for the "moreover" hypotheses in Lemma 4.6

In Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), after quotienting by `A ⊓ B`, the additional assumptions
`A ≤ B ⊔ C` and `B ≤ A ⊔ C` become the product-coordinate hypotheses of the "moreover" part of
Appendix Lemma A.1. The file then builds the resulting A.1 bases of the quotient images of `A`
and `B` and pulls them back to complements of `A ⊓ B` inside `A` and `B`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v x y z

variable {K : Type u} {E : Type v}
variable {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/--
If `A ≤ B ⊔ C`, then in the quotient product coordinates the left axis is
contained in the sum of the right axis and the transported coordinates of `C`.
-/
theorem quotientByInfPairInlRange_le_inr_sup_thirdPairCoordinates {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) :
    quotientByInfPairInlRange A B ≤
      quotientByInfPairInrRange A B ⊔ quotientByInfThirdPairCoordinates A B C := by
  rintro x ⟨a, rfl⟩
  rcases a.2 with ⟨a0, ha0A, hqa0⟩
  have haSup : a0 ∈ B ⊔ C := hA ha0A
  rcases Submodule.mem_sup.mp haSup with ⟨b, hbB, c, hcC, hsum⟩
  let qb : quotientByInfSecondImage A B :=
    ⟨(A ⊓ B).mkQ b, ⟨b, hbB, rfl⟩⟩
  let d : quotientByInfPairAmbient A B := (a, -qb)
  have hd : d ∈ quotientByInfThirdPairCoordinates A B C := by
    change submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
        d ∈ quotientByInfThirdImage A B C
    change (a : E ⧸ (A ⊓ B)) + (-qb : E ⧸ (A ⊓ B)) ∈
      quotientByInfThirdImage A B C
    refine ⟨c, hcC, ?_⟩
    rw [← hqa0, ← hsum]
    rw [map_add]
    simp [qb]
  have hright : (0, qb) ∈ quotientByInfPairInrRange A B := ⟨qb, rfl⟩
  convert Submodule.add_mem_sup hright hd using 1
  ext <;> simp [d]

/--
If `B ≤ A ⊔ C`, then in the quotient product coordinates the right axis is
contained in the sum of the left axis and the transported coordinates of `C`.
-/
theorem quotientByInfPairInrRange_le_inl_sup_thirdPairCoordinates {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C) :
    quotientByInfPairInrRange A B ≤
      quotientByInfPairInlRange A B ⊔ quotientByInfThirdPairCoordinates A B C := by
  rintro x ⟨b, rfl⟩
  rcases b.2 with ⟨b0, hb0B, hqb0⟩
  have hbSup : b0 ∈ A ⊔ C := hB hb0B
  rcases Submodule.mem_sup.mp hbSup with ⟨a, haA, c, hcC, hsum⟩
  let qa : quotientByInfFirstImage A B :=
    ⟨(A ⊓ B).mkQ a, ⟨a, haA, rfl⟩⟩
  let d : quotientByInfPairAmbient A B := (-qa, b)
  have hd : d ∈ quotientByInfThirdPairCoordinates A B C := by
    change submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
        d ∈ quotientByInfThirdImage A B C
    change (-qa : E ⧸ (A ⊓ B)) + (b : E ⧸ (A ⊓ B)) ∈
      quotientByInfThirdImage A B C
    refine ⟨c, hcC, ?_⟩
    rw [← hqb0, ← hsum]
    rw [map_add]
    simp [qa]
  have hleft : (qa, 0) ∈ quotientByInfPairInlRange A B := ⟨qa, rfl⟩
  convert Submodule.add_mem_sup hleft hd using 1
  ext <;> simp [d]

/--
The first-coordinate Appendix A.1 family in quotient product coordinates: the pure-left basis
`u` followed by the first coordinates of the mixed basis `m`.
-/
def quotientByInfA1FstCoordinateFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : ι ⊕ τ → quotientByInfFirstImage A B :=
  productA1FstCoordinateFamily (quotientByInfThirdPairCoordinates A B C) M u m

/--
The second-coordinate Appendix A.1 family in quotient product coordinates: the pure-right basis
`v` followed by the second coordinates of the mixed basis `m`.
-/
def quotientByInfA1SndCoordinateFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) : ι ⊕ τ → quotientByInfSecondImage A B :=
  productA1SndCoordinateFamily (quotientByInfThirdPairCoordinates A B C) M v m

/-- The quotient first-coordinate family is linearly independent. -/
theorem linearIndependent_quotientByInfA1FstCoordinateFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (quotientByInfA1FstCoordinateFamily M u m) := by
  exact linearIndependent_productA1FstCoordinateFamily hMle hMInr hPureDis u v m

/-- The quotient second-coordinate family is linearly independent. -/
theorem linearIndependent_quotientByInfA1SndCoordinateFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (quotientByInfA1SndCoordinateFamily M v m) := by
  exact linearIndependent_productA1SndCoordinateFamily hMle hMInl hPureDis u v m

/--
Under `A ≤ B ⊔ C`, the first-coordinate A.1 family spans the quotient image of
`A`.
-/
theorem span_quotientByInfA1FstCoordinateFamily_eq_top {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (quotientByInfA1FstCoordinateFamily M u m)) = ⊤ := by
  exact span_productA1FstCoordinateFamily_eq_top
    (quotientByInfPairInlRange_le_inr_sup_thirdPairCoordinates hA) hMInr hSup u v m

/--
Under `B ≤ A ⊔ C`, the second-coordinate A.1 family spans the quotient image of
`B`.
-/
theorem span_quotientByInfA1SndCoordinateFamily_eq_top {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (quotientByInfA1SndCoordinateFamily M v m)) = ⊤ := by
  exact span_productA1SndCoordinateFamily_eq_top
    (quotientByInfPairInrRange_le_inl_sup_thirdPairCoordinates hB) hMInl hSup u v m

/-- The first-coordinate A.1 basis of the quotient image of `A`. -/
def quotientByInfA1FstCoordinateBasis {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Basis (ι ⊕ τ) K (quotientByInfFirstImage A B) :=
  Basis.mk (linearIndependent_quotientByInfA1FstCoordinateFamily M hMle hMInr hPureDis u v m)
    (by
      rw [span_quotientByInfA1FstCoordinateFamily_eq_top hA M hMInr hSup u v m])

/-- The second-coordinate A.1 basis of the quotient image of `B`. -/
def quotientByInfA1SndCoordinateBasis {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Basis (ι ⊕ τ) K (quotientByInfSecondImage A B) :=
  Basis.mk (linearIndependent_quotientByInfA1SndCoordinateFamily M hMle hMInl hPureDis u v m)
    (by
      rw [span_quotientByInfA1SndCoordinateFamily_eq_top hB M hMInl hSup u v m])

/--
The first-coordinate A.1 basis pulled back to a private complement of
`A ⊓ B` inside `A`.
-/
def quotientByInfA1FstPrivateBasis {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : Basis (ι ⊕ τ) K U :=
  (quotientByInfA1FstCoordinateBasis hA M hMle hMInr hPureDis hSup u v m).map
    (quotientByInfFirstPrivateEquiv hU hUdis hUsup).symm

/--
The second-coordinate A.1 basis pulled back to a private complement of
`A ⊓ B` inside `B`.
-/
def quotientByInfA1SndPrivateBasis {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) : Basis (ι ⊕ τ) K V :=
  (quotientByInfA1SndCoordinateBasis hB M hMle hMInl hPureDis hSup u v m).map
    (quotientByInfSecondPrivateEquiv hV hVdis hVsup).symm

@[simp] theorem quotientByInfFirstPrivateEquiv_fstPrivateBasis
    {A B C U : Submodule K E}
    (hA : A ≤ B ⊔ C)
    (hU : U ≤ A) (hUdis : Disjoint (A ⊓ B) U) (hUsup : (A ⊓ B) ⊔ U = A)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : ι ⊕ τ) :
    quotientByInfFirstPrivateEquiv hU hUdis hUsup
        (quotientByInfA1FstPrivateBasis hA hU hUdis hUsup M hMle hMInr hPureDis hSup
          u v m s) =
      quotientByInfA1FstCoordinateBasis hA M hMle hMInr hPureDis hSup u v m s := by
  simp [quotientByInfA1FstPrivateBasis]

@[simp] theorem quotientByInfSecondPrivateEquiv_sndPrivateBasis
    {A B C V : Submodule K E}
    (hB : B ≤ A ⊔ C)
    (hV : V ≤ B) (hVdis : Disjoint (A ⊓ B) V) (hVsup : (A ⊓ B) ⊔ V = B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis κ K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis ι K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : ι ⊕ τ) :
    quotientByInfSecondPrivateEquiv hV hVdis hVsup
        (quotientByInfA1SndPrivateBasis hB hV hVdis hVsup M hMle hMInl hPureDis hSup
          u v m s) =
      quotientByInfA1SndCoordinateBasis hB M hMle hMInl hPureDis hSup u v m s := by
  simp [quotientByInfA1SndPrivateBasis]

end Grassmann.Pseudorandom
