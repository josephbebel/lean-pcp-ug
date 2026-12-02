import Grassmann.Pseudorandom.ThreeRow.CanonicalBasis

/-!
# Block sizes in the three-row normal form

In Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), after the common prefix is removed the three remaining rowspaces
still have the same dimension. Comparing the canonical bases then forces the shared `w` block
and the two pure tail blocks to have the same size. This is why the Section 4 Fourier normal
form has one parameter `m` for both the shared block and the private tail blocks.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v w x y z

variable {K : Type u} [DivisionRing K]

/--
If bases have index shapes `S ⊕ (M ⊕ L)` and `M ⊕ (L ⊕ R)` for vector spaces
of the same finite dimension, then the unmatched index blocks `S` and `R` have
the same cardinality.
-/
theorem card_leftBlock_eq_rightBlock_of_threeRowBasis_finrank_eq
    {S M L R : Type v} [Fintype S] [Fintype M] [Fintype L] [Fintype R]
    {A : Type w} {C : Type x} [AddCommGroup A] [AddCommGroup C]
    [Module K A] [Module K C]
    (bA : Basis (S ⊕ (M ⊕ L)) K A) (bC : Basis (M ⊕ (L ⊕ R)) K C)
    (hfin : Module.finrank K A = Module.finrank K C) :
    Fintype.card S = Fintype.card R := by
  have hcard :
      Fintype.card (S ⊕ (M ⊕ L)) = Fintype.card (M ⊕ (L ⊕ R)) := by
    exact (Module.finrank_eq_card_basis bA).symm.trans
      (hfin.trans (Module.finrank_eq_card_basis bC))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum] at hcard
  omega

/--
If two bases have index shapes `S ⊕ (M ⊕ L)` and `S ⊕ (M ⊕ R)` for vector spaces of the same
finite dimension, then the tail blocks `L` and `R` have the same cardinality.

This compares the first and second rowspaces, which share the `S = A ⊓ B` head and the mixed
middle block `M`, so it uses only `finrank A = finrank B`.
-/
theorem card_tailBlock_eq_of_twoRowBasis_finrank_eq
    {S M L R : Type v} [Fintype S] [Fintype M] [Fintype L] [Fintype R]
    {A : Type w} {B : Type x} [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B]
    (bA : Basis (S ⊕ (M ⊕ L)) K A) (bB : Basis (S ⊕ (M ⊕ R)) K B)
    (hfin : Module.finrank K A = Module.finrank K B) :
    Fintype.card L = Fintype.card R := by
  have hcard :
      Fintype.card (S ⊕ (M ⊕ L)) = Fintype.card (S ⊕ (M ⊕ R)) := by
    exact (Module.finrank_eq_card_basis bA).symm.trans
      (hfin.trans (Module.finrank_eq_card_basis bB))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum] at hcard
  omega

/--
If bases have index shapes `S ⊕ (M ⊕ R)` and `M ⊕ (L ⊕ R)` for vector spaces
of the same finite dimension, then the unmatched index blocks `S` and `L` have
the same cardinality.
-/
theorem card_leftBlock_eq_middleLeftBlock_of_threeRowBasis_finrank_eq
    {S M L R : Type v} [Fintype S] [Fintype M] [Fintype L] [Fintype R]
    {B : Type w} {C : Type x} [AddCommGroup B] [AddCommGroup C]
    [Module K B] [Module K C]
    (bB : Basis (S ⊕ (M ⊕ R)) K B) (bC : Basis (M ⊕ (L ⊕ R)) K C)
    (hfin : Module.finrank K B = Module.finrank K C) :
    Fintype.card S = Fintype.card L := by
  have hcard :
      Fintype.card (S ⊕ (M ⊕ R)) = Fintype.card (M ⊕ (L ⊕ R)) := by
    exact (Module.finrank_eq_card_basis bB).symm.trans
      (hfin.trans (Module.finrank_eq_card_basis bC))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum] at hcard
  omega

/--
In the Lemma 4.6 canonical bases, equal dimensions of the first and third
rowspaces force the shared `w` block and pure-right `z_tail` block to have the
same finite cardinality.
-/
theorem ThreeRowNormalForm.sharedIndex_card_eq_pureRightIndex_card
    {E : Type v} [AddCommGroup E] [Module K E]
    {A B C : Submodule K E}
    [Fintype (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))]
    [Fintype (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))]
    (hA : A ≤ B ⊔ C) (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hfin : Module.finrank K A = Module.finrank K C) :
    Fintype.card (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) := by
  exact card_leftBlock_eq_rightBlock_of_threeRowBasis_finrank_eq
    (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA)
    (ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC)
    hfin

/--
In the Lemma 4.6 canonical bases, equal dimensions of the second and third
rowspaces force the shared `w` block and pure-left `y_tail` block to have the
same finite cardinality.
-/
theorem ThreeRowNormalForm.sharedIndex_card_eq_pureLeftIndex_card
    {E : Type v} [AddCommGroup E] [Module K E]
    {A B C : Submodule K E}
    [Fintype (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))]
    [Fintype (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))]
    (hB : B ≤ A ⊔ C) (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hfin : Module.finrank K B = Module.finrank K C) :
    Fintype.card (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) := by
  exact card_leftBlock_eq_middleLeftBlock_of_threeRowBasis_finrank_eq
    (ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB)
    (ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C) hC hABC)
    hfin

/--
The two pure tail blocks in Lemma 4.6 have the same finite cardinality as soon as the first two
rowspaces have the same finite rank.

The pure-left block sits in the first-rowspace canonical basis (shape
`(A ⊓ B) ⊕ (mixed ⊕ pureLeft)`) and the pure-right block in the second-rowspace basis (shape
`(A ⊓ B) ⊕ (mixed ⊕ pureRight)`), so the shared head and the mixed middle cancel and only
`finrank A = finrank B` is used. Compare
`ThreeRowNormalForm.pureLeftIndex_card_eq_pureRightIndex_card`, which assumes that all three
rowspaces have the same rank.
-/
theorem ThreeRowNormalForm.pureLeftIndex_card_eq_pureRightIndex_card_of_finrank_fst_eq_snd
    {E : Type v} [AddCommGroup E] [Module K E]
    {A B C : Submodule K E}
    [Fintype (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))]
    [Fintype (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hAB : Module.finrank K ↥A = Module.finrank K ↥B) :
    Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) :=
  card_tailBlock_eq_of_twoRowBasis_finrank_eq
    (ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA)
    (ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB)
    hAB

/--
Consequently the two pure tail blocks in Lemma 4.6 have the same finite
cardinality when all three rowspaces have the same dimension.
-/
theorem ThreeRowNormalForm.pureLeftIndex_card_eq_pureRightIndex_card
    {E : Type v} [AddCommGroup E] [Module K E]
    {A B C : Submodule K E}
    [Fintype (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))]
    [Fintype (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))]
    [Fintype (Basis.ofVectorSpaceIndex K
      (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (hAC : Module.finrank K A = Module.finrank K C)
    (hBC : Module.finrank K B = Module.finrank K C) :
    Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) =
      Fintype.card (Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) := by
  have hleft :=
    ThreeRowNormalForm.sharedIndex_card_eq_pureLeftIndex_card
      (A := A) (B := B) (C := C) hB hC hABC hBC
  have hright :=
    ThreeRowNormalForm.sharedIndex_card_eq_pureRightIndex_card
      (A := A) (B := B) (C := C) hA hC hABC hAC
  exact hleft.symm.trans hright

/--
Finrank form of the first Lemma 4.6 dimension consequence: equal dimensions of
the first and third rowspaces force the shared block and pure-right tail to
have the same finite rank.
-/
theorem ThreeRowNormalForm.finrank_shared_eq_pureRight
    {E : Type v} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hfin : Module.finrank K A = Module.finrank K C) :
    Module.finrank K ↥(A ⊓ B) =
      Module.finrank K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) := by
  have hcard :=
    ThreeRowNormalForm.sharedIndex_card_eq_pureRightIndex_card
      (A := A) (B := B) (C := C) hA hC hABC hfin
  calc
    Module.finrank K ↥(A ⊓ B) =
        Fintype.card (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) :=
          Module.finrank_eq_card_basis (ThreeRowNormalForm.sharedBasis A B)
    _ = Fintype.card (Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))) := hcard
    _ = Module.finrank K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) :=
          (Module.finrank_eq_card_basis (ThreeRowNormalForm.pureRightBasis A B C)).symm

/--
Finrank form of the second Lemma 4.6 dimension consequence: equal dimensions
of the second and third rowspaces force the shared block and pure-left tail to
have the same finite rank.
-/
theorem ThreeRowNormalForm.finrank_shared_eq_pureLeft
    {E : Type v} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A B C : Submodule K E}
    (hB : B ≤ A ⊔ C) (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hfin : Module.finrank K B = Module.finrank K C) :
    Module.finrank K ↥(A ⊓ B) =
      Module.finrank K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) := by
  have hcard :=
    ThreeRowNormalForm.sharedIndex_card_eq_pureLeftIndex_card
      (A := A) (B := B) (C := C) hB hC hABC hfin
  calc
    Module.finrank K ↥(A ⊓ B) =
        Fintype.card (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) :=
          Module.finrank_eq_card_basis (ThreeRowNormalForm.sharedBasis A B)
    _ = Fintype.card (Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) := hcard
    _ = Module.finrank K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) :=
          (Module.finrank_eq_card_basis (ThreeRowNormalForm.pureLeftBasis A B C)).symm

/--
Finrank form of the combined Lemma 4.6 dimension consequence: when all three
rowspaces have the same finite rank, the two pure tail blocks have the same
finite rank.
-/
theorem ThreeRowNormalForm.finrank_pureLeft_eq_pureRight
    {E : Type v} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A B C : Submodule K E}
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C) (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (hAC : Module.finrank K A = Module.finrank K C)
    (hBC : Module.finrank K B = Module.finrank K C) :
    Module.finrank K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) =
      Module.finrank K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)) := by
  have hleft :=
    ThreeRowNormalForm.finrank_shared_eq_pureLeft
      (A := A) (B := B) (C := C) hB hC hABC hBC
  have hright :=
    ThreeRowNormalForm.finrank_shared_eq_pureRight
      (A := A) (B := B) (C := C) hA hC hABC hAC
  exact hleft.symm.trans hright

end Grassmann.Pseudorandom
