import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel

/-!
# Coordinates of the seventh Lemma A.2 block in the fourth coefficient basis

The seventh block of Lemma A.2 is the family `A₇ = {z_k : k ∈ Ψ₇}` of basis (19) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006); in basis (26)
it appears split into `A₇a` and `A₇b` by §5.5 Step 2. It is lifted linearly into the fourth
coefficient space, the form-(18) coefficient vectors of `rowspan(M₄)`. This file shows that its
coordinates in the complete fourth coefficient basis are its original `z7` coordinates (the
`z_{Ψ₇}` coordinates) placed in the seventh Lemma A.2 summand
(`Basis26.FourthCoefficientBasis.a7CoefficientCoordinates_eq_embedded`), and that the A₇
domain-coordinate change takes `z7` coordinates to coordinates in the range/kernel basis
`a7DomainSplitBasis`. The two linear maps `a7CoefficientCoordinates` and `embeddedA7Coordinates`
are named definitions so that this identity can be stated and rewritten as an equality of
linear maps.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The index in the Lemma A.2 summand of the complete fourth coefficient source corresponding to
a seventh-block coordinate. -/
def Basis26.FourthCoefficientBasis.a7CoefficientIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (k : Fin S.n7) :
    Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H :=
  Sum.inl (Sum.inr (Sum.inr k))

/-- Coordinates of the seventh-block lift in the complete fourth
coefficient basis. -/
noncomputable def Basis26.FourthCoefficientBasis.a7CoefficientCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.z7Submodule →ₗ[F2]
      (Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H →₀ F2) :=
  (Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr.toLinearMap.comp
    (Basis26.FourthRow.a7CoefficientLift A S H)

/-- The original `z7` basis coordinates, placed in the seventh Lemma A.2 summand of the complete
coefficient source. -/
noncomputable def Basis26.FourthCoefficientBasis.embeddedA7Coordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.z7Submodule →ₗ[F2]
      (Basis26.FourthCoefficientBasis.FourthCoefficientBasisIndex S H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2
    (Basis26.FourthCoefficientBasis.a7CoefficientIndex S H)).comp
      S.z7CoordinateBasis.repr.toLinearMap

/-- The coordinates of a seventh-block lift in the complete fourth coefficient basis are its
`z7` coordinates, placed in the seventh Lemma A.2 summand. -/
theorem Basis26.FourthCoefficientBasis.a7CoefficientCoordinates_eq_embedded
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthCoefficientBasis.a7CoefficientCoordinates A S H =
      Basis26.FourthCoefficientBasis.embeddedA7Coordinates S H := by
  apply S.z7CoordinateBasis.ext
  intro k
  have hsource :
      Basis26.FourthCoefficientBasis.a7CoefficientCoordinates A S H
          (S.z7CoordinateBasis k) =
        Finsupp.single
          (Basis26.FourthCoefficientBasis.a7CoefficientIndex S H k) 1 := by
    unfold Basis26.FourthCoefficientBasis.a7CoefficientCoordinates
      Basis26.FourthCoefficientBasis.a7CoefficientIndex
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
    rw [← Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_a2
      A S H (Sum.inr (Sum.inr k))]
    rw [(Basis26.FourthCoefficientBasis.fourthCoefficientBasis A S H).repr_self]
  have hembedded :
      Basis26.FourthCoefficientBasis.embeddedA7Coordinates S H
          (S.z7CoordinateBasis k) =
        Finsupp.single
          (Basis26.FourthCoefficientBasis.a7CoefficientIndex S H k) 1 := by
    unfold Basis26.FourthCoefficientBasis.embeddedA7Coordinates
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.lmapDomain_apply]
    rw [S.z7CoordinateBasis.repr_self, Finsupp.mapDomain_single]
  exact hsource.trans hembedded.symm

/-- The A₇ domain-coordinate change sends the `z7` coordinates of a seventh-block vector to its
coordinates in the range/kernel basis `a7DomainSplitBasis`. -/
theorem FinePartition.SevenBlockData.a7DomainCoordinateEquiv_repr
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : S.z7Submodule) :
    S.a7DomainCoordinateEquiv H
        (S.z7CoordinateBasis.repr z) =
      (S.a7DomainSplitBasis H).repr z := by
  change
    (S.z7CoordinateBasis.repr.symm.trans
      (S.a7DomainSplitBasis H).repr) (S.z7CoordinateBasis.repr z) =
        (S.a7DomainSplitBasis H).repr z
  calc
    _ = (S.a7DomainSplitBasis H).repr
        (S.z7CoordinateBasis.repr.symm (S.z7CoordinateBasis.repr z)) :=
      LinearEquiv.trans_apply _
    _ = _ := congrArg (S.a7DomainSplitBasis H).repr
      (S.z7CoordinateBasis.repr.symm_apply_apply z)

end Grassmann.Pseudorandom
