import Grassmann.Pseudorandom.FinePartition.FullA2.Decomposition
import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates

/-!
# Kernel coordinates after Lemma A.2

In Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), §5.4 works with the part of `rowspan(M₄)` left after the seven Lemma A.2 blocks
`A₁, …, A₇` of §5.3, i.e. the `M₄` coefficient vectors whose `a, y, z` projection is zero
(`NormalForm.BlockCount.fourthA2Kernel`). Such a vector has zero Lemma A.2 component, so the
combined Lemma A.2 and Lemma A.3 coordinate change `fullA2FineMatchedCoordinateEquiv` sends it
to its transformed form-(18) core coordinates and nothing else.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- An `M₄` coefficient vector with zero `a, y, z` projection has only matched-core
coordinates after the Lemma A.2 and Lemma A.3 basis changes. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        ((x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) =
      Finsupp.mapDomain Sum.inl
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
            ((x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2))) := by
  let coeff :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
    ((x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis) : _)
  have hA2Coordinates :
      NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U coeff) = 0 := by
    exact x.property
  have hA2 :
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U coeff = 0 :=
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
      (by simpa using hA2Coordinates)
  have hdisplay :
      S.fullA2DisplayedCoordinateEquiv A hnormal hUsup coeff =
        Finsupp.mapDomain Sum.inl
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
            coeff) := by
    rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
    simp only [LinearEquiv.trans_apply]
    rw [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply, hA2]
    simp [Finsupp.sumElim_eq_add]
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply, hdisplay]
  simp only [LinearEquiv.trans_apply]
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  simp [Finsupp.sumElim_eq_add]
  rfl

end Grassmann.Pseudorandom
