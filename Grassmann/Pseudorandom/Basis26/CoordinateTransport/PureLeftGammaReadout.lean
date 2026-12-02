import Grassmann.Pseudorandom.Basis26.CoordinateTransport.PureLeftGammaBasis

/-!
# Range and complement readouts of the Gamma basis

The left and right blocks of the pure-left basis are the chosen bases of
the post-A11 projection range and its complement.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- A Gamma basis vector is a vector in the complete post-A11 pure-left
projection range. -/
theorem FinePartition.FourthRowRank.pureLeftGammaBasis_apply_gamma
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
      Submodule.addCommGroup _
    letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
      Submodule.addCommGroup _
    letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
      Submodule.addCommGroup _
    letI : Module.Finite F2 F2 := Module.Finite.self F2
    letI : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
      Module.Finite.finsupp
    let f := @FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ i l A U hPairDis
    ∀ j : Fin (Module.finrank F2 (LinearMap.range f)),
      FinePartition.FourthRowRank.pureLeftGammaBasis A hPairDis (Sum.inl j) =
        (linearMapRangeFinBasis f j : LinearMap.range f) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  let : Module.Finite F2 F2 := Module.Finite.self F2
  let : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) := Module.Finite.finsupp
  let f := @FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ i l A U hPairDis
  exact FinePartition.A7.CoordinateBasis.codomainSplitBasis_apply_range (P := _) f

/-- A GammaBar basis vector lies in the chosen complement of the complete
post-A11 pure-left projection range. -/
theorem FinePartition.FourthRowRank.pureLeftGammaBasis_apply_gammaBar
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
      Submodule.addCommGroup _
    letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
      Submodule.addCommGroup _
    letI : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
      Submodule.addCommGroup _
    letI : Module.Finite F2 F2 := Module.Finite.self F2
    letI : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
      Module.Finite.finsupp
    let f := @FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ i l A U hPairDis
    letI : AddCommGroup ↥(FinePartition.PQ.a7GraphCodomainComplement f) :=
      Submodule.addCommGroup _
    letI : Module.Free F2 ↥(FinePartition.PQ.a7GraphCodomainComplement f) :=
      Module.Free.of_divisionRing F2 _
    ∀ j : Fin (Module.finrank F2 (FinePartition.PQ.a7GraphCodomainComplement f)),
      FinePartition.FourthRowRank.pureLeftGammaBasis A hPairDis (Sum.inr j) =
        (Module.finBasis F2 (FinePartition.PQ.a7GraphCodomainComplement f) j :
          FinePartition.PQ.a7GraphCodomainComplement f) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  let : Module.Finite F2 F2 := Module.Finite.self F2
  let : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) := Module.Finite.finsupp
  let f := @FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ i l A U hPairDis
  exact FinePartition.A7.CoordinateBasis.codomainSplitBasis_apply_complement (P := _) f

end Grassmann.Pseudorandom
