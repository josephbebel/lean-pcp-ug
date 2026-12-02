import Grassmann.Pseudorandom.FinePartition.A7.CoordinateBasis
import Grassmann.Pseudorandom.FinePartition.FourthRowRank

/-!
# The live Gamma/GammaBar pure-left basis

After the A2 and mixed P/Q pivots have been removed, the pure-left projection
of the remaining fourth-row space contains both the original A12 image and the
pure-left image absorbed from A11.  Splitting the complete pure-left
coefficient space into this range and its chosen complement gives the actual
Gamma/GammaBar basis used by equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The genuine equation-(26) basis of the complete pure-left coefficient
space, in paper order `Gamma, GammaBar`. -/
noncomputable def FinePartition.FourthRowRank.pureLeftGammaBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Module.Basis
      (Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis))
      F2 (FinePartition.FourthRowRank.PureLeftCoeff A) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :=
    Submodule.addCommGroup _
  letI : Module.Finite F2 F2 := Module.Finite.self F2
  letI : Module.Finite F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
    Module.Finite.finsupp
  exact FinePartition.A7.CoordinateBasis.codomainSplitBasis
    (K := F2) (P := FinePartition.FourthRowRank.PureLeftCoeff A)
    (@FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ i l A U hPairDis)

/-- Read pure-left coefficients in the genuine `Gamma, GammaBar` basis. -/
noncomputable def FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    FinePartition.FourthRowRank.PureLeftCoeff A ≃ₗ[F2]
      ((Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
          Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) →₀ F2) :=
  (FinePartition.FourthRowRank.pureLeftGammaBasis A hPairDis).repr

@[simp] theorem FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv_basis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (j : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
      Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv A hPairDis
        (FinePartition.FourthRowRank.pureLeftGammaBasis A hPairDis j) =
      Finsupp.single j 1 := by
  exact (FinePartition.FourthRowRank.pureLeftGammaBasis A hPairDis).repr_self j

end Grassmann.Pseudorandom
