import Grassmann.Pseudorandom.Basis26.CoordinateTransport.PureLeftGammaBasis
import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear

/-!
# Gamma/GammaBar readout through the A11 shear

This leaf combines the genuine pure-left basis with the already-constructed
A11 clearing shear without making the low-level basis definition import the
larger shear stack.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- A genuine Gamma/GammaBar axis vector retains its literal adapted
coordinate after the complete A11 clearing shear.  This is the pure-left leg
of the M1-private `Qt` readout. -/
theorem FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv_shearedBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
      Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv A hPairDis
        (FinePartition.FourthRowRank.pureLeftProj A U
          (FinePartition.A11.AmbientShear.fineA11AmbientShear A H
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
              (FinePartition.FourthRowRank.pureLeftGammaBasis
                A hPairDis j)))) =
      Finsupp.single j 1 := by
  rw [FinePartition.A11.AmbientShear.pureLeftProj_fineA11AmbientShear,
    FinePartition.A11.AmbientShear.pureLeftProj_axisMap]
  exact FinePartition.FourthRowRank.pureLeftGammaCoordinateEquiv_basis
    A hPairDis j

end Grassmann.Pseudorandom
