import Grassmann.Pseudorandom.Basis26.FourthRow.FinalKernelBasis

/-!
# Pure-left readout of the final fourth-row kernel basis

The corrected quotient-image rows move to the enlarged A12 block. The retained
A11 quotient-kernel rows have zero pure-left coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace Basis26.FinalFourthKernelBasis

open FinePartition.A11.ResidualGraph
open FinePartition.A11.FinalPureLeftBasis
open FinePartition.A11.FinalA11Basis

/-- A cleared A11 basis row has a single nonzero coordinate in the A11 block. -/
theorem clearA11Coordinates_repr_clearedA11LiftMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : FinalA11Index A (hPairDis := hPairDis) H) :
    clearA11Coordinates A H (normalizedFourthKernelRepr A H
      (clearedA11LiftMap A H (normalizedA11Basis A H index))) =
      Finsupp.single (Sum.inr index) 1 := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  rw [clearedA11LiftMap, LinearMap.sub_apply, map_sub]
  simp only [LinearMap.comp_apply]
  rw [normalizedFourthKernelRepr_a11, normalizedFourthKernelRepr_a11Correction]
  exact clearA11Coordinates_cleared_unit A H index

/-- A cleared quotient-image A11 row is a basis vector of the enlarged A12
side. -/
theorem finalFourthKernelBasis_a12Extension
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : AbsorbedGammaIndex H) :
    finalFourthKernelBasis A H (Sum.inl (Sum.inr index)) =
      clearedA11LiftMap A H (normalizedA11Basis A H (Sum.inl index)) := by
  apply (finalFourthKernelRepr A H).injective
  change (finalFourthKernelBasis A H).repr
      (finalFourthKernelBasis A H (Sum.inl (Sum.inr index))) = _
  rw [(finalFourthKernelBasis A H).repr_self]
  rw [finalFourthKernelRepr, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [clearA11Coordinates_repr_clearedA11LiftMap]
  simp [regroupA11Coordinates, finalFourthKernelIndexEquiv]

/-- A cleared quotient-kernel row is exactly a basis vector of the retained
final A11 block. -/
theorem finalFourthKernelBasis_a11
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : Fin (retainedCount A H)) :
    finalFourthKernelBasis A H (Sum.inr index) =
      clearedA11LiftMap A H (normalizedA11Basis A H (Sum.inr index)) := by
  apply (finalFourthKernelRepr A H).injective
  change (finalFourthKernelBasis A H).repr
      (finalFourthKernelBasis A H (Sum.inr index)) = _
  rw [(finalFourthKernelBasis A H).repr_self]
  rw [finalFourthKernelRepr, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [clearA11Coordinates_repr_clearedA11LiftMap]
  simp [regroupA11Coordinates, finalFourthKernelIndexEquiv]

/-- The enlarged-A12 image row has the corresponding final-Gamma pure-left
coefficient. -/
theorem pureLeftProj_finalFourthKernelBasis_a12Extension
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : AbsorbedGammaIndex H) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (((finalFourthKernelBasis A H (Sum.inl (Sum.inr index)) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) =
      finalGammaFamily A H (Sum.inr index) := by
  rw [finalFourthKernelBasis_a12Extension,
    pureLeftProjOnClearedA11LiftMap,
    clearedPureLeftMap_normalizedA11Basis_image]

/-- Every row in the retained final A11 block has zero pure-left coefficient.
This is the live-producer form of the Step-3 GammaBar annihilation law. -/
theorem pureLeftProj_finalFourthKernelBasis_a11
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : Fin (retainedCount A H)) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (((finalFourthKernelBasis A H (Sum.inr index) :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) = 0 := by
  rw [finalFourthKernelBasis_a11,
    pureLeftProjOnClearedA11LiftMap,
    clearedPureLeftMap_normalizedA11Basis_kernel]

end Basis26.FinalFourthKernelBasis

end Grassmann.Pseudorandom
