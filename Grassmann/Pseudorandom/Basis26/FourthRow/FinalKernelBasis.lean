import Grassmann.Pseudorandom.Basis26.FourthRow.KernelBasis
import Grassmann.Pseudorandom.Basis26.Routing.SourceCore
import Grassmann.Pseudorandom.FinePartition.Step3.A11Basis
import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates

/-!
# Final Step-3 basis of the fourth-row kernel

This leaf performs the live-producer version of Section 5.5 Step 3 while the
dedicated A11 row carrier is still present.  It isolates A11 inside the
post-A2 fourth-row kernel basis, applies the quotient range/kernel basis,
subtracts the genuine A12 correction, and finally moves the quotient-image
rows into the enlarged A12 side.  Only the quotient kernel remains as the
final A11/Omega2 block.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace Basis26.FinalFourthKernelBasis

open FinePartition.A11.ResidualGraph
open FinePartition.A11.FinalPureLeftBasis
open FinePartition.A11.FinalA11Basis

/-- The A8--A10 rows preceding the original A11 block. -/
abbrev A11PrefixIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :=
  ((H.delta1 ⊕ H.deltaTail) ⊕ (H.omega1 ⊕ H.omega2))

/-- Every old fourth-kernel row except the original A11 block. -/
abbrev A11RestIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :=
  A11PrefixIndex H ⊕
    FinePartition.PureLeftPullback.PureLeftPullbackIndex A
      (hPairDis := hPairDis)

/-- The fourth-kernel index after normalizing A11 but before clearing it. -/
abbrev A11NormalizedKernelIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :=
  A11RestIndex A H ⊕ FinalA11Index A (hPairDis := hPairDis) H

/-- The enlarged A12 side consists of all non-A11 rows followed by the
quotient-image A11 rows. -/
abbrev ExtendedA12Index
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :=
  A11RestIndex A H ⊕ AbsorbedGammaIndex H

/-- The final Step-3 index: enlarged A12 followed by retained A11. -/
abbrev FinalFourthKernelIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :=
  ExtendedA12Index A H ⊕ Fin (retainedCount A H)

/-- Isolate the original A11 summand from the live fourth-kernel basis. -/
def separateA11IndexEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    Basis26.FourthKernelBasis.FourthKernelBasisIndex A H ≃
      A11RestIndex A H ⊕ H.omega2 where
  toFun
    | Sum.inl (Sum.inl row) => Sum.inl (Sum.inl row)
    | Sum.inl (Sum.inr a11) => Sum.inr a11
    | Sum.inr residual => Sum.inl (Sum.inr residual)
  invFun
    | Sum.inl (Sum.inl row) => Sum.inl (Sum.inl row)
    | Sum.inl (Sum.inr residual) => Sum.inr residual
    | Sum.inr a11 => Sum.inl (Sum.inr a11)
  left_inv index := by
    rcases index with (row | a11) | residual <;> rfl
  right_inv index := by
    rcases index with (row | residual) | a11 <;> rfl

/-- Reindex fourth-kernel coordinates with A11 as the right summand. -/
noncomputable def separateA11Coordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2) ≃ₗ[F2]
      ((A11RestIndex A H ⊕ H.omega2) →₀ F2) :=
  Finsupp.domLCongr (separateA11IndexEquiv A H)

/-- Change only the isolated A11 coordinates to their quotient range/kernel
basis. -/
noncomputable def normalizeA11Coordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    ((A11RestIndex A H ⊕ H.omega2) →₀ F2) ≃ₗ[F2]
      (A11NormalizedKernelIndex A H →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
    (((LinearEquiv.refl F2 _).prodCongr (normalizedA11Basis A H).repr).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- Coordinates of the genuine A12 correction associated to normalized A11
coordinates. -/
noncomputable def a11CorrectionCoordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    (FinalA11Index A (hPairDis := hPairDis) H →₀ F2) →ₗ[F2]
      (A11RestIndex A H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 Sum.inr).comp
    ((FinePartition.PureLeftPullback.pureLeftPullbackBasis A).repr.toLinearMap.comp
      ((initialGammaLift A).comp
        ((initialGammaComponent A H).comp
          (normalizedA11Basis A H).repr.symm.toLinearMap)))

/-- The invertible triangular shear adding the A12 correction to the rest
coordinates. -/
noncomputable def a11ClearingProductShear
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    ((A11RestIndex A H →₀ F2) ×
        (FinalA11Index A (hPairDis := hPairDis) H →₀ F2)) ≃ₗ[F2]
      ((A11RestIndex A H →₀ F2) ×
        (FinalA11Index A (hPairDis := hPairDis) H →₀ F2)) where
  toFun pair := (pair.1 + a11CorrectionCoordinates A H pair.2, pair.2)
  invFun pair := (pair.1 - a11CorrectionCoordinates A H pair.2, pair.2)
  left_inv pair := by
    ext <;> simp
  right_inv pair := by
    ext <;> simp
  map_add' left right := by
    apply Prod.ext
    · change left.1 + right.1 + a11CorrectionCoordinates A H (left.2 + right.2) =
        left.1 + a11CorrectionCoordinates A H left.2 +
          (right.1 + a11CorrectionCoordinates A H right.2)
      rw [map_add]
      abel
    · rfl
  map_smul' scalar pair := by
    apply Prod.ext
    · change scalar • pair.1 + a11CorrectionCoordinates A H (scalar • pair.2) =
        scalar • (pair.1 + a11CorrectionCoordinates A H pair.2)
      rw [map_smul, smul_add]
    · rfl

/-- The A12-clearing shear in sum-Finsupp coordinates. -/
noncomputable def clearA11Coordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    (A11NormalizedKernelIndex A H →₀ F2) ≃ₗ[F2]
      (A11NormalizedKernelIndex A H →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
    ((a11ClearingProductShear A H).trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- Regroup normalized A11 image rows with the enlarged A12 side. -/
def finalFourthKernelIndexEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    A11NormalizedKernelIndex A H ≃ FinalFourthKernelIndex A H where
  toFun
    | Sum.inl rest => Sum.inl (Sum.inl rest)
    | Sum.inr (Sum.inl image) => Sum.inl (Sum.inr image)
    | Sum.inr (Sum.inr kernel) => Sum.inr kernel
  invFun
    | Sum.inl (Sum.inl rest) => Sum.inl rest
    | Sum.inl (Sum.inr image) => Sum.inr (Sum.inl image)
    | Sum.inr kernel => Sum.inr (Sum.inr kernel)
  left_inv index := by
    rcases index with rest | image | kernel <;> rfl
  right_inv index := by
    rcases index with (rest | image) | kernel <;> rfl

/-- Move the quotient-image family into the enlarged A12 coordinate block. -/
noncomputable def regroupA11Coordinates
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    (A11NormalizedKernelIndex A H →₀ F2) ≃ₗ[F2]
      (FinalFourthKernelIndex A H →₀ F2) :=
  Finsupp.domLCongr (finalFourthKernelIndexEquiv A H)

/-- Fourth-kernel representation after isolating and normalizing A11, before
the A12 clearing shear. -/
noncomputable def normalizedFourthKernelRepr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis ≃ₗ[F2]
      (A11NormalizedKernelIndex A H →₀ F2) :=
  (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr.trans
    ((separateA11Coordinates A H).trans (normalizeA11Coordinates A H))

/-- Final Step-3 representation of the complete post-A2 fourth-row kernel. -/
noncomputable def finalFourthKernelRepr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis ≃ₗ[F2]
      (FinalFourthKernelIndex A H →₀ F2) :=
  (normalizedFourthKernelRepr A H).trans
    ((clearA11Coordinates A H).trans (regroupA11Coordinates A H))

/-- The live producer's paper-faithful fourth-kernel basis after Step 3. -/
noncomputable def finalFourthKernelBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) :
    Module.Basis (FinalFourthKernelIndex A H) F2
      (NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
  Module.Basis.ofRepr (finalFourthKernelRepr A H)

/-- In the old live fourth-kernel basis, a genuine A11 combination occupies
exactly the isolated raw A11 coordinates. -/
theorem fourthKernelBasis_repr_a11LiftMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (coefficients : A11Coordinates H) :
    (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr
        (a11LiftMap A H coefficients) =
      Finsupp.mapDomain (fun index : H.omega2 => Sum.inl (Sum.inr index))
        coefficients := by
  let rawBasis := Finsupp.basisSingleOne (R := F2) (ι := H.omega2)
  let left : A11Coordinates H →ₗ[F2]
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2) :=
    (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr.toLinearMap.comp
      (a11LiftMap A H)
  let right : A11Coordinates H →ₗ[F2]
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2) :=
    Finsupp.lmapDomain F2 F2
      (fun index : H.omega2 => Sum.inl (Sum.inr index))
  change left coefficients = right coefficients
  apply LinearMap.congr_fun (rawBasis.ext ?_) coefficients
  intro index
  change (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr
      (a11LiftMap A H (rawBasis index)) =
    Finsupp.mapDomain (fun j : H.omega2 => Sum.inl (Sum.inr j))
      (rawBasis index)
  rw [show a11LiftMap A H (rawBasis index) =
      FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr index) by
    simp [rawBasis, a11LiftMap]]
  rw [← Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine A H
    (Sum.inr index)]
  rw [(Basis26.FourthKernelBasis.fourthKernelBasis A H).repr_self]
  simp [rawBasis]

/-- A post-P/Q residual vector occupies exactly the residual branch of the
old live fourth-kernel basis. -/
theorem fourthKernelBasis_repr_fourthAfterPQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (x : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
    (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr
        ((FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype x) =
      Finsupp.mapDomain Sum.inr
        ((FinePartition.PureLeftPullback.pureLeftPullbackBasis A
          (hPairDis := hPairDis)).repr x) := by
  let residualBasis := FinePartition.PureLeftPullback.pureLeftPullbackBasis A
    (hPairDis := hPairDis)
  let left : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis →ₗ[F2]
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2) :=
    (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr.toLinearMap.comp
      (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype
  let right : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis →ₗ[F2]
      (Basis26.FourthKernelBasis.FourthKernelBasisIndex A H →₀ F2) :=
    (Finsupp.lmapDomain F2 F2 Sum.inr).comp residualBasis.repr.toLinearMap
  change left x = right x
  apply LinearMap.congr_fun (residualBasis.ext ?_) x
  intro index
  change (Basis26.FourthKernelBasis.fourthKernelBasis A H).repr
      ((FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype
        (residualBasis index)) =
    Finsupp.mapDomain Sum.inr (residualBasis.repr (residualBasis index))
  rw [show (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype
      (residualBasis index) =
        Basis26.FourthKernelBasis.fourthKernelBasis A H (Sum.inr index) by
    exact (Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual
      A H index).symm]
  rw [(Basis26.FourthKernelBasis.fourthKernelBasis A H).repr_self,
    residualBasis.repr_self]
  simp

/-- A normalized A11 basis row is a literal unit in the isolated normalized
coordinate branch. -/
theorem normalizedFourthKernelRepr_a11
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : FinalA11Index A (hPairDis := hPairDis) H) :
    normalizedFourthKernelRepr A H
        (a11LiftMap A H (normalizedA11Basis A H index)) =
      Finsupp.single (Sum.inr index) 1 := by
  rw [normalizedFourthKernelRepr, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, fourthKernelBasis_repr_a11LiftMap]
  have hseparate :
      separateA11Coordinates A H
          (Finsupp.mapDomain
            (fun j : H.omega2 => Sum.inl (Sum.inr j))
            (normalizedA11Basis A H index)) =
        Finsupp.mapDomain Sum.inr (normalizedA11Basis A H index) := by
    rw [separateA11Coordinates, Finsupp.domLCongr_apply]
    change Finsupp.equivMapDomain (separateA11IndexEquiv A H)
        (Finsupp.mapDomain
          (fun j : H.omega2 => Sum.inl (Sum.inr j))
          (normalizedA11Basis A H index)) = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    rfl
  rw [hseparate, normalizeA11Coordinates, LinearEquiv.trans_apply,
    _root_.Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
    LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, (normalizedA11Basis A H).repr_self]
  simp

/-- In normalized coordinates, the genuine A12 correction of one normalized
A11 row occupies exactly the named rest coordinates used by the clearing
shear. -/
theorem normalizedFourthKernelRepr_a11Correction
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : FinalA11Index A (hPairDis := hPairDis) H) :
    normalizedFourthKernelRepr A H
        ((FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype
          (initialGammaLift A
            (initialGammaComponent A H (normalizedA11Basis A H index)))) =
      Finsupp.mapDomain Sum.inl
        (a11CorrectionCoordinates A H (Finsupp.single index 1)) := by
  let correction := initialGammaLift A
    (initialGammaComponent A H (normalizedA11Basis A H index))
  let residualCoordinates :=
    (FinePartition.PureLeftPullback.pureLeftPullbackBasis A
      (hPairDis := hPairDis)).repr correction
  rw [normalizedFourthKernelRepr, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, fourthKernelBasis_repr_fourthAfterPQ]
  have hseparate :
      separateA11Coordinates A H (Finsupp.mapDomain Sum.inr residualCoordinates) =
        Finsupp.mapDomain Sum.inl
          (Finsupp.mapDomain Sum.inr residualCoordinates) := by
    rw [separateA11Coordinates, Finsupp.domLCongr_apply]
    change Finsupp.equivMapDomain (separateA11IndexEquiv A H)
        (Finsupp.mapDomain Sum.inr residualCoordinates) = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl
  change normalizeA11Coordinates A H
      (separateA11Coordinates A H
        (Finsupp.mapDomain Sum.inr residualCoordinates)) = _
  rw [hseparate, normalizeA11Coordinates, LinearEquiv.trans_apply,
    _root_.Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [LinearEquiv.refl_apply, map_zero]
  rw [show (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
      (Finsupp.mapDomain Sum.inr residualCoordinates, 0) =
        Finsupp.mapDomain Sum.inl
          (Finsupp.mapDomain Sum.inr residualCoordinates) by
    apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
    rw [_root_.Grassmann.Pseudorandom.FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
    simp]
  congr 1

/-- The clearing shear sends one A12-cleared normalized A11 row to its unit
A11 coordinate. -/
theorem clearA11Coordinates_cleared_unit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (index : FinalA11Index A (hPairDis := hPairDis) H) :
    clearA11Coordinates A H
        (Finsupp.single (Sum.inr index) 1 -
          Finsupp.mapDomain Sum.inl
            (a11CorrectionCoordinates A H (Finsupp.single index 1))) =
      Finsupp.single (Sum.inr index) 1 := by
  classical
  let split : (A11NormalizedKernelIndex A H →₀ F2) ≃ₗ[F2]
      ((A11RestIndex A H →₀ F2) ×
        (FinalA11Index A (hPairDis := hPairDis) H →₀ F2)) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let correction : A11RestIndex A H →₀ F2 :=
    a11CorrectionCoordinates A H (Finsupp.single index 1)
  have hsplit : split
      (Finsupp.single (Sum.inr index) 1 - Finsupp.mapDomain Sum.inl correction) =
      (-correction, Finsupp.single index 1) := by
    apply Prod.ext
    · ext rest
      simp [split]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · ext a11
      simp [split]
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      simp
  apply split.injective
  simp only [clearA11Coordinates, LinearEquiv.trans_apply]
  rw [hsplit]
  apply Prod.ext
  · simp [a11ClearingProductShear, correction]
  · simp [a11ClearingProductShear, split]

end Basis26.FinalFourthKernelBasis

end Grassmann.Pseudorandom
