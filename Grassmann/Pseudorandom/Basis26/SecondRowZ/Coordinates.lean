import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# Coordinates of the form-(18) `z` axis

The `z` coordinates of form (18) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), expressed in the coordinates of the seven-block
decomposition of Lemma A.2 (Appendix A, used in §5.3 to build the families `A₁, …, A₇` of basis
(19)). The main result, `FinePartition.SevenBlockData.a2ZCoordinateMap_range`, says that the
image of the `z` axis is exactly the span of the four blocks `Z1`, `Z3`, `Z5`, `Z7`, the `z`
pivots `z_{Ψ₁}`, `z_{Ψ₃}`, `z_{Ψ₅}`, `z_{Ψ₇}` of `A₁`, `A₃`, `A₅`, `A₇`. The first three are indexed
in `CleanKAYZCopiesIndex`; the `Z7` block is split further by the A₇ change of Step 2 of §5.5.
The file also shows that the Step-1 `p`-pivot shear fixes the `z` axis
(`FinePartition.Step1.step1AmbientShear_apply_zAxis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The original form-(18) `z` coordinate in the complete variable index. -/
def Basis26.FullZIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (z : NormalForm.BlockCount.ZIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inr (Sum.inr z))

/-- The linear embedding of `z` coefficient vectors into the form-(18) ambient, along
`Basis26.FullZIndex`. -/
def Basis26.fullZAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.BlockCount.ZIndex A →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.FullZIndex A U)

/-- The four-block reassociation sends a `z` singleton to the `z` component and
sets the core, `a` and `y` components to zero. -/
theorem Basis26.reassociateCoreThreeWayFinsuppEquiv_single_z
    {alpha beta gamma delta : Type*} (j : delta) (a : F2) :
    (Basis26.reassociateCoreThreeWayFinsuppEquiv
        (α := alpha) (β := beta) (γ := gamma))
        (Finsupp.single (Sum.inr (Sum.inr (Sum.inr j))) a) =
      (0, ((0, 0), Finsupp.single j a)) := by
  apply Prod.ext
  · ext k
    simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
  · apply Prod.ext
    · apply Prod.ext
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
      · ext k
        simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]
    · ext k
      simp [Basis26.reassociateCoreThreeWayFinsuppEquiv]

/-- Reassociating the form-(18) ambient sends the original `z` axis to the `z`
component of the Lemma A.2 coordinate triple `(a, y, z)`. -/
theorem Basis26.fullVariableCoreThreeWayEquiv_apply_zAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Basis26.fullZAxisMap A U z) =
      (0, ((0, 0), z)) := by
  induction z using Finsupp.induction with
  | zero =>
    rw [map_zero, map_zero]
    rfl
  | single_add j a z hj ha ih =>
    rw [map_add, map_add, ih]
    rw [show Basis26.fullZAxisMap A U (Finsupp.single j a) =
        Finsupp.single (Basis26.FullZIndex A U j) a by
      simp [Basis26.fullZAxisMap]]
    change
      Basis26.reassociateCoreThreeWayFinsuppEquiv
          (Finsupp.single (Sum.inr (Sum.inr (Sum.inr j))) a) +
        (0, ((0, 0), z)) = _
    rw [Basis26.reassociateCoreThreeWayFinsuppEquiv_single_z]
    rfl

/-- The Lemma A.2 coordinate (an index of `Z1`, `Z3`, `Z5` or `Z7`) assigned to one vector of the
`z` basis, via `threeWayIndexEquiv`. -/
def FinePartition.SevenBlockData.a2ZTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)) :
    CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7 :=
  S.threeWayIndexEquiv (Sum.inr j)

/-- The Lemma A.2 representation of the `z` axis: expand a `z` vector in `zCoordinateBasis` and
send each basis vector to its Lemma A.2 coordinate `a2ZTargetIndex`. -/
noncomputable def FinePartition.SevenBlockData.a2ZCoordinateMap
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    (NormalForm.BlockCount.ZIndex A →₀ F2) →ₗ[F2]
      ((CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 S.a2ZTargetIndex).comp
    (S.zCoordinateBasis A hnormal hUsup).repr.toLinearMap

/-- On the original `z` axis, the full Lemma A.2 coordinate change is exactly the
four-block `z` representation embedded in the non-core summand. -/
theorem FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_apply_zAxis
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
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        (Basis26.fullZAxisMap A U z) =
      Finsupp.mapDomain Sum.inr (S.a2ZCoordinateMap A hnormal hUsup z) := by
  rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.fullVariableCoreThreeWayEquiv_apply_zAxis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [FinePartition.SevenBlockData.a2ZCoordinateMap, LinearMap.comp_apply]
  apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
  rw [LinearEquiv.apply_symm_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply]
  simp only [FinePartition.SevenBlockData.a2ClearingShear,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero,
    FinePartition.GraphSplits.pivotAbsorbShear_apply]
  rw [LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.threeWayCoordinateEquiv_apply]
  simp [Finsupp.sumElim_eq_add]
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- The image of `a2ZCoordinateMap` is exactly the set of vectors supported on the four `Z`
blocks `Z1`, `Z3`, `Z5` and `Z7` (the range of `a2ZTargetIndex`). -/
theorem FinePartition.SevenBlockData.a2ZCoordinateMap_range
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    LinearMap.range (S.a2ZCoordinateMap A hnormal hUsup) =
      Finsupp.supported F2 F2 (Set.range S.a2ZTargetIndex) := by
  rw [FinePartition.SevenBlockData.a2ZCoordinateMap]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← Submodule.map_top, ← Finsupp.supported_univ,
    Finsupp.lmapDomain_supported]
  congr 2
  exact Set.image_univ

section Step1ZAxis

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}

/-- The `z` component, in the Lemma A.2 coordinates, of a `z` axis vector is the vector itself. -/
theorem threeWayZ_a2Projection_fullZAxisMap
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullZAxisMap A U z))) = z := by
  classical
  ext k
  change (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
      (Basis26.FullZIndex A U k) = z k
  refine Finsupp.mapDomain_apply_of_injective ?_ z k
  intro a b hab
  simpa [Basis26.FullZIndex] using hab

/-- The `z` axis has no core-`p` coordinate. -/
theorem corePProj_fullZAxisMap
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    NormalForm.BlockCount.corePProj A U (Basis26.fullZAxisMap A U z) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A
          s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨zIndex, hzIndex⟩
  simp [Basis26.FullZIndex,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hzIndex

/-- The Step-1 `p`-pivot shear fixes the `z` axis. -/
theorem step1AmbientShear_apply_zAxis
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    step1AmbientShear A H (Basis26.fullZAxisMap A U z) =
      Basis26.fullZAxisMap A U z :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_fullZAxisMap (U := U) z)

end FinePartition.Step1

end Step1ZAxis

end Grassmann.Pseudorandom
