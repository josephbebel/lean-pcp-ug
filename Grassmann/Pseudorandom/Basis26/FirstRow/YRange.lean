import Grassmann.Pseudorandom.FinePartition.FullA2.Coordinates
import Grassmann.Pseudorandom.Basis26.GraphBasis
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# The M₁ `y` block in basis (26)

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the original form-(18) `y` axis becomes the
coordinates `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` of four of the Lemma A.2 blocks
(`Phi1 ⊕ Phi2 ⊕ Phi5 ⊕ Phi6`). This file proves that the Lemma A.2 coordinate change maps the
`y` axis onto exactly these four blocks (`a2YCoordinateMap_range`), which gives the `y` case of
the first-row support theorem and the four `y` blocks of `K₁` in the §7 split of (26). It also
shows that the A₁₁ shear (the §5.5 Step 3 coordinate change) and the Step-1 `p`- and `z`-pivot
shears fix the `y` axis.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The original form-(18) `y` coordinate `y`, as an index of the full variable index. -/
def Basis26.FullYIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (y : NormalForm.BlockCount.YIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  Sum.inr (Sum.inr (Sum.inl y))

/-- The linear embedding of `y`-coefficient vectors into the form-(18) full-variable
coefficient space, induced by `Basis26.FullYIndex`. -/
def Basis26.fullYAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.BlockCount.YIndex A →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.FullYIndex A U)

/-- The A₁₁ shear fixes the original `y` axis, which has no pure-left
coefficient. -/
theorem Basis26.ambientShear_apply_yAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Basis26.fullYAxisMap A U y) =
      Basis26.fullYAxisMap A U y := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  change
    (Finsupp.mapDomain (Basis26.FullYIndex A U) y)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨yIndex, hyIndex⟩
  simp [Basis26.FullYIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hyIndex

/-- Reassociating the form-(18) ambient sends the original `y` axis to the Y
component of the Lemma A.2 coordinate triple. -/
theorem Basis26.fullVariableCoreThreeWayEquiv_apply_yAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Basis26.fullYAxisMap A U y) =
      (0, ((0, y), 0)) := by
  induction y using Finsupp.induction with
  | zero =>
    change
      Basis26.reassociateCoreThreeWayFinsuppEquiv
          (Basis26.fullYAxisMap A U 0) = (0, ((0, 0), 0))
    rw [map_zero, map_zero]
    rfl
  | single_add j a y hj ha ih =>
    simp only [map_add]
    rw [show Basis26.fullYAxisMap A U (Finsupp.single j a) =
        Finsupp.single (Basis26.FullYIndex A U j) a by
      simp [Basis26.fullYAxisMap]]
    rw [show Basis26.FullYIndex A U j = Sum.inr (Sum.inr (Sum.inl j)) by rfl]
    change
      Basis26.reassociateCoreThreeWayFinsuppEquiv
          (Finsupp.single (Sum.inr (Sum.inr (Sum.inl j))) a) +
        FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
          (Basis26.fullYAxisMap A U y) = _
    rw [Basis26.reassociateCoreThreeWayFinsuppEquiv_single_y, ih]
    rfl

/-- Embed the original form-(18) `y` coordinates in the three-way A/Y/Z
coefficient space, as `((0, y), 0)`. -/
def Basis26.a2YAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.BlockCount.YIndex A →₀ F2) →ₗ[F2]
      ThreeWayProduct
        (NormalForm.BlockCount.AIndex U →₀ F2)
        (NormalForm.BlockCount.YIndex A →₀ F2)
        (NormalForm.BlockCount.ZIndex A →₀ F2) where
  toFun y := ((0, y), 0)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- The Lemma A.2 target index (via `S.threeWayIndexEquiv`) of one coordinate in the `y` basis. -/
def FinePartition.SevenBlockData.a2YTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (j : (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)) :
    CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7 :=
  S.threeWayIndexEquiv (Sum.inl (Sum.inr j))

/-- The Lemma A.2 coordinate map restricted to the original `y` axis. -/
noncomputable def FinePartition.SevenBlockData.a2YCoordinateMap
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
    (NormalForm.BlockCount.YIndex A →₀ F2) →ₗ[F2]
      ((CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) →₀ F2) :=
  (S.a2DisplayedCoordinateEquiv A hnormal hUsup).toLinearMap.comp
    (Basis26.a2YAxisMap A U)

/-- On the original `y` axis, the full Lemma A.2 coordinate change is the displayed
Y-coordinate map embedded in the non-core summand. -/
theorem FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_apply_yAxis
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
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        (Basis26.fullYAxisMap A U y) =
      Finsupp.mapDomain Sum.inr (S.a2YCoordinateMap A hnormal hUsup y) := by
  rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.fullVariableCoreThreeWayEquiv_apply_yAxis,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [FinePartition.SevenBlockData.a2YCoordinateMap, LinearMap.comp_apply]
  apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
  rw [LinearEquiv.apply_symm_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  rfl

/-- The matched-core refinement leaves the non-core Y-coordinate vector
unchanged. -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis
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
    (H : Basis26.FinePartition A hPairDis)
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.fullYAxisMap A U y) =
      Finsupp.mapDomain Sum.inr (S.a2YCoordinateMap A hnormal hUsup y) := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv_apply_yAxis]
  rw [LinearEquiv.trans_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_zero,
    LinearEquiv.refl_apply]
  apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
  rw [LinearEquiv.apply_symm_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]

/-- On the whole `y` axis, the Lemma A.2 coordinate map is exactly the
`y`-basis representation followed by the four-block target embedding. -/
theorem FinePartition.SevenBlockData.a2YCoordinateMap_eq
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
    S.a2YCoordinateMap A hnormal hUsup =
      (Finsupp.lmapDomain F2 F2 S.a2YTargetIndex).comp
        (S.yCoordinateBasis A hnormal hUsup).repr.toLinearMap := by
  apply LinearMap.ext
  intro y
  rw [FinePartition.SevenBlockData.a2YCoordinateMap,
    LinearMap.comp_apply]
  change S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, y), 0) = _
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [FinePartition.SevenBlockData.a2ClearingShear]
  simp only [LinearEquiv.prodCongr_apply,
    FinePartition.GraphSplits.pivotAbsorbShear_apply, map_zero, sub_zero]
  rw [LinearEquiv.trans_apply]
  change
    (Finsupp.domLCongr S.threeWayIndexEquiv)
        (S.threeWayCoordinateEquiv A hnormal hUsup ((0, y), 0)) = _
  rw [S.threeWayCoordinateEquiv_apply A hnormal hUsup]
  simp [Finsupp.sumElim_eq_add, ← Finsupp.mapDomain_comp]
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- The image of the original `M₁` `y` axis is exactly the four Lemma A.2
Y-coordinate blocks `Φ₁`, `Φ₂`, `Φ₅` and `Φ₆`. -/
theorem FinePartition.SevenBlockData.a2YCoordinateMap_range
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
    LinearMap.range (S.a2YCoordinateMap A hnormal hUsup) =
      Finsupp.supported F2 F2 (Set.range S.a2YTargetIndex) := by
  rw [S.a2YCoordinateMap_eq A hnormal hUsup]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← Submodule.map_top, ← Finsupp.supported_univ,
    Finsupp.lmapDomain_supported]
  congr 2
  exact Set.image_univ

section Step1ZAxis

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- The `y` axis has no retained `Z` coordinate: the `y` and `z` clauses of
Step 1 read disjoint tail blocks. -/
theorem threeWayZ_a2Projection_fullYAxisMap
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullYAxisMap A U y))) = 0 := by
  classical
  ext k
  change (Finsupp.mapDomain (Basis26.FullYIndex A U) y)
      (Sum.inr (Sum.inr (Sum.inr k))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨yIndex, hyIndex⟩
  simp [Basis26.FullYIndex] at hyIndex

/-- The Step-1 `z`-pivot shear fixes the `y` axis, so the `y` and `z` clauses
of Step 1 are independent and commute. -/
theorem step1ZAmbientShear_apply_yAxis
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullYAxisMap A U y) =
      Basis26.fullYAxisMap A U y :=
  step1ZAmbientShear_eq_self_of_threeWayZ_eq_zero S H _
    (threeWayZ_a2Projection_fullYAxisMap y)

/-- The `y` axis has no core-`p` coordinate. -/
theorem corePProj_fullYAxisMap
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    NormalForm.BlockCount.corePProj A U (Basis26.fullYAxisMap A U y) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain (Basis26.FullYIndex A U) y)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A
          s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨yIndex, hyIndex⟩
  simp [Basis26.FullYIndex,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hyIndex

/-- The Step-1 `p`-pivot shear fixes the `y` axis: the `p` clause reads the
core-`p` block, which the `y` axis misses. -/
theorem step1AmbientShear_apply_yAxis
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    step1AmbientShear A H (Basis26.fullYAxisMap A U y) =
      Basis26.fullYAxisMap A U y :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_fullYAxisMap (U := U) y)

end FinePartition.Step1

end Step1ZAxis

end Grassmann.Pseudorandom
