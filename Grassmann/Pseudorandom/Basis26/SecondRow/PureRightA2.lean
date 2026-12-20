import Grassmann.Pseudorandom.Basis26.SecondRow.LiveRouting
import Grassmann.Pseudorandom.FinePartition.FullA2.CoreCoordinates
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# The pure-right axis through the A₁₁, Step-1 and Lemma A.2 changes

In form (18) of TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*, §5.2) the pure-right variables `w` are those in `rowspan(M₂)` and
`rowspan(M₃)` only. This file shows that the original `w` axis (the standard basis vectors of
the `w` coordinates) is fixed by the A₁₁ shear (Step 3 of §5.5, which moves part of `Span(A₁₁)`
into `A₁₂`), by the Step-1 `y`-, `z`- and `p`-pivot shears of §5.5, and by the coordinate
change of Lemma A.2 (the seven-block decomposition of Appendix A) combined with the Lemma A.3
change of the matched `p`/`q` bases, where it lands in the pure-right summand
(`pureRightA2Index`). The pure-right coordinates are thus static coordinates in the description
of the range of the second-row `K₂` map.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The inclusion of pure-right coefficient vectors into the coefficient space of all form-(18)
variables. -/
noncomputable def Basis26.fullPureRightAxisMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  Finsupp.lmapDomain F2 F2
    (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U)

/-- The Step-1 `y`-pivot shear fixes the complete pure-right axis because that axis has zero
`y` component in the Lemma A.2 coordinates. -/
theorem FinePartition.Step1.step1YAmbientShear_apply_pureRightAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (Basis26.fullPureRightAxisMap A U w) =
      Basis26.fullPureRightAxisMap A U w := by
  apply FinePartition.Step1.step1YAmbientShear_eq_self_of_threeWayY_eq_zero S H
  ext y
  change
    (Finsupp.mapDomain
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w)
        (Sum.inr (Sum.inr (Sum.inl y))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨wIndex, hwIndex⟩
  simp [NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable] at hwIndex

/-- The A₁₁ shear of Step 3 fixes the pure-right axis because it has no pure-left
coordinate. -/
theorem Basis26.ambientShear_apply_pureRightAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    FinePartition.A11.AmbientShear.fineA11AmbientShear A H
        (Basis26.fullPureRightAxisMap A U w) =
      Basis26.fullPureRightAxisMap A U w := by
  apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
  ext u
  change
    (Finsupp.mapDomain
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w)
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨wIndex, hwIndex⟩
  simp [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable] at hwIndex

/-- Changing the two mixed-coordinate bases leaves the pure-right summand
unchanged. -/
theorem FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_pureRightAxis
    {v p u q w blocks : Type*}
    (pChange : (p →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (qChange : (q →₀ F2) →ₗ[F2] (blocks →₀ F2))
    (x : w →₀ F2) :
    FinePartition.MatchedCoreCoordinates.changeCoreBases pChange qChange
        (Finsupp.mapDomain
          (fun j => Sum.inr (Sum.inr (Sum.inr j))) x) =
      Finsupp.mapDomain
        (fun j : w =>
          (Sum.inr (Sum.inr (Sum.inr j)) :
            v ⊕ ((blocks ⊕ u) ⊕ (blocks ⊕ w)))) x := by
  have hfactor :
      Finsupp.mapDomain
          (fun j : w =>
            (Sum.inr (Sum.inr (Sum.inr j)) :
              v ⊕ ((p ⊕ u) ⊕ (q ⊕ w)))) x =
        Finsupp.mapDomain Sum.inr
          (Finsupp.mapDomain Sum.inr (Finsupp.mapDomain Sum.inr x)) := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  rw [hfactor]
  unfold FinePartition.MatchedCoreCoordinates.changeCoreBases
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  dsimp only
  rw [FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  simp [Finsupp.sumElim_eq_add, ← Finsupp.mapDomain_comp]

/-- The matched-core coordinate equivalence fixes an arbitrary pure-right
coefficient vector. -/
theorem FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply_pureRightAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Finsupp.mapDomain
          (fun j => Sum.inr (Sum.inr (Sum.inr j))) w) =
      Finsupp.mapDomain
        (fun j => Sum.inr (Sum.inr (Sum.inr j))) w := by
  let pChange :
      NormalForm.BlockCount.CoreP A →ₗ[F2]
        (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) :=
    (Finsupp.domLCongr H.partition).toLinearMap.comp H.pBasis.repr.toLinearMap
  let qChange :
      NormalForm.BlockCount.CoreQ A →ₗ[F2]
        (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) :=
    (Finsupp.domLCongr H.partition).toLinearMap.comp H.qBasis.repr.toLinearMap
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  change
    FinePartition.MatchedCoreCoordinates.changeCoreBases pChange qChange
        (Finsupp.mapDomain (fun j => Sum.inr (Sum.inr (Sum.inr j))) w) = _
  exact @FinePartition.MatchedCoreCoordinates.changeCoreBases_apply_pureRightAxis
    (FinePartition.MatchedCoreCoordinates.CoreVIndex A)
    (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A)
    (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (NormalForm.BlockCount.CoreQIndex A)
    (NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H)
    pChange qChange w

/-- The index of a pure-right coordinate in the fine matched coordinates after the Lemma A.2
coordinate change. -/
def FinePartition.SevenBlockData.pureRightA2Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))

/-- The full coordinate change of Lemma A.2 and of the matched `p`/`q` core (Lemma A.3) sends
the original pure-right axis to the pure-right summand, coordinate by coordinate
(`pureRightA2Index`). -/
theorem FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pureRightAxis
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
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Basis26.fullPureRightAxisMap A U w) =
      Finsupp.mapDomain (S.pureRightA2Index H) w := by
  have hfactor :
      Finsupp.mapDomain
          (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w =
        Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core))
          (Finsupp.mapDomain (fun j => Sum.inr (Sum.inr (Sum.inr j))) w) := by
    rw [← Finsupp.mapDomain_comp]
    rfl
  have hsplit :
      FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
          (Basis26.fullPureRightAxisMap A U w) =
        (Finsupp.mapDomain (fun j => Sum.inr (Sum.inr (Sum.inr j))) w, 0) := by
    change
      FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
          (Finsupp.mapDomain
            (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w) = _
    calc
      _ = FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
          (Finsupp.mapDomain (fun core => Sum.inr (Sum.inl core))
            (Finsupp.mapDomain (fun j => Sum.inr (Sum.inr (Sum.inr j))) w)) :=
        congrArg _ hfactor
      _ = _ :=
        FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply_coreCoordinates
          A U _
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [hsplit]
  simp
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply_pureRightAxis]
  simp [Finsupp.sumElim_eq_add, ← Finsupp.mapDomain_comp]
  rfl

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

/-- The pure-right `w` axis has zero `z` component in the Lemma A.2 coordinates. -/
theorem threeWayZ_a2Projection_fullPureRightAxisMap
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullPureRightAxisMap A U w))) = 0 := by
  classical
  ext k
  change (Finsupp.mapDomain
      (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w)
      (Sum.inr (Sum.inr (Sum.inr k))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨wIndex, hwIndex⟩
  simp [NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable] at hwIndex

/-- The Step-1 `z`-pivot shear fixes the pure-right `w` axis. -/
theorem step1ZAmbientShear_apply_pureRightAxis
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullPureRightAxisMap A U w) =
      Basis26.fullPureRightAxisMap A U w :=
  step1ZAmbientShear_eq_self_of_threeWayZ_eq_zero S H _
    (threeWayZ_a2Projection_fullPureRightAxisMap w)

/-- The pure-right `w` axis has no core-`p` coordinate. -/
theorem corePProj_fullPureRightAxisMap
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    NormalForm.BlockCount.corePProj A U
        (Basis26.fullPureRightAxisMap A U w) = 0 := by
  classical
  ext s
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  change (Finsupp.mapDomain
      (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U) w)
      (Sum.inr (Sum.inl
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A
          s))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨wIndex, hwIndex⟩
  simp [NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable,
    NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] at hwIndex

/-- The Step-1 `p`-pivot shear fixes the pure-right `w` axis. -/
theorem step1AmbientShear_apply_pureRightAxis
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A →₀ F2) :
    step1AmbientShear A H (Basis26.fullPureRightAxisMap A U w) =
      Basis26.fullPureRightAxisMap A U w :=
  step1AmbientShear_eq_self_of_corePProj_eq_zero A H _
    (corePProj_fullPureRightAxisMap (U := U) w)

end FinePartition.Step1

end Step1ZAxis

end Grassmann.Pseudorandom
