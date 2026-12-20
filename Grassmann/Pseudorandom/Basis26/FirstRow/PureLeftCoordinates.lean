import Grassmann.Pseudorandom.Basis26.FirstRow.Routing
import Grassmann.Pseudorandom.FinePartition.A11.Support
import Grassmann.Pseudorandom.FinePartition.FullA2.KernelCoordinates
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# Pure-left coordinates through the basis-(26) coordinate changes

Support facts for the pure-left (`u`) coordinates under the coordinate changes that produce the
basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, §5.5). Here `u` is the form-(18) family in `M₁` and `M₃`. The Step 1
`y`- and `z`-pivot shears fix the pure-left axis. In matched core coordinates a generator of the
family `A₁₁ = {q_j + σ(v, u) : j ∈ Ω₂}` of basis (19) has no `P`-copy coefficient, and its
`Q`-copy is its tied `Ω₂` coordinate (`Ω₂` indexes both part of `A₁₀` and all of `A₁₁`). The
Lemma A.2 and Lemma A.3 coordinate changes map a pure-left coordinate vector to the coordinate
vector of its renamed index with the same coefficient (`Basis26.PureLeft.matchedA2_single`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The Step-1 `y`-pivot shear fixes the complete pure-left axis because that
axis has zero retained `y` coordinate. -/
theorem FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U x := by
  apply FinePartition.Step1.step1YAmbientShear_eq_self_of_threeWayY_eq_zero S H
  ext y
  change
    (Finsupp.mapDomain (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x)
        (Sum.inr (Sum.inr (Sum.inl y))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, hu⟩
  simp [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hu

/-- If the isolated right summand is zero, changing its coordinates leaves
only the separated left component. -/
theorem Basis26.isolateAndRefineRightFinsuppEquiv_apply_of_right_zero
    {alpha beta gamma delta : Type*} (separate : alpha ≃ beta ⊕ gamma)
    (e : (gamma →₀ F2) ≃ₗ[F2] (delta →₀ F2)) (x : alpha →₀ F2)
    (hzero :
      (Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.domLCongr (R := F2) (M := F2) separate x)).2 = 0) :
    Basis26.isolateAndRefineRightFinsuppEquiv separate e x =
      Finsupp.mapDomain Sum.inl
        (Finsupp.sumFinsuppLEquivProdFinsupp F2
          (Finsupp.domLCongr (R := F2) (M := F2) separate x)).1 := by
  rw [Basis26.isolateAndRefineRightFinsuppEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, hzero, map_zero]
  simp [Finsupp.sumElim_eq_add]

/-- Refining the left summand transports an arbitrary vector supported on
that summand and does not create right-summand coefficients. -/
theorem Basis26.refineLeftFinsuppEquiv_apply_mapDomain_left
    {alpha beta gamma : Type*} (e : (alpha →₀ F2) ≃ₗ[F2] (gamma →₀ F2))
    (x : alpha →₀ F2) :
    Basis26.refineLeftFinsuppEquiv (β := beta) e
        (Finsupp.mapDomain Sum.inl x) =
      Finsupp.mapDomain Sum.inl (e x) := by
  rw [Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl]
  simp [Finsupp.sumElim_eq_add]

/-- In matched core coordinates, an A₁₁ generator has no `P`-copy coefficient. -/
theorem FinePartition.A11.Support.fineA11Generator_matchedCore_p_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
          (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega))
        (Sum.inr (Sum.inl (Sum.inl j))) = 0 := by
  have hp :
      NormalForm.BlockCount.corePProj A U
          (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega) = 0 := by
    simpa [FinePartition.A11.Support.fineA11PairCoreP,
      FinePartition.A11.ConcreteLift.fineA11PairFamily] using
      FinePartition.A11.Support.fineA11PairFamily_coreP_eq_zero A H omega
  let core := NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
    (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega)
  let sides := (Finsupp.sumFinsuppLEquivProdFinsupp F2 core).2
  let left := (Finsupp.sumFinsuppLEquivProdFinsupp F2 sides).1
  let pCoord := (Finsupp.sumFinsuppLEquivProdFinsupp F2 left).1
  have hpCoord : pCoord = 0 := by
    ext k
    have hpAt := congrArg (fun p => p k) hp
    simpa [pCoord, left, sides, core, NormalForm.BlockCount.corePProj,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def] using hpAt
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  change H.pBasis.repr pCoord (H.partition.symm j) = 0
  rw [hpCoord]
  simp

/-- In matched core coordinates, the `Q`-copy of an A₁₁ generator is its tied `Ω₂` coordinate
vector. -/
theorem FinePartition.A11.Support.fineA11Generator_matchedCore_q_eq_omega2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis) (omega : H.omega2)
    (j : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
          (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega))
        (Sum.inr (Sum.inr (Sum.inl j))) =
      Finsupp.single (Sum.inr omega) 1 j := by
  have hq :
      NormalForm.BlockCount.coreQProj A U
          (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega) =
        H.qBasis (H.partition.symm (Sum.inr omega)) := by
    simpa [FinePartition.A11.Support.fineA11PairCoreQ,
      FinePartition.A11.ConcreteLift.fineA11PairFamily] using
      FinePartition.A11.Support.fineA11PairFamily_coreQ_eq_basis A H omega
  let core := NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
    (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H omega)
  let sides := (Finsupp.sumFinsuppLEquivProdFinsupp F2 core).2
  let right := (Finsupp.sumFinsuppLEquivProdFinsupp F2 sides).2
  let qCoord := (Finsupp.sumFinsuppLEquivProdFinsupp F2 right).1
  have hqCoord : qCoord = H.qBasis (H.partition.symm (Sum.inr omega)) := by
    ext k
    have hqAt := congrArg (fun q => q k) hq
    simpa [qCoord, right, sides, core, NormalForm.BlockCount.coreQProj,
      NormalForm.BlockCount.coreQIndexIncl.eq_def] using hqAt
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  change (Finsupp.domLCongr (R := F2) (M := F2) H.partition
      (H.qBasis.repr qCoord)) j = _
  rw [hqCoord, H.qBasis.repr_self, Finsupp.domLCongr_single]
  simp

/-- The index of the pure-left coordinate `u` in the form-(18) core index. -/
def Basis26.PureLeft.coreIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A :=
  Sum.inr (Sum.inl (Sum.inr u))

/-- The index of the pure-left coordinate `u` after the Lemma A.3 matched-core change. -/
def Basis26.PureLeft.matchedCoreIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    FinePartition.MatchedCoreCoordinates.FineMatchedCoreIndex A H :=
  Sum.inr (Sum.inl (Sum.inr u))

/-- The index of the pure-left coordinate `u` in the displayed Lemma A.2 coordinates. -/
def Basis26.PureLeft.displayedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    FinePartition.FullA2Coordinates.FullA2DisplayedIndex A S :=
  Sum.inl (Basis26.PureLeft.coreIndex A u)

/-- The index of the pure-left coordinate `u` after both the Lemma A.2 and the matched-core
changes. -/
def Basis26.PureLeft.matchedA2Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H :=
  Sum.inl (Basis26.PureLeft.matchedCoreIndex H u)

/-- Reassociating the full form-(18) coefficient space puts a pure-left coordinate vector in the
core summand. -/
theorem Basis26.PureLeft.coreSplit_single
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv A U
        (Finsupp.single
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a) =
      (Finsupp.single (Basis26.PureLeft.coreIndex A u) a, 0) := by
  change Basis26.reassociateCoreThreeWayFinsuppEquiv
      (Finsupp.single
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr u))))) a) = _
  exact Basis26.reassociateCoreThreeWayFinsuppEquiv_single_core
    (Sum.inr (Sum.inl (Sum.inr u))) a

/-- The Lemma A.3 matched-basis change fixes pure-left core coordinate vectors. -/
theorem Basis26.PureLeft.matchedCore_single
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
        (Finsupp.single (Basis26.PureLeft.coreIndex A u) a) =
      Finsupp.single (Basis26.PureLeft.matchedCoreIndex H u) a := by
  rw [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply]
  let : Nonempty
      ((NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) ⊕
        (NormalForm.BlockCount.CoreQIndex A ⊕
          NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)) :=
    ⟨Sum.inl (Sum.inr u)⟩
  simp [FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates,
    FinePartition.MatchedCoreCoordinates.changeCoreBases,
    Basis26.PureLeft.coreIndex.eq_def, Basis26.PureLeft.matchedCoreIndex, Set.range_inl, Set.range_inr]

/-- The displayed Lemma A.2 change leaves a pure-left coordinate vector in the core block. -/
theorem Basis26.PureLeft.displayedA2_single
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        (Finsupp.single
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a) =
      Finsupp.single (Basis26.PureLeft.displayedIndex S u) a := by
  rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
  simp only [LinearEquiv.trans_apply]
  rw [Basis26.PureLeft.coreSplit_single]
  simp
  rfl

/-- The complete Lemma A.2 and Lemma A.3 coordinate change maps the pure-left coordinate vector
`single (pureLeftVariableIncl u) a` to `single (matchedA2Index u) a`. -/
theorem Basis26.PureLeft.matchedA2_single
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (Finsupp.single
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a) =
      Finsupp.single (Basis26.PureLeft.matchedA2Index S H u) a := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.PureLeft.displayedA2_single A hnormal hUsup]
  rw [Basis26.PureLeft.displayedIndex, Basis26.PureLeft.matchedA2Index]
  simp only [LinearEquiv.trans_apply]
  rw [Basis26.sumFinsuppEquiv_single_left]
  rw [LinearEquiv.prodCongr_apply]
  change (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
      (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
          (Finsupp.single (Basis26.PureLeft.coreIndex A u) a),
        (LinearEquiv.refl F2 _) 0) = _
  rw [Basis26.PureLeft.matchedCore_single]
  simp only [map_zero]
  rw [Basis26.sumFinsuppEquiv_symm_single_left]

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

/-- The pure-left `u` axis has no retained `Z` coordinate. -/
theorem threeWayZ_a2Projection_pureLeftAxisMap
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x))) = 0 := by
  classical
  ext k
  change (Finsupp.mapDomain
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U) x)
      (Sum.inr (Sum.inr (Sum.inr k))) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, hu⟩
  simp [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hu

/-- The Step-1 `z`-pivot shear fixes the pure-left `u` axis. -/
theorem step1ZAmbientShear_apply_pureLeftAxis
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U x :=
  step1ZAmbientShear_eq_self_of_threeWayZ_eq_zero S H _
    (threeWayZ_a2Projection_pureLeftAxisMap x)

end FinePartition.Step1

end Step1ZAxis

end Grassmann.Pseudorandom
