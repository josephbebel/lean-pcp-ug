import Grassmann.Pseudorandom.FinePartition.Step1.PZYComposition
import Grassmann.Pseudorandom.FinePartition.Step1Y.Form18Recoordination
import Grassmann.Pseudorandom.Eq30.FourthRange.A7RangeCoordinates
import Grassmann.Pseudorandom.Eq30.FourthSource.HeadReadout
import Grassmann.Pseudorandom.Eq30.Second.ResidualZSupport
import Grassmann.Pseudorandom.Eq30.FourthSource.PQRouting
import Grassmann.Pseudorandom.Eq30.FourthSource.TailShear
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualPQSupport

/-!
# Lemma 7.2: equation-(20) readouts for the first residual column support

Row-level facts about the fourth-row coefficient map (the coefficients of the rows of `M₄`), in
the basis of equation (20) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), used by `firstResidualK1SourceShift_column_eq_zero` in
the proof of Lemma 7.2.  There are three kinds of singleton basis vectors: a *head* vector of one
of the first six Lemma A.2 blocks `A₁ … A₆`, an *`A₇` range* vector (a vector
`z_k + p_s` of `A₇a`, `k ∈ Ψ₇a`, `s ∈ Δ₀'`, from the §5.5 Step 2 split of `A₇`), and a
`Δ₁` kernel lift (a vector `p_i + σ(q)` of `A₈`, `i ∈ Δ₁`).  For each kind the file proves that
its `σ` part vanishes at the clean `AYZ` coordinates (the `a, y, z` live coordinates of the
blocks `A₁ … A₆`) and at the two `Δ₀` `P` blocks `p_{Δ₀'}`, `p_{Δ₀''}`.  The four `Y`-pivot
head blocks (`A₁`, `A₂`, `A₅`, `A₆`) are read after the common-basis shear of §5.5 Step 1
recorded in `Basis26.NormalForm`; the `A₇` and `Δ₁` blocks keep their clean pivots.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

namespace MainTheorem.Eq30

/-- A singleton head vector (of one of the first six Lemma A.2 blocks) has zero `σ` part at a
clean `AYZ` coordinate whenever its `y` tail `Basis26.FourthRow.a2SigmaYTail` is zero there. -/
theorem fourthSigmaMap_single_head_apply_clean_eq_zero_of_yTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (head : Basis26.FourthRow.HeadIndex data.source.sharedA2)
    (clean : CleanKAYZCopiesIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6)
    (htail :
      Basis26.FourthRow.a2SigmaYTail A hnormal data.hUsup
          data.source.sharedA2
          (Basis26.FourthRow.headA2Index A data.source.sharedA2 head)
          (Sum.inl clean) = 0) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inl head) 1) 0) (Sum.inl clean) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inl head) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inl head) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  change
    data.source.fourthSourceLiveMap A hnormal data.hUsup
          (Pi.single (Sum.inl (Sum.inl head)) 1) (Sum.inl clean) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inl head)) 1) (Sum.inl clean) = 0
  rw [congrFun
    (data.source.fourthSourceLiveMap_single_head A hnormal data.hUsup head)
    (Sum.inl clean)]
  rw [data.source.fourthHeadAtom_eq_residual_add_clean
    A hnormal data.hUsup]
  have hresidual :
      data.source.fourthHeadResidual A hnormal data.hUsup head
          (Sum.inr (Sum.inl clean)) = 0 := by
    have hstep1 :
        data.source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1YCorrectionCoordinates A
                data.source.sharedA2 data.source.finePartition hnormal
                data.hUsup
                (Basis26.FourthRow.headA2Index A
                  data.source.sharedA2 head)))
            (Sum.inr (Sum.inl clean)) = 0 := by
      rw [data.source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1YCorrectionCoordinates_apply_clean
        A hnormal data.hUsup data.source.sharedA2
          data.source.finePartition _ _
    have hstep1Z :
        data.source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1ZCorrectionCoordinates A
                data.source.sharedA2 data.source.finePartition hnormal
                data.hUsup
                (Basis26.FourthRow.headA2Index A
                  data.source.sharedA2 head)))
            (Sum.inr (Sum.inl clean)) = 0 := by
      rw [data.source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1ZCorrectionCoordinates_apply_clean
        A hnormal data.hUsup data.source.sharedA2
          data.source.finePartition _ _
    unfold Basis26.Source.fourthHeadResidual
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply, hstep1Z, add_zero]
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
    rw [data.source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
    simp only [Finsupp.add_apply]
    rw [Basis26.FourthRow.a2SigmaCoordinates_apply_clean,
      Basis26.FourthRow.a2SigmaYTailCoordinates_apply_clean
        A hnormal data.hUsup,
      htail,
      Basis26.FourthRow.a11CorrectionCoordinates_eq_zero,
      hstep1]
    simp
    exact Basis26.FourthRow.step1PCorrectionCoordinates_apply_eq_zero
      A hnormal data.hUsup data.source.sharedA2 data.source.finePartition _ _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  rw [Finsupp.add_apply, hresidual, zero_add,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  unfold Basis26.Source.fourthCleanSourceMap
  simp only [LinearMap.comp_apply]
  have hleft :
      (LinearMap.funLeft F2 F2
          (fun k =>
            (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
              data.source.sharedA2 data.source.finePartition)))
          (Pi.single (Sum.inl (Sum.inl head)) 1) =
        Pi.single (Sum.inl head) 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hleft]
  unfold Basis26.Source.clearedFourthMap frequencyCombination
  simp [Basis26.Source.clearedK4Atom]
  rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  exact sub_self _

/-- An `A₇` range singleton has zero `σ` part at every clean `AYZ` coordinate. -/
theorem fourthSigmaMap_single_a7Range_apply_clean_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (range : Fin data.source.a7Rank)
    (clean : CleanKAYZCopiesIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inr (Sum.inl range)) 1) 0)
        (Sum.inl clean) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inr (Sum.inl range)) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inr (Sum.inl range)) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  unfold Basis26.Source.fourthSourceLiveMap
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
          ((Basis26.FourthRow.liveStaticCoefficientBasis
              data.source.sharedA2 data.source.finePartition).equivFun.symm
            (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1))
          (Sum.inl clean) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1)
          (Sum.inl clean) = 0
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition
          (Sum.inl (Sum.inr (Sum.inl range))) by simp]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range
    (A := A) data.source.sharedA2 data.source.finePartition range]
  rw [data.source.fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero
    A hnormal data.hUsup]
  unfold Basis26.Source.fourthCleanSourceMap
  simp only [LinearMap.comp_apply]
  have hleft :
      (LinearMap.funLeft F2 F2
          (fun k =>
            (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
              data.source.sharedA2 data.source.finePartition)))
          (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1) =
        Pi.single (Sum.inr (Sum.inl range)) 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hleft]
  unfold Basis26.Source.clearedFourthMap frequencyCombination
  simp [Basis26.Source.clearedK4Atom,
    Basis26.Source.fourthA7CleanRow]

/-- A `Δ₁` singleton has zero `σ` part at every clean `AYZ` coordinate. -/
theorem fourthSigmaMap_single_deltaOne_apply_clean_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (deltaOne : Fin data.source.delta1Count)
    (clean : CleanKAYZCopiesIndex
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inr (Sum.inr deltaOne)) 1) 0)
        (Sum.inl clean) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inr (Sum.inr deltaOne)) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inr (Sum.inr deltaOne)) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  unfold Basis26.Source.fourthSourceLiveMap
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
          ((Basis26.FourthRow.liveStaticCoefficientBasis
              data.source.sharedA2 data.source.finePartition).equivFun.symm
            (Pi.single (Sum.inl (Sum.inr (Sum.inr deltaOne))) 1))
          (Sum.inl clean) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inr (Sum.inr deltaOne))) 1)
          (Sum.inl clean) = 0
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inr (Sum.inr deltaOne))) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition
          (Sum.inl (Sum.inr (Sum.inr deltaOne))) by simp]
  rw [data.source.fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel
    A hnormal data.hUsup
    (hkernel :=
      Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
        A data.source.sharedA2 data.source.finePartition deltaOne)]
  unfold Basis26.Source.fourthCleanSourceMap
  simp only [LinearMap.comp_apply]
  have hleft :
      (LinearMap.funLeft F2 F2
          (fun k =>
            (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
              data.source.sharedA2 data.source.finePartition)))
          (Pi.single (Sum.inl (Sum.inr (Sum.inr deltaOne))) 1) =
        Pi.single (Sum.inr (Sum.inr deltaOne)) 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hleft]
  unfold Basis26.Source.clearedFourthMap frequencyCombination
  simp [Basis26.Source.clearedK4Atom,
    Basis26.Source.fourthDeltaOneCleanRow]

/-- Omitting the `p`-clause shear `step1AmbientShear` (applied before the Step-1 `Y` and `Z`
shears) does not change the full `A₇` coordinate at any index `t` that is not a pure-left (`u`)
slot: the correction is a pure-left vector, whose full `A₇` coordinates are supported on the
pure-left slots. -/
theorem Basis26.Source.fullA7Coordinates_step1ZYP_apply_eq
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
    (source : Basis26.Source A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (t : source.sharedA2.fullA7CoefficientIndex source.finePartition)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u ≠ t) :
    source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1AmbientShear A source.finePartition x)))
        t =
      source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition) x)) t := by
  rw [FinePartition.Step1.step1ZY_step1AmbientShear_eq_add_pureLeft, map_add,
    Finsupp.add_apply,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup source.sharedA2 source.finePartition _,
    FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap_apply_eq_zero
      source.sharedA2 source.finePartition _ t ht,
    add_zero]

/-- The Step-1 `y` shear clears every `p_{Δ₀}` readout of a head whose Lemma A.2 column is one of
the four `y`-pivot blocks. -/
theorem fourthCoefficientLiveMap_yPivotHead_apply_deltaZeroP_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (head : Basis26.FourthRow.HeadIndex data.source.sharedA2)
    (pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2)
    (hhead :
      Basis26.FourthRow.headA2Index A data.source.sharedA2 head =
        FinePartition.Step1.yPivotColumn data.source.sharedA2 pivot)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
        (data.source.sharedA2.a2CoefficientLift data.source.finePartition
          (Basis26.FourthRow.headA2Index A data.source.sharedA2 head))
        (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
  rw [data.source.fourthCoefficientLiveMap_privatePLive_preA11
    A hnormal data.hUsup]
  rw [data.source.sharedA2.fullA7SimultaneousCoordinateEquiv_pHeadTarget]
  let x := FinePartition.Step1.step1ZAmbientShear A data.U
    (FinePartition.Step1.step1ZSupportedCorrection data.source.sharedA2
      data.source.finePartition)
    (FinePartition.Step1.step1YAmbientShear A data.U
      (FinePartition.Step1.step1YSupportedCorrection data.source.sharedA2
        data.source.finePartition)
      (FinePartition.Step1.step1AmbientShear A data.source.finePartition
        (data.source.sharedA2.a2CoefficientLift data.source.finePartition
          (Basis26.FourthRow.headA2Index A data.source.sharedA2 head)).1))
  have hp : NormalForm.BlockCount.corePProj A data.U x = 0 := by
    dsimp only [x]
    rw [FinePartition.Step1.corePProj_step1ZAmbientShear]
    apply FinePartition.Step1.corePProj_step1YAmbientShear_eq_zero
    rw [FinePartition.Step1.a2Projection_step1AmbientShear,
      FinePartition.Step1.corePProj_step1AmbientShear, hhead]
    exact
      FinePartition.Step1.step1YSupportedCorrection_a2Projection_coefficientLift
        data.source.sharedA2 data.source.finePartition pivot
  change
    (data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
      data.source.finePartition x)
      (data.source.sharedA2.a7PHeadTargetIndex data.source.finePartition
        (Sum.inl delta0)) = 0
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  change
    (Basis26.FourthRow.a7RightProjection A data.source.sharedA2
      data.source.finePartition
      (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
        data.hUsup data.source.finePartition x)) (Sum.inr delta0) = 0
  rw [Basis26.FourthRow.a7RightProjection_apply]
  let pair :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.equivMapDomain
          (data.source.sharedA2.separateA7CoefficientIndexEquiv
            data.source.finePartition)
          (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
            data.hUsup data.source.finePartition x))).2)
  change
    (data.source.sharedA2.a7CoefficientCoordinateEquiv
      data.source.finePartition pair) (Sum.inr delta0) = 0
  have hpair : pair = 0 := by
    apply Prod.ext
    · ext z7
      dsimp only [pair]
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp,
        Finsupp.fst_sumFinsuppLEquivProdFinsupp,
        Finsupp.equivMapDomain_apply]
      change
        (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
          data.hUsup data.source.finePartition x) (Sum.inr (Sum.inr z7)) = 0
      let core :=
        NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection
          A data.U x
      let a2 :=
        data.source.sharedA2.a2DisplayedCoordinateEquiv A hnormal data.hUsup
          (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A data.U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A data.U x))
      have hdisplay :
          data.source.sharedA2.fullA2DisplayedCoordinateEquiv A hnormal
              data.hUsup x =
            Finsupp.mapDomain Sum.inl core + Finsupp.mapDomain Sum.inr a2 := by
        rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv]
        simp only [LinearEquiv.trans_apply]
        rw [FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply]
        simp [core, a2, Finsupp.sumElim_eq_add]
      have hmatched :
          data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
              data.hUsup data.source.finePartition x =
            Finsupp.mapDomain Sum.inl
                (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
                  A data.source.finePartition core) +
              Finsupp.mapDomain Sum.inr a2 := by
        rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
          LinearEquiv.trans_apply, hdisplay, map_add]
        congr 1
        · rw [LinearEquiv.trans_apply,
            FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
            LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
            LinearEquiv.refl_apply]
          simp [Finsupp.sumElim_eq_add]
        · rw [LinearEquiv.trans_apply,
            FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
            LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
            LinearEquiv.refl_apply]
          simp [Finsupp.sumElim_eq_add]
      rw [hmatched]
      rw [Finsupp.add_apply]
      rw [show
          (Finsupp.mapDomain Sum.inl
            (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
              A data.source.finePartition core) :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A
                data.source.sharedA2 data.source.finePartition →₀ F2)
              (Sum.inr (Sum.inr z7)) = 0 by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, hj⟩
        cases hj]
      rw [zero_add, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      change a2 (Sum.inr z7) = 0
      have hA2 :
          NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A data.U
              (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A data.U x) =
            AppendixA2.sevenBlockFamily data.source.sharedA2.a1
              data.source.sharedA2.y1 data.source.sharedA2.z1
              data.source.sharedA2.a2 data.source.sharedA2.y2
              data.source.sharedA2.a3 data.source.sharedA2.z3
              data.source.sharedA2.a4 data.source.sharedA2.sigma4
              data.source.sharedA2.y5 data.source.sharedA2.z5
              data.source.sharedA2.y6 data.source.sharedA2.z7
              (Basis26.FourthRow.headA2Index A data.source.sharedA2 head) := by
        dsimp only [x]
        rw [FinePartition.Step1.a2Projection_step1ZAmbientShear,
          FinePartition.Step1.a2Projection_step1YAmbientShear,
          FinePartition.Step1.a2Projection_step1AmbientShear]
        exact data.source.sharedA2.a2Projection_apply_coefficientLift
          data.source.finePartition _
      dsimp only [a2]
      rw [hA2,
        Basis26.FourthRow.a2DisplayedCoordinateEquiv_sevenBlockFamily,
        Basis26.FourthRow.cleanA2Row_head]
      rw [Finsupp.add_apply]
      rw [show
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.cleanHeadRow A data.source.sharedA2 head) :
              (CleanKAYZCopiesIndex data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 ⊕ Fin data.source.sharedA2.n7) →₀ F2)
              (Sum.inr z7) = 0 by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨clean, hclean⟩
        cases hclean]
      rw [zero_add]
      exact Basis26.FourthRow.a2SigmaYTail_apply_seventh A hnormal
        data.hUsup data.source.sharedA2
        (Basis26.FourthRow.headA2Index A data.source.sharedA2 head) z7
    · ext delta
      dsimp only [pair]
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp,
        Finsupp.equivMapDomain_apply]
      change
        (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
          data.hUsup data.source.finePartition x)
            (data.source.sharedA2.fullA2FineMatchedPIndex
              data.source.finePartition
                (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))))) = 0
      rw [data.source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
      rw [hp, map_zero, Finsupp.zero_apply]
  rw [hpair, map_zero]
  rfl

/-- A singleton `y`-pivot head vector has zero `σ` part on both `Δ₀` `P` blocks. -/
theorem fourthSigmaMap_single_yPivotHead_apply_deltaZeroP_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (head : Basis26.FourthRow.HeadIndex data.source.sharedA2)
    (pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2)
    (hhead :
      Basis26.FourthRow.headA2Index A data.source.sharedA2 head =
        FinePartition.Step1.yPivotColumn data.source.sharedA2 pivot)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inl head) 1) 0)
        (Sum.inr
          (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inl head) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inl head) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  unfold Basis26.Source.fourthSourceLiveMap
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
          ((Basis26.FourthRow.liveStaticCoefficientBasis
              data.source.sharedA2 data.source.finePartition).equivFun.symm
            (Pi.single (Sum.inl (Sum.inl head)) 1))
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inl head)) 1)
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inl head)) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition
          (Sum.inl (Sum.inl head)) by simp]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_head A]
  rw [fourthCoefficientLiveMap_yPivotHead_apply_deltaZeroP_eq_zero
    data hnormal head pivot hhead delta0]
  unfold Basis26.Source.fourthCleanSourceMap
  simp only [LinearMap.comp_apply]
  have hleft :
      (LinearMap.funLeft F2 F2
          (fun k =>
            (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
              data.source.sharedA2 data.source.finePartition)))
          (Pi.single (Sum.inl (Sum.inl head)) 1) =
        Pi.single (Sum.inl head) 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hleft]
  unfold Basis26.Source.clearedFourthMap frequencyCombination
  simp [Basis26.Source.clearedK4Atom]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨clean, hclean⟩
  cases hclean

/-- The `A₇` graph-split coordinates of the `row`-th range vector, on the codomain (`p_{Δ₀}`)
branch, are the indicator of the matched index `Sum.inl row`. -/
theorem a7GraphSplitMap_apply_range_codomain
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (row : Fin (S.a7RangeRank H)) (delta : S.a7CodomainIndex H) :
    Basis26.FourthRow.a7GraphSplitMap A S H (S.a7RangeVector H row)
        (Sum.inr delta) =
      Finsupp.single (Sum.inl row) 1 delta := by
  calc
    _ = ((Finsupp.single (Sum.inl (Sum.inl row)) 1 +
          Finsupp.single (Sum.inr (Sum.inl row)) 1) :
        S.a7CoefficientIndex H →₀ F2) (Sum.inr delta) := by
      exact congrArg
        (fun coordinates : S.a7CoefficientIndex H →₀ F2 =>
          coordinates (Sum.inr delta))
        (Basis26.FourthRow.a7GraphSplitMap_apply_range A S H row)
    _ = _ := by
      change
        (Finsupp.single (Sum.inl (Sum.inl row)) 1 :
            S.a7CoefficientIndex H →₀ F2) (Sum.inr delta) +
          (Finsupp.single (Sum.inr (Sum.inl row)) 1 :
            S.a7CoefficientIndex H →₀ F2) (Sum.inr delta) =
          (Finsupp.single (Sum.inl row) 1 :
            S.a7CodomainIndex H →₀ F2) delta
      have hleft :
          (Sum.inr delta : S.a7CoefficientIndex H) ≠
            Sum.inl (Sum.inl row) := by
        intro hindex
        cases hindex
      have hleftEval :
          (Finsupp.single (Sum.inl (Sum.inl row)) 1 :
            S.a7CoefficientIndex H →₀ F2) (Sum.inr delta) = 0 :=
        Finsupp.single_eq_of_ne hleft
      rw [hleftEval, zero_add]
      by_cases hdelta : delta = Sum.inl row
      · subst delta
        have hrightEval :
            (Finsupp.single (Sum.inr (Sum.inl row)) 1 :
              S.a7CoefficientIndex H →₀ F2)
                (Sum.inr (Sum.inl row)) = 1 :=
          Finsupp.single_eq_same
        have htargetEval :
            (Finsupp.single (Sum.inl row) 1 :
              S.a7CodomainIndex H →₀ F2) (Sum.inl row) = 1 :=
          Finsupp.single_eq_same
        rw [hrightEval, htargetEval]
      · have hright :
            (Sum.inr delta : S.a7CoefficientIndex H) ≠
              Sum.inr (Sum.inl row) := by
          intro hindex
          exact hdelta (Sum.inr.inj hindex)
        have hrightEval :
            (Finsupp.single (Sum.inr (Sum.inl row)) 1 :
              S.a7CoefficientIndex H →₀ F2) (Sum.inr delta) = 0 :=
          Finsupp.single_eq_of_ne hright
        have htargetEval :
            (Finsupp.single (Sum.inl row) 1 :
              S.a7CodomainIndex H →₀ F2) delta = 0 :=
          Finsupp.single_eq_of_ne hdelta
        rw [hrightEval, htargetEval]

/-- An `A₇` range coefficient reads as its matched singleton on the two `Δ₀` `P` blocks. -/
theorem fourthCoefficientLiveMap_a7Range_apply_deltaZeroP
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (range : Fin data.source.a7Rank)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
        ((Basis26.FourthRow.a7CoefficientLift (U := data.U)
          (hPairDis := data.hPairDis) A data.source.sharedA2
          data.source.finePartition).toFun
          (data.source.sharedA2.a7RangeVector data.source.finePartition range))
        (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) =
      Finsupp.single (Sum.inl range) 1 delta0 := by
  let z : data.source.sharedA2.z7Submodule :=
    data.source.sharedA2.a7RangeVector data.source.finePartition range
  let coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A data.hPairDis :=
    (Basis26.FourthRow.a7CoefficientLift (U := data.U)
      (hPairDis := data.hPairDis) A data.source.sharedA2
      data.source.finePartition).toFun z
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup coefficient
        (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = _
  refine (data.source.fourthCoefficientLiveMap_privatePLive_preA11
    A hnormal data.hUsup coefficient (Sum.inl delta0)).trans ?_
  let coordinates :=
    data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
      data.source.finePartition
      (FinePartition.Step1.step1ZAmbientShear A data.U
        (FinePartition.Step1.step1ZSupportedCorrection
          data.source.sharedA2 data.source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A data.U
          (FinePartition.Step1.step1YSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            coefficient.1)))
  change
    (data.source.sharedA2.fullA7SimultaneousCoordinateEquiv
      data.source.finePartition coordinates)
        (data.source.sharedA2.a7SimultaneousPHeadTargetIndex
          data.source.finePartition (Sum.inl delta0)) = _
  refine (data.source.sharedA2.fullA7SimultaneousCoordinateEquiv_pHeadTarget
    data.source.finePartition coordinates (Sum.inl delta0)).trans ?_
  let qFix : NormalForm.BlockCount.CoreQ A :=
    Basis26.FourthRow.a7Step1ZCorrection A data.source.sharedA2
      data.source.finePartition z
  have hstep1 :
      FinePartition.Step1.step1ZAmbientShear A data.U
          (FinePartition.Step1.step1ZSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A data.U
            (FinePartition.Step1.step1YSupportedCorrection
              data.source.sharedA2 data.source.finePartition)
            coefficient.1) =
        coefficient.1 + Basis26.fullQAxisMap A data.U qFix := by
    dsimp only [coefficient, qFix]
    exact (congrArg
        (FinePartition.Step1.step1ZAmbientShear A data.U
          (FinePartition.Step1.step1ZSupportedCorrection
            data.source.sharedA2 data.source.finePartition))
        (Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
          A data.source.sharedA2 data.source.finePartition z)).trans
      (Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift
        A data.source.sharedA2 data.source.finePartition z)
  have hq :
      (data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
        data.source.finePartition
        (coefficient.1 + Basis26.fullQAxisMap A data.U qFix))
        (data.source.sharedA2.a7PHeadTargetIndex data.source.finePartition
          (Sum.inl delta0)) =
      (data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
        data.source.finePartition coefficient.1)
        (data.source.sharedA2.a7PHeadTargetIndex data.source.finePartition
          (Sum.inl delta0)) := by
    rw [map_add, Finsupp.add_apply,
      data.source.sharedA2.qAxis_pHeadTarget_eq_zero A hnormal data.hUsup
        data.source.finePartition qFix (Sum.inl delta0), add_zero]
  dsimp only [coordinates]
  refine (Basis26.Source.fullA7Coordinates_step1ZYP_apply_eq A hnormal
      data.hUsup data.source coefficient.1 _
      (by
        intro u
        simp [Basis26.PureLeft.a7Index,
          FinePartition.SevenBlockData.a7PHeadTargetIndex])).trans ?_
  refine ((congrArg
    (fun ambient =>
      (data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
        data.source.finePartition ambient)
        (data.source.sharedA2.a7PHeadTargetIndex data.source.finePartition
          (Sum.inl delta0))) hstep1).trans hq).trans ?_
  dsimp only [coefficient]
  change
    (data.source.sharedA2.a7MatchedCoordinateEquiv data.source.finePartition
      (Basis26.FourthRow.a7FineMatchedInputMap A data.source.sharedA2
        data.source.finePartition hnormal data.hUsup z))
        (Sum.inr (Sum.inr delta0)) =
      Finsupp.single (Sum.inl range) 1 delta0
  refine (congrArg
    (fun coordinates => coordinates (Sum.inr (Sum.inr delta0)))
    (Basis26.FourthRow.a7Coordinates_eq_residual_add_graph A
      data.source.sharedA2 data.source.finePartition hnormal data.hUsup z)).trans ?_
  change
    (Finsupp.mapDomain Sum.inl
        (Basis26.FourthRow.a7ResidualMap A data.source.sharedA2
          data.source.finePartition hnormal data.hUsup z) :
          data.source.sharedA2.fullA7CoefficientIndex
            data.source.finePartition →₀ F2) (Sum.inr (Sum.inr delta0)) +
      (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a7GraphSplitMap A data.source.sharedA2
          data.source.finePartition z)) (Sum.inr (Sum.inr delta0)) = _
  have hrest :
      (Finsupp.mapDomain Sum.inl
        (Basis26.FourthRow.a7ResidualMap A data.source.sharedA2
          data.source.finePartition hnormal data.hUsup z) :
            data.source.sharedA2.fullA7CoefficientIndex
              data.source.finePartition →₀ F2)
          (Sum.inr (Sum.inr delta0)) = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨rest, hrest⟩
    cases hrest
  calc
    _ = 0 +
        (Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A data.source.sharedA2
            data.source.finePartition z)) (Sum.inr (Sum.inr delta0)) :=
      congrArg
        (fun value => value +
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A data.source.sharedA2
              data.source.finePartition z)) (Sum.inr (Sum.inr delta0))) hrest
    _ = (Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A data.source.sharedA2
            data.source.finePartition z)) (Sum.inr (Sum.inr delta0)) :=
      zero_add _
    _ = (Basis26.FourthRow.a7GraphSplitMap A data.source.sharedA2
          data.source.finePartition z) (Sum.inr delta0) := by
      exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _
    _ = _ := by
      dsimp only [z]
      exact a7GraphSplitMap_apply_range_codomain A
        data.source.sharedA2 data.source.finePartition range delta0

/-- An `A₇` range singleton has zero `σ` part on both `Δ₀` `P` blocks: its graph singleton is
its clean `P0` row. -/
theorem fourthSigmaMap_single_a7Range_apply_deltaZeroP_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (range : Fin data.source.a7Rank)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inr (Sum.inl range)) 1) 0)
        (Sum.inr
          (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inr (Sum.inl range)) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inr (Sum.inl range)) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  unfold Basis26.Source.fourthSourceLiveMap
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
          ((Basis26.FourthRow.liveStaticCoefficientBasis
              data.source.sharedA2 data.source.finePartition).equivFun.symm
            (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1))
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1)
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition
          (Sum.inl (Sum.inr (Sum.inl range))) by simp]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range
    (A := A) data.source.sharedA2 data.source.finePartition range]
  apply sub_eq_zero.mpr
  calc
    _ = (Finsupp.single (Sum.inl range) 1 :
          data.source.sharedA2.qDelta0SplitIndex
              data.source.finePartition →₀ F2) delta0 :=
      fourthCoefficientLiveMap_a7Range_apply_deltaZeroP
        data hnormal range delta0
    _ = _ := by
      unfold Basis26.Source.fourthCleanSourceMap
      simp only [LinearMap.comp_apply]
      have hleft :
          (LinearMap.funLeft F2 F2
              (fun k =>
                (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition)))
              (Pi.single (Sum.inl (Sum.inr (Sum.inl range))) 1) =
            Pi.single (Sum.inr (Sum.inl range)) 1 := by
        funext k
        simp [Pi.single_apply]
      have hclean := congrArg
        (fun frequency => data.source.clearedFourthMap A frequency
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0)))) hleft
      refine Eq.trans ?_ hclean.symm
      unfold Basis26.Source.clearedFourthMap frequencyCombination
      rcases delta0 with delta0 | delta0 <;>
        simp [Basis26.Source.clearedK4Atom,
          Basis26.Source.fourthA7CleanRow,
          Basis26.Source.privatePLiveIndex, cleanKPQ_P0Index,
          cleanKPQ_P0ppIndex, cleanKPQ_Z0Index,
          Pi.single_apply]
      · split_ifs with hdelta
        · have hindex : delta0 = range := Sum.inl.inj hdelta
          subst range
          exact Finsupp.single_eq_same
        · apply Finsupp.single_eq_of_ne
          intro hindex
          apply hdelta
          exact congrArg Sum.inl (Sum.inl.inj hindex)

/-- An `A₈` kernel lift (indexed by `Δ₁`) has zero readout at every `Δ₀` `P` coordinate. -/
theorem fourthCoefficientLiveMap_fineCoreLift_deltaOne_apply_deltaZeroP_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (j : data.source.finePartition.delta1)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
        ((FinePartition.CorePQLift.fineCorePQLift A data.source.finePartition
          (Sum.inl (Sum.inl (Sum.inl j))) :
            NormalForm.BlockCount.fourthA2Kernel A data.hPairDis) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A data.hPairDis)
        (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
  let kernelCoefficient :
      NormalForm.BlockCount.fourthA2Kernel A data.hPairDis :=
    FinePartition.CorePQLift.fineCorePQLift A data.source.finePartition
      (Sum.inl (Sum.inl (Sum.inl j)))
  let coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A data.hPairDis := kernelCoefficient
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup coefficient
        (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0
  refine (data.source.fourthCoefficientLiveMap_privatePLive_preA11
    A hnormal data.hUsup coefficient (Sum.inl delta0)).trans ?_
  let coordinates :=
    data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
      data.source.finePartition
      (FinePartition.Step1.step1ZAmbientShear A data.U
        (FinePartition.Step1.step1ZSupportedCorrection
          data.source.sharedA2 data.source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A data.U
          (FinePartition.Step1.step1YSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            coefficient.1)))
  change
    (data.source.sharedA2.fullA7SimultaneousCoordinateEquiv
      data.source.finePartition coordinates)
        (data.source.sharedA2.a7SimultaneousPHeadTargetIndex
          data.source.finePartition (Sum.inl delta0)) = 0
  refine (data.source.sharedA2.fullA7SimultaneousCoordinateEquiv_pHeadTarget
    data.source.finePartition coordinates (Sum.inl delta0)).trans ?_
  have hstep1 :
      FinePartition.Step1.step1ZAmbientShear A data.U
          (FinePartition.Step1.step1ZSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A data.U
            (FinePartition.Step1.step1YSupportedCorrection
              data.source.sharedA2 data.source.finePartition)
            coefficient.1) = coefficient.1 := by
    have ha2 :=
      Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
        (U := data.U) A coefficient kernelCoefficient.property
    rw [FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
        A data.U _ _ ha2,
      FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
        A data.U _ _ ha2]
  dsimp only [coordinates]
  refine (Basis26.Source.fullA7Coordinates_step1ZYP_apply_eq A hnormal
      data.hUsup data.source coefficient.1 _
      (by
        intro u
        simp [Basis26.PureLeft.a7Index,
          FinePartition.SevenBlockData.a7PHeadTargetIndex])).trans ?_
  refine (congrArg
    (fun ambient =>
      (data.source.sharedA2.fullA7CoordinateEquiv A hnormal data.hUsup
        data.source.finePartition ambient)
        (data.source.sharedA2.a7PHeadTargetIndex data.source.finePartition
          (Sum.inl delta0))) hstep1).trans ?_
  dsimp only [coefficient]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  change
    (Basis26.FourthRow.a7RightProjection A data.source.sharedA2
      data.source.finePartition
      (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
        data.hUsup data.source.finePartition kernelCoefficient.1))
        (Sum.inr delta0) = 0
  rw [Basis26.FourthRow.a7RightProjection_apply]
  let pair :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.equivMapDomain
          (data.source.sharedA2.separateA7CoefficientIndexEquiv
            data.source.finePartition)
          (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
            data.hUsup data.source.finePartition kernelCoefficient.1))).2)
  change
    (data.source.sharedA2.a7CoefficientCoordinateEquiv
      data.source.finePartition pair) (Sum.inr delta0) = 0
  have hpair : pair = 0 := by
    apply Prod.ext
    · ext z7
      dsimp only [pair]
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp,
        Finsupp.fst_sumFinsuppLEquivProdFinsupp,
        Finsupp.equivMapDomain_apply]
      change
        (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
          data.hUsup data.source.finePartition kernelCoefficient.1)
            (Sum.inr (Sum.inr z7)) = 0
      rw [data.source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
        A hnormal data.hUsup data.source.finePartition kernelCoefficient]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨core, hcore⟩
      cases hcore
    · ext delta
      dsimp only [pair]
      simp only [Finsupp.snd_sumFinsuppLEquivProdFinsupp,
        Finsupp.equivMapDomain_apply]
      change
        (data.source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal
          data.hUsup data.source.finePartition kernelCoefficient.1)
            (data.source.sharedA2.fullA2FineMatchedPIndex
              data.source.finePartition
                (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta))))) = 0
      rw [data.source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
      have hp :
          NormalForm.BlockCount.corePProj A data.U kernelCoefficient.1 =
            data.source.finePartition.pBasis
              (FinePartition.delta1PIndex data.source.finePartition j) := by
        dsimp only [kernelCoefficient]
        change FinePartition.A8.corePRead A
            (FinePartition.A8.correctionFamily A data.source.finePartition j) =
          data.source.finePartition.pBasis
            (FinePartition.delta1PIndex data.source.finePartition j)
        exact FinePartition.A8.corePRead_correctionFamily
          A data.source.finePartition j
      rw [hp]
      simp [FinePartition.delta1PIndex]
  rw [hpair, map_zero]
  rfl

/-- The live `N1` basis vector is the `A₈` kernel lift with the matching `Δ₁` index. -/
theorem liveStaticCoefficientBasis_apply_deltaOne_eq_fineCoreLift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (d : Fin data.source.delta1Count) :
    Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition (Sum.inl (Sum.inr (Sum.inr d))) =
      FinePartition.CorePQLift.fineCorePQLift A data.source.finePartition
        (Sum.inl (Sum.inl (Sum.inl
          ((Basis26.FourthRow.deltaOneIndexEquiv
            data.source.finePartition).symm d)))) := by
  apply (Basis26.FourthRow.liveStaticCoefficientBasis
    data.source.sharedA2 data.source.finePartition).repr.injective
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis
    data.source.sharedA2 data.source.finePartition).repr_self]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_repr_deltaOneLift]
  simp [eq29ClearedK4_N1]

/-- A `Δ₁` singleton has zero `σ` part on either `Δ₀` `P` block. -/
theorem fourthSigmaMap_single_deltaOne_apply_deltaZeroP_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (d : Fin data.source.delta1Count)
    (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim (Pi.single (Sum.inr (Sum.inr d)) 1) 0)
        (Sum.inr
          (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
  classical
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  have hsplit :
      (Sum.elim (Pi.single (Sum.inr (Sum.inr d)) 1) 0 :
        Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
            data.source.finePartition → F2) =
        Pi.single
          ((Sum.inl (Sum.inr (Sum.inr d)) :
            Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition)) 1 := by
    funext source
    rcases source with source | source <;> simp [Pi.single_apply]
  rw [hsplit]
  unfold Basis26.Source.fourthSourceLiveMap
  change
    data.source.fourthCoefficientLiveMap A hnormal data.hUsup
          ((Basis26.FourthRow.liveStaticCoefficientBasis
              data.source.sharedA2 data.source.finePartition).equivFun.symm
            (Pi.single (Sum.inl (Sum.inr (Sum.inr d))) 1))
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) -
        data.source.fourthCleanSourceMap A
          (Pi.single (Sum.inl (Sum.inr (Sum.inr d))) 1)
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0))) = 0
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inr (Sum.inr d))) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition
          (Sum.inl (Sum.inr (Sum.inr d))) by simp]
  rw [liveStaticCoefficientBasis_apply_deltaOne_eq_fineCoreLift data d]
  apply sub_eq_zero.mpr
  calc
    _ = 0 :=
      fourthCoefficientLiveMap_fineCoreLift_deltaOne_apply_deltaZeroP_eq_zero
        data hnormal
          ((Basis26.FourthRow.deltaOneIndexEquiv
            data.source.finePartition).symm d) delta0
    _ = _ := by
      unfold Basis26.Source.fourthCleanSourceMap
      simp only [LinearMap.comp_apply]
      have hleft :
          (LinearMap.funLeft F2 F2
              (fun k =>
                (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition)))
              (Pi.single (Sum.inl (Sum.inr (Sum.inr d))) 1) =
            Pi.single (Sum.inr (Sum.inr d)) 1 := by
        funext k
        simp [Pi.single_apply]
      have hclean := congrArg
        (fun frequency => data.source.clearedFourthMap A frequency
          (Sum.inr (data.source.privatePLiveIndex (Sum.inl delta0)))) hleft
      refine Eq.trans ?_ hclean.symm
      unfold Basis26.Source.clearedFourthMap frequencyCombination
      rcases delta0 with delta0 | delta0 <;>
        simp [Basis26.Source.clearedK4Atom,
          Basis26.Source.fourthDeltaOneCleanRow,
          Basis26.Source.privatePLiveIndex, cleanKPQ_P0Index,
          cleanKPQ_P0ppIndex, cleanKPQ_P1Index]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
