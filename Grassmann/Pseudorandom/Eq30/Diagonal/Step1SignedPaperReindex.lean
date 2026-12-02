import Grassmann.Pseudorandom.Eq30.Diagonal.Step1PartialFourierCovariance
import Grassmann.Pseudorandom.Eq30.Diagonal.SignedBatch

/-!
# Step 1 of §5.5 in paper coordinates

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The Step-1 shear of §5.5 (which absorbs
variables into the `y`, `z`, `p` and `q` pivots) is defined on the basis-(26) coordinates split
into *static* and *live* (`K_s`) coordinates. It is conjugated through the identification
`paperSplit` of the paper coordinates with this split to a linear equivalence of the paper
coordinates (`step1PaperCoordinateEquiv`) and applied to all four paper rows `M₁, …, M₄` at once
(`step1PaperRows`). It fixes the live coefficient maps of the rows. The main result,
`avg_step1CleanFixedStaticCoefficientDiagonal_eq_signedBatchDiagonal`, identifies the static
average of the Step-1 clean diagonal (clean: with the `σ(·)` terms removed) with the signed batch
diagonal `signedBatchDiagonal` of the transformed rows.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The Step-1 coefficient equivalence on the static/live coordinates, conjugated by `paperSplit`
to a linear equivalence of `Fin data.paperDimension → F2`. -/
noncomputable def Basis26.NormalForm.step1PaperCoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin data.paperDimension → F2) ≃ₗ[F2]
      (Fin data.paperDimension → F2) :=
  let splitEquiv :=
    LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm
  splitEquiv.trans
    (data.step1SemanticCoefficientEquivFun.trans splitEquiv.symm)

/-- The four rows with `step1PaperCoordinateEquiv` applied to the codomain of each. -/
noncomputable def MainTheorem.Eq30.step1PaperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension) :=
  fun s => FullRowRankMap.codomainLinEquivAction
    data.step1PaperCoordinateEquiv (rows s)

/-- Conjugating Step 1 through `paperSplit` acts on a paper assignment by
applying the semantic Step-1 action before reassembling the paper tuple. -/
theorem Basis26.NormalForm.step1PaperCoordinateAction_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (assignment : HVertex (data.source.simultaneousSplitIndex A) V) :
    tupleLinearMapAction data.step1PaperCoordinateEquiv.toLinearMap
        (fun coordinate => assignment (data.paperSplit coordinate)) =
      fun coordinate =>
        tupleLinearMapAction
          data.step1SemanticCoefficientEquivFun.toLinearMap assignment
          (data.paperSplit coordinate) := by
  let splitEquiv :=
    LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm
  have htoPaper
      (x : HVertex (data.source.simultaneousSplitIndex A) V) :
      tupleLinearMapAction splitEquiv.toLinearMap x =
        fun coordinate => x (data.paperSplit coordinate) := by
    have h := tupleLinearMapAction_funCongrLeft_eq_arrowCongr
      data.paperSplit.symm x
    change tupleLinearMapAction splitEquiv.toLinearMap x =
      (fun coordinate => x (data.paperSplit coordinate)) at h
    exact h
  have htoSplit :
      tupleLinearMapAction splitEquiv.symm.toLinearMap
          (fun coordinate => assignment (data.paperSplit coordinate)) =
        assignment := by
    have hsplitSymm :
        splitEquiv.symm =
          LinearEquiv.funCongrLeft F2 F2 data.paperSplit := by
      ext coefficient coordinate
      rfl
    rw [hsplitSymm]
    have h := tupleLinearMapAction_funCongrLeft_eq_arrowCongr
      data.paperSplit
        (fun coordinate => assignment (data.paperSplit coordinate))
    rw [h]
    funext coordinate
    simp
  change tupleLinearMapAction
      (splitEquiv.symm.toLinearMap.comp
        (data.step1SemanticCoefficientEquivFun.toLinearMap.comp
          splitEquiv.toLinearMap))
      (fun coordinate => assignment (data.paperSplit coordinate)) = _
  rw [← tupleLinearMapAction_comp splitEquiv.symm.toLinearMap,
    ← tupleLinearMapAction_comp
      data.step1SemanticCoefficientEquivFun.toLinearMap,
    htoSplit, htoPaper]

/-- The Step-1 paper-coordinate equivalence fixes every live coefficient. -/
theorem Basis26.NormalForm.step1PaperCoordinateEquiv_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : Fin data.paperDimension → F2)
    (live : data.source.simultaneousLiveIndex) :
    data.step1PaperCoordinateEquiv coefficient
        (data.paperSplit.symm (Sum.inr live)) =
      coefficient (data.paperSplit.symm (Sum.inr live)) := by
  let splitEquiv :=
    LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm
  have hsplitSymm :
      splitEquiv.symm =
        LinearEquiv.funCongrLeft F2 F2 data.paperSplit := by
    ext value coordinate
    rfl
  change splitEquiv.symm
      (data.step1SemanticCoefficientEquivFun (splitEquiv coefficient))
        (data.paperSplit.symm (Sum.inr live)) = _
  rw [hsplitSymm]
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    data.paperSplit.apply_symm_apply]
  rw [data.step1SemanticCoefficientEquivFun_live]
  simp [splitEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Transporting four paper rows through Step 1 leaves all four live
coefficient maps unchanged. -/
theorem MainTheorem.Eq30.paperLiveMap_step1PaperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) :
    data.paperLiveMap (MainTheorem.Eq30.step1PaperRows data rows s) =
      data.paperLiveMap (rows s) := by
  apply LinearMap.ext
  intro source
  funext live
  unfold Basis26.NormalForm.paperLiveMap MainTheorem.Eq30.step1PaperRows
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    FullRowRankMap.coe_codomainLinEquivAction]
  exact data.step1PaperCoordinateEquiv_live
    (((rows s :
        FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) source) live

/-- A paper row transformed by Step 1 and evaluated on the split assignment equals the
corresponding semantic row factor evaluated after the Step-1 assignment action. -/
theorem MainTheorem.Eq30.paperSplitRowFactor_step1PaperRows_eq_semanticAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ) (s : Fin 4)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    MainTheorem.Eq30.paperSplitRowFactor data F
        (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal))
        s static live =
      MainTheorem.Eq30.paperSemanticRowFactor data hnormal F s
        (tupleLinearMapAction
          data.step1SemanticCoefficientEquivFun.toLinearMap
          (Sum.elim static live)) := by
  unfold MainTheorem.Eq30.paperSplitRowFactor
    MainTheorem.Eq30.paperSemanticRowFactor
    CommonAmbient.Factor.commonAmbientFactor
    MainTheorem.Eq30.step1PaperRows
  rw [FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction]
  rw [data.step1PaperCoordinateAction_eq]
  unfold MainTheorem.Eq30.paperSplitRowFactor
    CommonAmbient.Factor.commonAmbientFactor
  apply congrArg (theorem213ZoomLevelTable F idx)
  apply congrArg (tupleLinearMapAction
    ((data.paperRows hnormal s :
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)))
  funext coordinate
  generalize hcoordinate : data.paperSplit coordinate = split
  rcases split with staticCoordinate | liveCoordinate <;> rfl

/-- Let `B` be orthogonal, `F` basis invariant, and `rows` four rows with the same row spaces as
`data.paperRows hnormal` and presented by the basis-(26) row maps (`hfirst`–`hfourth`). Then the
static average of the Step-1 clean diagonal `step1CleanFixedStaticCoefficientDiagonal` equals the
signed batch diagonal `signedBatchDiagonal` of the transformed rows `step1PaperRows data rows`.
The proof removes Step 1 from the diagonal, passes to the common-ambient correlation, which is
invariant under the codomain equivalence, and applies
`paperStaticLiveCorrelation_eq_signedBatchDiagonal`. -/
theorem MainTheorem.Eq30.avg_step1CleanFixedStaticCoefficientDiagonal_eq_signedBatchDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hfourth : data.paperLiveMap (rows 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal)) :
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.step1CleanFixedStaticCoefficientDiagonal
        data hnormal B F static) =
      MainTheorem.Eq30.signedBatchDiagonal data hnormal B F
        (MainTheorem.Eq30.step1PaperRows data rows) := by
  classical
  have hfixed (static :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static := by
    calc
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F (data.paperRows hnormal) static :=
        (MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
          data hnormal B hB F static).symm
      _ = MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static := by
        unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
        apply congrArg Probability.avg
        funext live
        apply Finset.prod_congr rfl
        intro s _
        unfold MainTheorem.Eq30.paperSplitRowFactor
        exact MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq
          hBasis idx (data.paperRows hnormal) rows s (hrows s)
          (fun coordinate =>
            Sum.elim static live (data.paperSplit coordinate))
  have hfirstStep :
      data.paperLiveMap (MainTheorem.Eq30.step1PaperRows data rows 0) =
        (Basis26.FirstRow.k1Map data).comp
          (Basis26.FirstRow.sourceMap data) :=
    (MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 0).trans hfirst
  have hsecondStep :
      data.paperLiveMap (MainTheorem.Eq30.step1PaperRows data rows 1) =
        (Basis26.SecondRow.k2Map data).comp
          (Basis26.SecondRow.sourceMap data hnormal) :=
    (MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 1).trans hsecond
  have hthirdStep :
      data.paperLiveMap (MainTheorem.Eq30.step1PaperRows data rows 2) =
        (Basis26.ThirdRow.k3Map data).comp
          (Basis26.ThirdRow.sourceMap data hnormal) :=
    (MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 2).trans hthird
  have hfourthStep :
      data.paperLiveMap (MainTheorem.Eq30.step1PaperRows data rows 3) =
        (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
          (data.fourthCoefficientSourceMap hnormal) :=
    (MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 3).trans hfourth
  calc
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.step1CleanFixedStaticCoefficientDiagonal
        data hnormal B F static) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static) :=
      MainTheorem.Eq30.avg_step1CleanFixedStaticCoefficientDiagonal_eq_clean
        data hnormal B F
    _ = Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static) := by
      apply congrArg Probability.avg
      funext static
      exact hfixed static
    _ = MainTheorem.Eq30.paperStaticLiveCorrelation data F rows := rfl
    _ = MainTheorem.Boundary.commonAmbientCorrelation F idx rows :=
      (MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
        data F rows).symm
    _ = MainTheorem.Boundary.commonAmbientCorrelation F idx
        (MainTheorem.Eq30.step1PaperRows data rows) :=
      MainTheorem.Eq30.commonAmbientCorrelation_eq_codomainLinEquivAction
        F idx rows data.step1PaperCoordinateEquiv
    _ = MainTheorem.Eq30.paperStaticLiveCorrelation data F
        (MainTheorem.Eq30.step1PaperRows data rows) :=
      MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
        data F (MainTheorem.Eq30.step1PaperRows data rows)
    _ = MainTheorem.Eq30.signedBatchDiagonal data hnormal B F
        (MainTheorem.Eq30.step1PaperRows data rows) :=
      MainTheorem.Eq30.paperStaticLiveCorrelation_eq_signedBatchDiagonal
        data hnormal B hB F (MainTheorem.Eq30.step1PaperRows data rows)
          hfirstStep hsecondStep hthirdStep hfourthStep

end Grassmann.Pseudorandom
