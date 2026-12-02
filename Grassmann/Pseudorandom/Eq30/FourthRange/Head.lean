import Grassmann.Pseudorandom.Eq30.FourthRange.Atoms

/-!
# Lemma A.2 atoms of the first six blocks at the `Z0` pivots

The first six Lemma A.2 blocks are the families `A₁ … A₆` of basis (19), as opposed to the
seventh, `A₇ = {z_k : k ∈ Ψ₇}`, which §5.5 Step 2 splits into `A₇a` and `A₇b`. The `Z0` pivots
are the live coordinates `z_{Ψ₇a}` of `A₇a`, and the fourth-row live map reads the live
coordinates of a form-(18) coefficient vector of `rowspan(M₄)`. Every Lemma A.2 coefficient lift
from the first six blocks has zero value at every `Z0` pivot of the fourth-row live map
(`Basis26.Source.fourthCoefficientLiveMap_head_apply_a7RangeZ`). The lifts include the A₁₁
correction (from the Step 3 change of coordinates), the `σ(·)` coordinates and the core `P`/`Q`
corrections of §5.5 Step 1 (which absorbs `(v, p, u)` into the `y` pivots and `(v, q, w)` into the
`z` pivots); the file first shows that the two Step 1 corrections have no A₇ range coordinate. The
notation is that of basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The Step 1 core-`P` correction `step1YCorrectionCoordinates` of a Lemma A.2 lift has zero A₇
range coordinates. -/
theorem Basis26.FourthRow.step1YCorrectionCoordinates_apply_a7Range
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
    (j : S.a2Index)
    (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.step1YCorrectionCoordinates A S H hnormal hUsup j
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  unfold Basis26.FourthRow.step1YCorrectionCoordinates
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_a7Range]
  change
    (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (Basis26.fullPAxisMap A U _))
        (Sum.inr (Sum.inl (Sum.inl range))) = 0
  rw [S.postStep1Basis26CoordinateEquiv_apply_pAxis A hnormal hUsup]
  unfold FinePartition.SevenBlockData.a7PFullCoordinateMap
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pHead, hpHead⟩
  rcases pHead with deltaZero | nonDelta
  · exact Sum.inr_ne_inl (Sum.inr_injective hpHead)
  · simp [FinePartition.SevenBlockData.a7PHeadTargetIndex] at hpHead

/-- The Step 1 core-`Q` correction `step1ZCorrectionCoordinates` of a Lemma A.2 lift has zero A₇
range coordinates; the `Q` analogue of
`Basis26.FourthRow.step1YCorrectionCoordinates_apply_a7Range`. -/
theorem Basis26.FourthRow.step1ZCorrectionCoordinates_apply_a7Range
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
    (j : S.a2Index)
    (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.step1ZCorrectionCoordinates A S H hnormal hUsup j
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  unfold Basis26.FourthRow.step1ZCorrectionCoordinates
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullQAxisMap A U _))
      (Sum.inr (Sum.inl (Sum.inl range))) = 0
  rw [S.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup]
  unfold FinePartition.SevenBlockData.a7QFullCoordinateMap
  simp only [LinearMap.comp_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qHead, hqHead⟩
  rcases qHead with deltaZero | nonDelta <;>
    simp [FinePartition.SevenBlockData.a7QHeadTargetIndex,
      FinePartition.SevenBlockData.a7QNonDeltaRestIndex] at hqHead

/-- Every Lemma A.2 coefficient lift from the first six blocks `A₁ … A₆` has zero live-map value
at every `Z0` pivot. -/
theorem Basis26.Source.fourthCoefficientLiveMap_head_apply_a7RangeZ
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
    (head : Basis26.FourthRow.HeadIndex source.sharedA2)
    (range : Fin source.a7Rank) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (source.sharedA2.a2CoefficientLift source.finePartition
          (Basis26.FourthRow.headA2Index A source.sharedA2 head))
        (Sum.inr (cleanKPQ_Z0Index range)) = 0 := by
  rw [source.fourthCoefficientLiveMap_apply_a7RangeZ A hnormal hUsup]
  let target :
      source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition :=
    Sum.inr (Sum.inl (Sum.inl range))
  have hcorrection :
      Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup
          (Basis26.FourthRow.headA2Index A source.sharedA2 head)
          target = 0 := by
    have hnilpotent := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (source.sharedA2.a2CoefficientLift source.finePartition
        (Basis26.FourthRow.headA2Index A source.sharedA2 head))
      (Sum.inr (cleanKPQ_Z0Index range))
    unfold Basis26.Source.a7LiveCoordinate at hnilpotent
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head)))
        (Sum.inr (Sum.inr (cleanKPQ_Z0Index range))) = 0 at hnilpotent
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_a7RangeZ] at hnilpotent
    exact hnilpotent
  have hstep1PCorrection :
      Basis26.FourthRow.step1PCorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup
          (Basis26.FourthRow.headA2Index A source.sharedA2 head)
          target = 0 :=
    Basis26.FourthRow.step1PCorrectionCoordinates_apply_eq_zero
      A hnormal hUsup source.sharedA2 source.finePartition _ target
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex, target])
  have hstep1Correction :
      Basis26.FourthRow.step1YCorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup
          (Basis26.FourthRow.headA2Index A source.sharedA2 head)
          target = 0 := by
    exact Basis26.FourthRow.step1YCorrectionCoordinates_apply_a7Range
      A hnormal hUsup source.sharedA2 source.finePartition _ range
  have hstep1ZCorrection :
      Basis26.FourthRow.step1ZCorrectionCoordinates A source.sharedA2
          source.finePartition hnormal hUsup
          (Basis26.FourthRow.headA2Index A source.sharedA2 head)
          target = 0 := by
    exact Basis26.FourthRow.step1ZCorrectionCoordinates_apply_a7Range
      A hnormal hUsup source.sharedA2 source.finePartition _ range
  have hclean :
      (Finsupp.mapDomain
        (fun c =>
          (Sum.inl (Sum.inl (Sum.inr c)) :
            source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition))
        (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head))
        target = 0 := by
    dsimp only [target]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    cases hj
  let rawTarget :
      source.sharedA2.fullA7CoefficientIndex source.finePartition :=
    Sum.inr (Sum.inl (Sum.inl range))
  change
    (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
      source.finePartition
      (source.sharedA2.a2CoefficientLift source.finePartition
        (Basis26.FourthRow.headA2Index A source.sharedA2 head))) rawTarget = 0
  calc
    _ = source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition
            (source.sharedA2.a2CoefficientLift source.finePartition
              (Basis26.FourthRow.headA2Index A source.sharedA2 head)))
          target := by
      exact
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a7Range
          source.finePartition _ range).symm
    _ = ((Basis26.FourthRow.a2SigmaCoordinates A source.sharedA2
              source.finePartition
              (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
            Basis26.FourthRow.a2SigmaYTailCoordinates A source.sharedA2
              source.finePartition hnormal hUsup
              (Basis26.FourthRow.headA2Index A source.sharedA2 head)) +
          Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
          Basis26.FourthRow.step1PCorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
          Basis26.FourthRow.step1YCorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
          Basis26.FourthRow.step1ZCorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) +
          Finsupp.mapDomain
            (fun c =>
              (Sum.inl (Sum.inl (Sum.inr c)) :
                source.sharedA2.fullA7SimultaneousCoefficientIndex
                  source.finePartition))
            (Basis26.FourthRow.cleanHeadRow A source.sharedA2 head))
          target := by
      exact congrArg (fun coordinates => coordinates target)
        (Basis26.FourthRow.fullBasisCoordinates_a2Head A source.sharedA2
          source.finePartition hnormal hUsup head)
    _ = 0 := by
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Basis26.FourthRow.a2SigmaCoordinates_apply_a7Range,
        Basis26.FourthRow.a2SigmaYTailCoordinates_apply_a7Range
          A hnormal hUsup,
        hcorrection, hstep1PCorrection, hstep1Correction, hstep1ZCorrection,
        hclean]
      simp

end Grassmann.Pseudorandom
