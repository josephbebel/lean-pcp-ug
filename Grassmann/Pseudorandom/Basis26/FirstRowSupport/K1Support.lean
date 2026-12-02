import Grassmann.Pseudorandom.Basis26.FirstRow.Range
import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA7
import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.Basis26.FirstRow.Routing
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PureLeftShear
import Grassmann.Pseudorandom.Basis26.FirstRow.YCoordinates

/-!
# First-row live support in `K₁`

One inclusion of the first-row law of equation (26) of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §7: the live coordinates of
every vector of M₁'s rowspace (in the generated ambient) lie in the range of the cleared
coefficient map `eq29ClearedK1Map` of the block `K₁ = (p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆})`
of the §7 split of (26), i.e. are supported on its seven target blocks
(`Basis26.Source.basis26FirstRowLiveMap_range_le`). The live coordinates are the variables of
the blocks `K_s`; "matched P-head" atoms are coordinate vectors of the matched `p` pivots.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The simultaneous A₇ location of a matched-`p` head atom is the original-basis embedding of
its P-copy coordinate. -/
theorem Basis26.Source.a7PHeadTarget_eq_simultaneousOriginalPIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7PHeadIndex source.finePartition) :
    Sum.inl (Sum.inl
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j)) =
      source.simultaneousOriginalPIndex A
        (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j) := by
  rcases j with delta0 | nonDelta <;> rfl

/-- Every atom of the matched-`p` head vanishes on the live coordinates outside the `K₁`
targets, after the simultaneous static/live routing. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pHead_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (c : source.simultaneousLiveIndex)
    (hc : ∀ k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count,
      eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k ≠ c) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition j))) a)
        (Sum.inr c) = 0 := by
  rw [source.a7PHeadTarget_eq_simultaneousOriginalPIndex A]
  rcases source.simultaneousStaticLiveEquiv_apply_p_source_case A
      (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j) with
    ⟨stat, hstatic⟩ | ⟨k, hk⟩
  · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
      Finsupp.domLCongr_single, hstatic]
    simp
  · rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
      Finsupp.domLCongr_single, hk]
    simp [hc k]

/-- An arbitrary matched-P coordinate vector has no live support outside the `K₁` targets.
Its P coordinates are private live heads, which are exactly `K₁` targets, and static tails,
which vanish on every live coordinate. -/
theorem Basis26.Source.a7PFullCoordinateMap_live_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (c : source.simultaneousLiveIndex)
    (hc : ∀ k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count,
      eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k ≠ c) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PFullCoordinateMap source.finePartition p)))
        (Sum.inr c) = 0 := by
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  generalize
    source.sharedA2.a7PHeadCoordinateEquiv source.finePartition p = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add j a head hj ha ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single j a) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition j) a by
        simp]
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Finsupp.single
                    (source.sharedA2.a7PHeadTargetIndex
                      source.finePartition j) a)))
              (Sum.inr c) = 0 := by
        rw [Finsupp.embDomain_single]
        change
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.single (Sum.inl (Sum.inl
                  (source.sharedA2.a7PHeadTargetIndex
                    source.finePartition j))) a))
              (Sum.inr c) = 0
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
          Finsupp.embDomain_single]
        exact source.simultaneousStaticLiveCoordinateEquiv_single_pHead_live
          A j a c hc
      simp only [Finsupp.add_apply]
      rw [hatom, ih, zero_add]

/-- The map sending the four Lemma A.2 Y copies `Y1, Y2, Y5, Y6` to the corresponding Y blocks
of the `K₁` source index `Eq29.ClearedK1Index`. -/
def Basis26.Source.a2YK1Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6) →
      Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count
  | Sum.inl (Sum.inl (Sum.inl y1)) => eq29ClearedK1_Y1 y1
  | Sum.inl (Sum.inl (Sum.inr y2)) => eq29ClearedK1_Y2 y2
  | Sum.inl (Sum.inr y5) => eq29ClearedK1_Y5 y5
  | Sum.inr y6 => eq29ClearedK1_Y6 y6

/-- Every atom in the four Lemma A.2 Y copies of the original `y` axis vanishes on the live
coordinates outside the `K₁` targets, after the simultaneous static/live routing. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_yTarget_live
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) (a : F2)
    (c : source.simultaneousLiveIndex)
    (hc : ∀ k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count,
      eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k ≠ c) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j))) a)
        (Sum.inr c) = 0 := by
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j))) =
        Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.a2YK1Index j)) := by
    rcases j with ((y1 | y2) | y5) | y6 <;> rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp [hc (source.a2YK1Index j)]

/-- TR18-006 §7, equation (26), one inclusion of the first-row law: the range of the live
first-row map `basis26FirstRowLiveMap` (live coordinates of M₁'s rowspace) is contained in the
range of `K₁`. -/
theorem Basis26.Source.basis26FirstRowLiveMap_range_le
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
    (source : Basis26.Source A hPairDis) :
    LinearMap.range
        (source.basis26FirstRowLiveMap A hnormal hUsup) ≤
      LinearMap.range
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) := by
  rintro y ⟨x, rfl⟩
  rw [mem_range_eq29ClearedK1Map_iff]
  intro c hc
  change
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (Sum.inr c) = 0
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis
              A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.firstRowSpace_le_span_firstRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨j, hj, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases j with (j | firstKernel) | fourwiseKernel
    · rcases j with a | ((v | ((p | u) | (q | w))) | (y | z))
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inl v)) = Basis26.FullVIndex A U v by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v]
        exact source.simultaneousStaticLiveCoordinateEquiv_single_v_live A v 1 c
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl p)))) =
            Basis26.FullPIndex A U p by rfl]
        rw [show Finsupp.single (Basis26.FullPIndex A U p) 1 =
            Basis26.fullPAxisMap A U (Finsupp.single p 1) by
          ext j
          simp [Basis26.fullPAxisMap]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pAxis,
          Finsupp.embDomain_add, map_add, map_add, Finsupp.add_apply,
          Basis26.Source.a7PureLeftFullCoordinateMap_live_eq_zero
            A hnormal hUsup source _ c,
          add_zero]
        rw [FinePartition.SevenBlockData.a7PFullCoordinateMap]
        simp only [LinearMap.comp_apply]
        generalize
          source.sharedA2.a7PHeadCoordinateEquiv source.finePartition
              (Finsupp.single p 1) = head
        induction head using Finsupp.induction with
        | zero => simp
        | single_add j a head hj ha ih =>
          simp only [map_add, Finsupp.embDomain_add]
          rw [show
            (Finsupp.lmapDomain F2 F2
                (source.sharedA2.a7PHeadTargetIndex source.finePartition))
                (Finsupp.single j a) =
              Finsupp.single
                (source.sharedA2.a7PHeadTargetIndex source.finePartition j) a by
            simp]
          have hatom :
              source.simultaneousStaticLiveCoordinateEquiv A
                  (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                    source.finePartition
                    (Finsupp.embDomain
                      (Function.Embedding.inl.trans Function.Embedding.inl)
                      (Finsupp.single
                        (source.sharedA2.a7PHeadTargetIndex
                          source.finePartition j) a)))
                  (Sum.inr c) = 0 := by
            rw [Finsupp.embDomain_single]
            change
              source.simultaneousStaticLiveCoordinateEquiv A
                  (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                    source.finePartition
                    (Finsupp.single (Sum.inl (Sum.inl
                      (source.sharedA2.a7PHeadTargetIndex
                        source.finePartition j))) a))
                  (Sum.inr c) = 0
            rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
              extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
              FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
              Finsupp.embDomain_single]
            exact source.simultaneousStaticLiveCoordinateEquiv_single_pHead_live
              A j a c hc
          simp only [Finsupp.add_apply]
          rw [hatom, ih, zero_add]
      · exact source.fullBasis26_single_pureLeft_live
          A hnormal hUsup u 1 c
      · exact False.elim hj
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inr (Sum.inl y)) = Basis26.FullYIndex A U y by rfl]
        rw [show Finsupp.single (Basis26.FullYIndex A U y) 1 =
            Basis26.fullYAxisMap A U (Finsupp.single y 1) by
          ext j
          simp [Basis26.fullYAxisMap]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.Step1.step1AmbientShear_apply_yAxis,
          LinearEquiv.trans_apply, LinearEquiv.trans_apply]
        let pCorrection : NormalForm.BlockCount.CoreP A :=
          FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              (Basis26.fullYAxisMap A U (Finsupp.single y 1)))
        have hshearY :
            FinePartition.Step1.step1YAmbientShear A U
                (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                  source.finePartition)
                (Basis26.fullYAxisMap A U (Finsupp.single y 1)) =
              Basis26.fullYAxisMap A U (Finsupp.single y 1) +
                Basis26.fullPAxisMap A U pCorrection := by
          change
            Basis26.fullYAxisMap A U (Finsupp.single y 1) +
                FinePartition.Step1.corePAxisMap A U pCorrection =
              Basis26.fullYAxisMap A U (Finsupp.single y 1) +
                Basis26.fullPAxisMap A U pCorrection
          rfl
        have hshear :
            FinePartition.Step1.step1ZAmbientShear A U
                (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
                  source.finePartition)
                (FinePartition.Step1.step1YAmbientShear A U
                  (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                    source.finePartition)
                  (Basis26.fullYAxisMap A U (Finsupp.single y 1))) =
              Basis26.fullYAxisMap A U (Finsupp.single y 1) +
                Basis26.fullPAxisMap A U pCorrection := by
          rw [hshearY, map_add,
            FinePartition.Step1.step1ZAmbientShear_apply_yAxis,
            FinePartition.Step1.step1ZAmbientShear_apply_pAxis]
        rw [hshear]
        simp only [map_add, Finsupp.embDomain_add, Finsupp.add_apply]
        have hpCorrection_live :
            source.simultaneousStaticLiveCoordinateEquiv A
                (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                  source.finePartition
                  (Finsupp.embDomain
                    (Function.Embedding.inl.trans Function.Embedding.inl)
                    (source.sharedA2.postStep1Basis26CoordinateEquiv
                      A hnormal hUsup source.finePartition
                      (Basis26.fullPAxisMap A U pCorrection))))
                (Sum.inr c) = 0 := by
          rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis]
          exact source.a7PFullCoordinateMap_live_eq_zero A pCorrection c hc
        rw [hpCorrection_live, add_zero]
        rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply, Basis26.ambientShear_apply_yAxis,
          FinePartition.SevenBlockData.fullA7CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis,
          FinePartition.SevenBlockData.a2YCoordinateMap_eq]
        simp only [LinearMap.comp_apply]
        generalize
          (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr
              (Finsupp.single y 1) = head
        induction head using Finsupp.induction with
        | zero => simp
        | single_add j a head hj ha ih =>
          simp only [map_add, Finsupp.mapDomain_add, Finsupp.embDomain_add]
          rw [show
            (Finsupp.lmapDomain F2 F2 source.sharedA2.a2YTargetIndex)
                (Finsupp.single j a) =
              Finsupp.single (source.sharedA2.a2YTargetIndex j) a by
            simp]
          rw [Finsupp.mapDomain_single,
            FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_yTarget]
          have hatom :
              source.simultaneousStaticLiveCoordinateEquiv A
                  (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                    source.finePartition
                    (Finsupp.embDomain
                      (Function.Embedding.inl.trans Function.Embedding.inl)
                      (Finsupp.single
                        (source.sharedA2.a7YTargetIndex source.finePartition j) a)))
                  (Sum.inr c) = 0 := by
            rw [Finsupp.embDomain_single]
            change
              source.simultaneousStaticLiveCoordinateEquiv A
                  (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                    source.finePartition
                    (Finsupp.single (Sum.inl (Sum.inl
                      (source.sharedA2.a7YTargetIndex
                        source.finePartition j))) a))
                  (Sum.inr c) = 0
            rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
              extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
              FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_yTarget,
              Finsupp.embDomain_single]
            exact source.simultaneousStaticLiveCoordinateEquiv_single_yTarget_live
              A j a c hc
          simp only [Finsupp.add_apply]
          rw [hatom, ih, zero_add]
      · exact False.elim hj
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.simultaneousStaticLiveCoordinateEquiv_single_firstKernel_live
        A firstKernel 1 c
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.simultaneousStaticLiveCoordinateEquiv_single_fourwiseKernel_live
        A fourwiseKernel 1 c
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
