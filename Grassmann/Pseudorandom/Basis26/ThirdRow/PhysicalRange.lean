import Grassmann.Pseudorandom.Basis26.ThirdRow.AxisRange
import Grassmann.Pseudorandom.Basis26.ThirdRow.MatchedRange
import Grassmann.Pseudorandom.Basis26.ThirdRow.PhysicalCoordinates
import Grassmann.Pseudorandom.Basis26.SecondRow.PureRightLive

/-!
# The third-row range: forward inclusion

The third-row family of Section 5.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), `rowspan(M₃) = Span(a, p₁+q₁, …, pₙ+qₙ, u, w)` in
form (18), spans the row space of `M₃` after the two Section 5.1 quotients. Its `a` and
mixed-diagonal (`pᵢ + qᵢ`) generators have live coordinates (those of `K₃` in §7) in the range
of the `K₃` map, and its pure-left (`u`) and pure-right (`w`) generators are static, i.e. have no
live coordinates. Hence the live coordinates of the row space of `M₃` lie in the range of the
third-row map (`Basis26.Source.thirdPhysicalLiveMap_range_le`), one inclusion of the
equation-(26) range.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open Grassmann.Pseudorandom.NormalForm.Assembly Boolean

/-- One inclusion of the third-row range of equation (26): the range of the live-coordinate map
of the row space of `M₃` is contained in the range of the third-row map `thirdRowMap`. -/
theorem Basis26.Source.thirdPhysicalLiveMap_range_le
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
    LinearMap.range (source.thirdPhysicalLiveMap A hnormal hUsup) ≤
      LinearMap.range (source.thirdRowMap A) := by
  classical
  rw [source.thirdPhysicalLiveMap_eq_quotientMap A hnormal hUsup]
  rw [LinearMap.range_comp_of_range_eq_top
    (source.thirdQuotientLiveMap A hnormal hUsup)
    (LinearMap.range_eq_top_of_surjective (Basis26.toTripleQuotient A 2)
      (Basis26.toTripleQuotient_surjective A 2))]
  let family :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
        Basis26.TripleQuotientRowSpace A 2 :=
    fun j => ⟨NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j,
      by
        change NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j ∈
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
        rw [← NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
          A hUsup]
        exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hspan : Submodule.span F2 (Set.range family) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
      (fun j => by
        rw [← NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
          A hUsup]
        exact Submodule.subset_span ⟨j, rfl⟩)).2
      (NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
        A hUsup)
  intro y
  rintro ⟨x, rfl⟩
  have hx : x ∈ Submodule.span F2 (Set.range family) := by
    rw [hspan]
    trivial
  have hle : Submodule.span F2 (Set.range family) ≤
      (LinearMap.range (source.thirdRowMap A)).comap
        (source.thirdQuotientLiveMap A hnormal hUsup) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, rfl⟩
    change source.thirdQuotientLiveMap A hnormal hUsup (family j) ∈
      LinearMap.range (source.thirdRowMap A)
    rcases j with a | (mixed | (pureLeft | pureRight))
    · have hrepr :
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
              (family (Sum.inl a)).1 =
            Finsupp.single (Basis26.FullAIndex A U a) 1 := by
        rw [show (family (Sum.inl a)).1 =
            NormalForm.firstThreeBasis A hnormal hPairDis hUsup
              (Basis26.FullAIndex A U a) by
          rw [NormalForm.firstThreeBasis_apply]
          rfl]
        exact (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self _
      have ha := source.aAxisLive_mem_thirdRowMap_range A hnormal hUsup
        (Finsupp.single a 1)
      convert ha using 1
      funext live
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
              (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                source.finePartition
                ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
                  (family (Sum.inl a)).1))))
          (Sum.inr live) = _
      rw [hrepr]
      rw [show Basis26.fullAAxisMap A U (Finsupp.single a 1) =
          Finsupp.single (Basis26.FullAIndex A U a) 1 by
        simp [Basis26.fullAAxisMap]]
    · have hrepr :
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
              (family (Sum.inr (Sum.inl mixed))).1 =
            Finsupp.single
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mixed) 1 +
              Finsupp.single
                (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mixed) 1 := by
        change (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (generatedFactorFirstThreeForm18ThirdRowFamily A U
              (Sum.inr (Sum.inl mixed))) = _
        rw [
          generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
          ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup,
          ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup,
          map_add]
        rw [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self,
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
      have hm := source.mixedDiagonalLive_mem_thirdRowMap_range A hnormal hUsup
        (Finsupp.single mixed 1)
      convert hm using 1
      funext live
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
              (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                source.finePartition
                ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
                  (family (Sum.inr (Sum.inl mixed))).1))))
          (Sum.inr live) = _
      rw [hrepr]
      rw [show Basis26.fullPAxisMap A U (Finsupp.single mixed 1) =
            Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mixed) 1 by
        simp [Basis26.fullPAxisMap, Basis26.FullPIndex,
          NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def],
        show Basis26.fullQAxisMap A U (Finsupp.single mixed 1) =
            Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mixed) 1 by
          simp [Basis26.fullQAxisMap, Basis26.FullQIndex]]
    · have hrepr :
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
              (family (Sum.inr (Sum.inr (Sum.inl pureLeft)))).1 =
            Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
                A U pureLeft) 1 := by
        change (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (generatedFactorFirstThreeForm18ThirdRowFamily A U
              (Sum.inr (Sum.inr (Sum.inl pureLeft)))) = _
        rw [
          generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable,
          ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
        exact (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self _
      have hzeroMap : source.thirdQuotientLiveMap A hnormal hUsup
          (family (Sum.inr (Sum.inr (Sum.inl pureLeft)))) = 0 := by
        funext live
        change source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
                (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                  source.finePartition
                  ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
                    (family (Sum.inr (Sum.inr (Sum.inl pureLeft)))).1))))
            (Sum.inr live) = 0
        rw [hrepr]
        rw [show Finsupp.single
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
              A U pureLeft) 1 =
            FinePartition.A11.AmbientShear.pureLeftAxisMap A U
              (Finsupp.single pureLeft 1) by
          simp [FinePartition.A11.AmbientShear.pureLeftAxisMap,
            FinePartition.FourthRowRank.pureLeftVariableIncl,
            NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
          FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
          FinePartition.A11.AmbientShear.pureLeftAxisMap,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply]
        have hzero := source.a7LiveCoordinate_ambientShear_pureLeft_eq_zero
          A hnormal hUsup (Finsupp.single pureLeft 1) live
        rw [Basis26.Source.a7LiveCoordinate] at hzero
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Finsupp.lmapDomain_apply] at hzero
        rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hzero
        simpa [Finsupp.lapply_apply, FinePartition.FourthRowRank.pureLeftVariableIncl] using hzero
      rw [hzeroMap]
      exact Submodule.zero_mem _
    · have hrepr :
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
              (family (Sum.inr (Sum.inr (Sum.inr pureRight)))).1 =
            Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
                A U pureRight) 1 := by
        change (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (generatedFactorFirstThreeForm18ThirdRowFamily A U
              (Sum.inr (Sum.inr (Sum.inr pureRight)))) = _
        rw [
          generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable,
          ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
        exact (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self _
      have hzeroMap : source.thirdQuotientLiveMap A hnormal hUsup
          (family (Sum.inr (Sum.inr (Sum.inr pureRight)))) = 0 := by
        funext live
        change source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
                (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                  source.finePartition
                  ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
                    (family (Sum.inr (Sum.inr (Sum.inr pureRight)))).1))))
            (Sum.inr live) = 0
        rw [hrepr]
        rw [show Finsupp.single
            (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
              A U pureRight) 1 =
            Basis26.fullPureRightAxisMap A U (Finsupp.single pureRight 1) by
          ext index
          simp [Basis26.fullPureRightAxisMap]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.Step1.step1AmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
          FinePartition.Step1.step1YAmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureRightAxis,
          FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply, Basis26.ambientShear_apply_pureRightAxis,
          FinePartition.SevenBlockData.fullA7CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pureRightAxis,
          Finsupp.mapDomain_single,
          FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
          Finsupp.mapDomain_single]
        change source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.single
              (Sum.inl (Sum.inl
                (source.sharedA2.pureRightSimultaneousIndex
                  source.finePartition pureRight))) 1)
            (Sum.inr live) = 0
        rw [show Sum.inl (Sum.inl
            (source.sharedA2.pureRightSimultaneousIndex
              source.finePartition pureRight)) =
            source.simultaneousOriginalQIndex A (Sum.inr pureRight) by
          rfl]
        exact source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_live
          A pureRight 1 live
      rw [hzeroMap]
      exact Submodule.zero_mem _
  exact hle hx

end Grassmann.Pseudorandom
