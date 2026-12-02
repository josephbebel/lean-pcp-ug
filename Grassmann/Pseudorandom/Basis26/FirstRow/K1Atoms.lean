import Grassmann.Pseudorandom.Basis26.FirstRowSupport.K1Support
import Grassmann.Pseudorandom.Basis26.KernelBlockExtension

/-!
# The `Y`-type `K₁` basis vectors lie in the row space of `M₁`

The live `K₁` coordinates of the basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion*, ECCC TR18-006, equation (26) and §7) are the variables on
which `λ₁` is Fourier-expanded. They form seven blocks `Y1, Y2, Y5, Y6, P0, P0'', P1`, namely
`y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` (the `y` pivots of the Lemma A.2 blocks) and
`p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` (parts of the Lemma A.3 partition of the `p` index). This file shows
that vectors supported on the `y`, pure-left `u` or `p` axis of the original ambient basis lie in
the row space of `M₁`, identifies each basis vector of the four `Y`-type blocks as the inverse
image of a `y`-axis vector under the Step 1 shears of §5.5 (which absorb `v, p, u` into the `y`
pivots), and concludes that these basis vectors lie in the row space of `M₁`
(`Basis26.Source.k1YBasis_mem_firstRowSpace`). This is part of the inclusion of the `K₁` span in
the `M₁` row space in equation (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A vector whose form-(18) coordinates lie on the `y` axis belongs to the row space of `M₁`. -/
theorem Basis26.fullYAxis_mem_firstRowSpace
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
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullYAxisMap A U y)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  classical
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let firstRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' firstRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈
    (Finsupp.mapDomain (Basis26.FullYIndex A U) y).support at hfullSupport
  have hj' := Finsupp.mapDomain_support hfullSupport
  obtain ⟨yIndex, _, rfl⟩ := Finset.mem_image.mp hj'
  change True
  trivial

/-- A vector whose form-(18) coordinates lie on the pure-left (`u`) axis belongs to the row space
of `M₁`: eq. (26) has `M₁x = g, r(1), v, p, u, y`. -/
theorem Basis26.fullPureLeftAxis_mem_firstRowSpace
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
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  classical
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let firstRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' firstRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈
    (Finsupp.mapDomain
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U) v).support at hfullSupport
  have hj' := Finsupp.mapDomain_support hfullSupport
  obtain ⟨pureLeft, _, rfl⟩ := Finset.mem_image.mp hj'
  change True
  trivial

/-- A vector whose form-(18) coordinates lie on the `p` axis belongs to the row space of `M₁`. -/
theorem Basis26.fullPAxis_mem_firstRowSpace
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
    (p : NormalForm.BlockCount.CoreP A) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullPAxisMap A U p)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  classical
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  let AmbientIndex : Type :=
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
  let firstRowBlock : Set AmbientIndex := {j | Sum.elim
    (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
    (fun _ => True) j}
  change _ ∈ Submodule.span F2
    ((NormalForm.ambientBasis A hnormal hPairDis hUsup : _ → _) '' firstRowBlock)
  apply (NormalForm.ambientBasis A hnormal hPairDis hUsup).mem_span_image.mpr
  rw [LinearEquiv.apply_symm_apply]
  intro j hj
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨fullIndex, hfullSupport, hindex⟩ := Finset.mem_map.mp hj
  subst j
  change fullIndex ∈
    (Finsupp.mapDomain (Basis26.FullPIndex A U) p).support at hfullSupport
  have hj' := Finsupp.mapDomain_support hfullSupport
  obtain ⟨pIndex, _, rfl⟩ := Finset.mem_image.mp hj'
  change True
  trivial

/-- The `y` coordinate of a Lemma A.2 block (`Φ₁`, `Φ₂`, `Φ₅` or `Φ₆`) is mapped by
`simultaneousStaticLiveEquiv` to its live `K₁` target `eq29ClearedK1Target (a2YK1Index j)`. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_yTarget
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousYTargetIndex source.finePartition j))) =
      Sum.inr (eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
        (source.a2YK1Index j)) := by
  rcases j with ((y1 | y2) | y5) | y6 <;> rfl

/-- Every `Y`-type `K₁` basis vector is the image of the `y`-axis vector of its Lemma A.2
coordinate under the inverses of the Step 1 `y`-pivot and `p`-pivot shears. -/
theorem Basis26.Source.k1YBasis_eq_step1InverseYAxisVector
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
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
            ((FinePartition.Step1.step1YAmbientShear A U
                (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                  source.finePartition)).symm
              (Basis26.fullYAxisMap A U
                (source.sharedA2.yCoordinateBasis A hnormal hUsup j))))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.a2YK1Index j))) := by
  let y := source.sharedA2.yCoordinateBasis A hnormal hUsup j
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
        ((FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)).symm
          (Basis26.fullYAxisMap A U y))))
  show x = _
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
          ((FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)).symm
            (Basis26.fullYAxisMap A U y))) by
    exact LinearEquiv.apply_symm_apply _ _]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_yAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_yAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis,
    FinePartition.SevenBlockData.a2YCoordinateMap_eq]
  simp only [LinearMap.comp_apply]
  have hy : (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr.toLinearMap y =
      Finsupp.single j 1 := by
    dsimp [y]
    exact (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr_self j
  rw [hy]
  rw [show
      (Finsupp.lmapDomain F2 F2 source.sharedA2.a2YTargetIndex)
          (Finsupp.single j 1) =
        Finsupp.single (source.sharedA2.a2YTargetIndex j) 1 by simp]
  rw [Finsupp.mapDomain_single,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_yTarget,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_yTarget]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    show (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7SimultaneousYTargetIndex source.finePartition j) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7SimultaneousYTargetIndex source.finePartition j)) by rfl,
    source.simultaneousStaticLiveEquiv_apply_yTarget A]

/-- Every `Y`-type `K₁` basis vector lies in the row space of `M₁`. -/
theorem Basis26.Source.k1YBasis_mem_firstRowSpace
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
    (j : (((Fin source.sharedA2.n1 ⊕ Fin source.sharedA2.n2) ⊕
        Fin source.sharedA2.n5) ⊕ Fin source.sharedA2.n6)) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.a2YK1Index j))) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← source.k1YBasis_eq_step1InverseYAxisVector A hnormal hUsup j]
  let y := source.sharedA2.yCoordinateBasis A hnormal hUsup j
  let pCorrection : NormalForm.BlockCount.CoreP A :=
    FinePartition.Step1.step1YSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (Basis26.fullYAxisMap A U y))
  rw [FinePartition.Step1.step1AmbientShear_symm_apply,
    Finsupp.embDomain_add, map_add]
  apply Submodule.add_mem
  · change
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullYAxisMap A U y -
              Basis26.fullPAxisMap A U pCorrection)) ∈
        (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace
    rw [sub_eq_add_neg, Finsupp.embDomain_add, map_add]
    apply Submodule.add_mem
    · exact Basis26.fullYAxis_mem_firstRowSpace A hnormal hUsup y
    · have hp :=
        Basis26.fullPAxis_mem_firstRowSpace A hnormal
          (hPairDis := hPairDis) hUsup (-pCorrection)
      simpa using hp
  · exact Basis26.fullPureLeftAxis_mem_firstRowSpace A hnormal hUsup _

end Grassmann.Pseudorandom
