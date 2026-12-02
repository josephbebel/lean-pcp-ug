import Grassmann.Pseudorandom.Basis26.FirstRow.K1Atoms

/-!
# The private `K₁` basis vectors lie in the row space of `M₁`

The three private blocks `P0 = p_{Δ₀'}`, `P0'' = p_{Δ₀''}` and `P1 = p_{Δ₁}` of the live `K₁`
coordinates of the basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion*, ECCC TR18-006, equation (26) and §7). Here `Δ₀, Δ₁` are parts of the
Lemma A.3 partition of the matched `p`/`q` index (§5.4) and `Δ₀ = Δ₀' ∪ Δ₀''` is the split of
§5.5 Step 2, `Δ₀'` spanning the range of the map `z_{Ψ₇} → p_{Δ₀}` read off the family `A₇`. Each
of their basis vectors is the image of a `p`-axis vector of the original ambient basis under the
inverse of the Step 1 `p`-pivot shear (which absorbs `u` into the `p` pivots), and so lies in the
row space of `M₁` (`Basis26.Source.privateK1Basis_mem_firstRowSpace`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The embedding of the three private blocks `P0 ⊕ P0''` (the `Δ₀` part) and `P1` (a `Δ₁` part)
into `a7PHeadIndex`, the index of the matched `p` coordinates after the A₇ change of Step 2. -/
noncomputable def Basis26.Source.privateK1HeadIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
        Fin source.delta1Count) →
      source.sharedA2.a7PHeadIndex source.finePartition
  | Sum.inl delta0 => Sum.inl delta0
  | Sum.inr delta1 =>
      Sum.inr (source.nonDeltaCountEquiv.symm
        (Sum.inl (Sum.inl (Sum.inl delta1))))

/-- The three private blocks as `K₁` source indices `P0`, `P0''`, `P1` of
`Eq29.ClearedK1Index`. -/
def Basis26.Source.privateK1Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
        Fin source.delta1Count) →
      Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
        source.a7ComplementCount source.delta1Count
  | Sum.inl (Sum.inl p0) => eq29ClearedK1_P0 p0
  | Sum.inl (Sum.inr p0pp) => eq29ClearedK1_P0pp p0pp
  | Sum.inr p1 => eq29ClearedK1_P1 p1

/-- The three private `p` coordinates are mapped by `simultaneousStaticLiveEquiv` to their live
`K₁` targets `eq29ClearedK1Target (privateK1Index j)`. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_privateK1Head
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
      Fin source.delta1Count)) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
            (source.privateK1HeadIndex A j)))) =
      Sum.inr (eq29ClearedK1Target
        (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
        (source.privateK1Index j)) := by
  let head := source.privateK1HeadIndex A j
  let p := source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition head
  have hp : source.simultaneousPRoutingEquiv A p =
      match j with
      | Sum.inl delta0 => Sum.inl (Sum.inl delta0)
      | Sum.inr delta1 =>
          Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl delta1)))) := by
    rcases j with (p0 | p0pp) | p1
    · rfl
    · rfl
    · simp [p, head, Basis26.Source.privateK1HeadIndex,
        FinePartition.SevenBlockData.a7PHeadSimultaneousPIndex,
        Basis26.Source.simultaneousPRoutingEquiv]
  rw [source.a7PHeadTarget_eq_simultaneousOriginalPIndex A]
  change source.simultaneousStaticLiveEquiv A
      (source.simultaneousOriginalPIndex A p) = _
  rw [show source.simultaneousOriginalPIndex A p =
      source.simultaneousOriginalResidualIndex A
        (source.sharedA2.simultaneousResidualPIndex A source.finePartition p) by
    rfl]
  rw [source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A]
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    source.simultaneousResidualRoutingEquiv_apply_p A, hp]
  rcases j with (p0 | p0pp) | p1 <;> rfl

/-- Every private `K₁` basis vector is the image, under the inverse Step 1 `p`-pivot shear, of the
`p`-axis vector of its coordinate in `a7PHeadIndex`. -/
theorem Basis26.Source.privateK1Basis_eq_pAxisVector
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
    (j : ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
      Fin source.delta1Count)) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
            (Basis26.fullPAxisMap A U
              ((source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).symm
                (Finsupp.single (source.privateK1HeadIndex A j) 1))))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.privateK1Index j))) := by
  let head := source.privateK1HeadIndex A j
  let p := (source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).symm
    (Finsupp.single head 1)
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
        (Basis26.fullPAxisMap A U p)))
  show x = _
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
          (Basis26.fullPAxisMap A U p)) by
    exact LinearEquiv.apply_symm_apply _ _]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pAxis]
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  have hp :
      (source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).toLinearMap p =
        Finsupp.single head 1 := by
    dsimp [p]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hp]
  rw [show
      (Finsupp.lmapDomain F2 F2
          (source.sharedA2.a7PHeadTargetIndex source.finePartition))
          (Finsupp.single head 1) =
        Finsupp.single
          (source.sharedA2.a7PHeadTargetIndex source.finePartition head) 1 by
    simp]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rw [show (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition head) =
    Sum.inl (Sum.inl
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition head)) by
    rfl]
  exact congrArg (fun index => Finsupp.single index 1)
    (source.simultaneousStaticLiveEquiv_apply_privateK1Head A j)

/-- Every private `K₁` basis vector lies in the row space of `M₁`. -/
theorem Basis26.Source.privateK1Basis_mem_firstRowSpace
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
    (j : ((Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕
      Fin source.delta1Count)) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK1Target
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (source.privateK1Index j))) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← source.privateK1Basis_eq_pAxisVector A hnormal hUsup j,
    FinePartition.Step1.step1AmbientShear_symm_apply,
    Finsupp.embDomain_add, map_add]
  exact Submodule.add_mem _
    (Basis26.fullPAxis_mem_firstRowSpace A hnormal hUsup _)
    (Basis26.fullPureLeftAxis_mem_firstRowSpace A hnormal hUsup _)

end Grassmann.Pseudorandom
