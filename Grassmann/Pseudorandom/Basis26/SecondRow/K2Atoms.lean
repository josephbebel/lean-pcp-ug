import Grassmann.Pseudorandom.Basis26.SecondRow.Axes
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.K2Support

/-!
# The `K₂` basis vectors lie in the second rowspace

In basis (26) of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have near-perfect
expansion*, Section 5.5), the live `K₂` coordinates (the inputs of `M₂` on which `λ₂` is
Fourier-expanded in §7) come in seven families (`z₁, z₃, z₅, q₀, z₀, q₀'', q₁`). Using the `Q` and
`Z` coordinate equivalences (a `Q`-head coordinate is a matched `q` coordinate after the A₇ change
of Step 2), this file pulls each `K₂` basis vector back to a vector on the original form-(18) `q` or
`z` axes and concludes (`Basis26.Source.k2Basis_mem_secondRowSpace`) that every `K₂` basis vector
lies in the second rowspace `(FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- If a `Q`-head coordinate is routed to the live coordinate `c`, then the basis-(26) vector at
`c` lies in the second rowspace. -/
theorem Basis26.Source.qTargetBasis_mem_secondRowSpace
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
    (j : source.sharedA2.a7QHeadIndex source.finePartition)
    (c : source.simultaneousLiveIndex)
    (hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) =
        Sum.inr c) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup (Sum.inr c) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  let q := (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition).symm
    (Finsupp.single j 1)
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.fullQAxisMap A U q))
  have hxmem : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace :=
    Basis26.fullQAxis_mem_secondRowSpace A hnormal hUsup q
  suffices hx : x =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup (Sum.inr c) by
    rw [← hx]
    exact hxmem
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (Basis26.fullQAxisMap A U q) by
    exact LinearEquiv.apply_symm_apply _ _]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis,
    FinePartition.SevenBlockData.a7QFullCoordinateMap, LinearMap.comp_apply]
  have hq :
      source.sharedA2.a7QHeadCoordinateEquiv source.finePartition q =
        Finsupp.single j 1 := by
    exact LinearEquiv.apply_symm_apply _ _
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7QHeadTargetIndex source.finePartition))
            (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition q))) =
      Finsupp.single (Sum.inr c) 1
  rw [hq]
  rw [show
      (Finsupp.lmapDomain F2 F2
          (source.sharedA2.a7QHeadTargetIndex source.finePartition))
          (Finsupp.single j 1) =
        Finsupp.single
          (source.sharedA2.a7QHeadTargetIndex source.finePartition j) 1 by
    simp]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    show (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7QHeadTargetIndex source.finePartition j) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) by rfl,
    hroute]

/-- If a `Z` coordinate is routed to the live coordinate `c`, then the basis-(26) vector at `c`
lies in the second rowspace. -/
theorem Basis26.Source.zTargetBasis_mem_secondRowSpace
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
    (j : source.sharedA2.a7ZIndex source.finePartition)
    (c : source.simultaneousLiveIndex)
    (hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition j))) =
        Sum.inr c) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup (Sum.inr c) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  let z := (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
    source.finePartition).symm (Finsupp.single j 1)
  -- The `z` clause of Step 1 of §5.5 reads the `z` axis as `z_k + σ_k(q)`, so the
  -- second-rowspace preimage of the `Z` target is the `z` axis corrected by the Step-1
  -- `q` term; `q` is an `M₂` variable, so the correction stays inside the second
  -- rowspace, and over `F₂` it cancels the extra `Q` head.
  let qFix : NormalForm.BlockCount.CoreQ A :=
    FinePartition.Step1.step1ZTailCorrection source.sharedA2
      source.finePartition z
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.fullZAxisMap A U z + Basis26.fullQAxisMap A U qFix))
  have hxsplit :
      x = (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
            (Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.fullZAxisMap A U z)) +
          (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
            (Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.fullQAxisMap A U qFix)) := by
    rw [← map_add, ← Finsupp.embDomain_add]
  have hxmem : x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
    rw [hxsplit]
    exact Submodule.add_mem _
      (Basis26.fullZAxis_mem_secondRowSpace A hnormal hUsup z)
      (Basis26.fullQAxis_mem_secondRowSpace A hnormal hUsup qFix)
  suffices hx : x =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup (Sum.inr c) by
    rw [← hx]
    exact hxmem
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        (Basis26.fullZAxisMap A U z + Basis26.fullQAxisMap A U qFix) by
    exact LinearEquiv.apply_symm_apply _ _]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    map_add, map_add,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [show
      (source.sharedA2.a7ZFullCoordinateMap A hnormal hUsup
          source.finePartition z +
        source.sharedA2.a7QFullCoordinateMap source.finePartition qFix) +
        source.sharedA2.a7QFullCoordinateMap source.finePartition qFix =
      source.sharedA2.a7ZFullCoordinateMap A hnormal hUsup
        source.finePartition z by
    rw [add_assoc]
    ext k
    simp [add_self_eq_zero_of_f2]]
  rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap, LinearMap.comp_apply]
  have hz :
      source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup source.finePartition z =
        Finsupp.single j 1 := by
    exact LinearEquiv.apply_symm_apply _ _
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7ZTargetIndex source.finePartition))
            (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
              source.finePartition z))) =
      Finsupp.single (Sum.inr c) 1
  rw [hz]
  rw [show
      (Finsupp.lmapDomain F2 F2
          (source.sharedA2.a7ZTargetIndex source.finePartition))
          (Finsupp.single j 1) =
        Finsupp.single
          (source.sharedA2.a7ZTargetIndex source.finePartition j) 1 by
    simp]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    show (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.a7ZTargetIndex source.finePartition j) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7ZTargetIndex source.finePartition j)) by rfl,
    hroute]

/-- The `Q`-head coordinate of `Δ₁` index `q1` is routed to the live `K₂` coordinate
`eq29ClearedK2_Q1 q1`. Unlike the other `K₂` families, this goes through the relabeling
`source.nonDeltaCountEquiv`, so it is not definitional. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_q1Target
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (q1 : Fin source.delta1Count) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition
            (Sum.inr (source.nonDeltaCountEquiv.symm
              (Sum.inl (Sum.inl (Sum.inl q1)))))))) =
      Sum.inr (eq29ClearedK2Target
        (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
        (phi6 := source.sharedA2.n6) (eq29ClearedK2_Q1 q1)) := by
  let nonDelta := source.nonDeltaCountEquiv.symm
    (Sum.inl (Sum.inl (Sum.inl q1)))
  have hrouted :
      source.simultaneousQRoutingEquiv A (Sum.inl (Sum.inr nonDelta)) =
        Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl q1)))) := by
    unfold Basis26.Source.simultaneousQRoutingEquiv
    rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCongr_apply, Sum.map_inr]
    dsimp [nonDelta]
    rw [source.nonDeltaCountEquiv.apply_symm_apply]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl (Sum.inr nonDelta)))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted] at hroute
  exact hroute.trans rfl

/-- Every `K₂` basis vector of basis (26) lies in the second rowspace. -/
theorem Basis26.Source.k2Basis_mem_secondRowSpace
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
    (k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
      source.sharedA2.n5 source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inr (eq29ClearedK2Target
          (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
          (phi6 := source.sharedA2.n6) k)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  rcases k with (((z1 | z3) | z5) | (q0 | z0)) | (q0pp | q1)
  · exact source.zTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inl z1))) _ rfl
  · exact source.zTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl (Sum.inr z3))) _ rfl
  · exact source.zTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inl (Sum.inr z5)) _ rfl
  · exact source.qTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inl (Sum.inl q0)) _ rfl
  · exact source.zTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inr (Sum.inl z0)) _ rfl
  · exact source.qTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inl (Sum.inr q0pp)) _ rfl
  · exact source.qTargetBasis_mem_secondRowSpace A hnormal hUsup
      (Sum.inr (source.nonDeltaCountEquiv.symm
        (Sum.inl (Sum.inl (Sum.inl q1))))) _
      (source.simultaneousStaticLiveEquiv_apply_q1Target A q1)

end Grassmann.Pseudorandom
