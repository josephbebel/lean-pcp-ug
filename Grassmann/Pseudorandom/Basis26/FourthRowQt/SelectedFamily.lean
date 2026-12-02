import Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedIndices
import Grassmann.Pseudorandom.Basis26.FirstRow.SelectedFamily
import Grassmann.Pseudorandom.Basis26.SecondRow.QRange
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Axis

/-!
# The selected fourth-row static family

This file is part of the construction of basis (26) (§§5.5 and 7, using the Lemmas of
Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), for the static rows of `M₄` (Lean index `3`) used in Lemma 7.3. It
is the row-4 analogue of the basis-(26) family `Basis26.RoutingData.firstSelectedFamily` of
row 1. The *live* coordinates are the variables `K₄` on which `λ₄` is Fourier-expanded in
equation (29); the *static* ones are held fixed, and a *readout* reads off chosen static
coordinates.

The two-family row-basis theorem `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`
takes, besides the prescribed live projection, a static readout `theta`, a static family `Q`,
and three hypotheses

* `hQmem  : ∀ k, Q k ∈ W`               (here `W = (fourRowSpaceFactorMap A 3).rowSpace`),
* `hQlive : ∀ k, live (Q k) = 0`,
* `hQtheta: ∀ k, theta (Q k) = Pi.single k 1`.

This file defines `theta = fourthSelectedReadout` and `Q = fourthSelectedFamily`, and proves
the Kronecker readout law `hQtheta` on all six slots (`fourthSelectedReadout_family`). It does
not assert `hQmem` or `hQlive` for the bare selected atoms (basis-(26) basis vectors): equation
(26) supplies sheared generators at four of the five atomic slots, and the coordinates of
`NormalForm.ambientBasis`, which comes from the first-three quotient tower, do not by themselves
give membership in the row space of `M₄` (see `Grassmann.Pseudorandom.Basis26.FourthRow.Space`).
A family satisfying all three hypotheses is obtained by triangular substitution in
`Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular`.

Everything is stated in basis-(26) coordinates, i.e. at
`(Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis A hnormal hUsup`
(`= data.basis26`), as for row 1. This makes the row-4 display usable by
`MainTheorem.Eq30.m4HoistedPrivateShift_exists_append` and `termTwoHoistedChartFiber`, neither
of which assumes `[FiniteDimensional F2 V]`, a `form18BasisIndex` instance, or the hypothesis
`hb : form18Basis = migratedForm18Basis`.

The six slots of `Qt`, the static coordinates private to `M₄` in `Term₂` of equation (30) (the
`t`-block of Lemma 3.20 as instantiated in Lemma 7.3), are, in the paper's order,

    r24, Δ_{[2:m]}, Ω₁, Ω₂, Γ, Ψ₇b

where `r24 = |r(4)∖r(2)|`. The five atomic ones are named by
`Basis26.fourthSelectedPrivateStaticIndex`. `Γ` is not a basis-(26) atom: it is read through
`Basis26.physicalPureLeftReadout` at the `Sum.inl` (`finalGammaCount`) summand, as row 1 reads
`Γ̄` at `Sum.inr`, and its row is corrected by `selectedCorrection` so that the Kronecker law
holds exactly.

The `Ω₁`/`Ω₂` slots use the `P` copies, as in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedIndices`. This is read off the paper:

* eq. (26)'s row-4 `Ω` block is `A₁₀ = { p_i + σ(q_{Ω₁}) + σ(v,w) | i ∈ Ω₁ ∪ Ω₂ }`, which is
  `p`-fresh; `q_{Ω₁}` occurs only inside the omitted `σ(·)` correction. The block has this
  form at every occurrence in the paper. The `q_{Ω₂}` vectors form a separate block
  `A₁₁ ⊆ Span(q_{Ω₂}, v)`, not the `Ω` static slot.
* In Lemma 7.3 the inner, `M₄`-private expectation runs over
  `r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂}, z_{Ψ₇b}, q_{Δ_{[2:m]}}` while the outer `max` is over
  `q_{Ω₁∪Ω₂}`, i.e. `p_Ω` is private and `q_Ω` shared. The paper states the reason: "we have
  pushed the expectation over `r(4)∖r(2), u_Γ, p_{Ω₁∪Ω₂}` inside as `λ₂` does not depend on
  them".

So row 4's private static selection is mixed: `Δtail → Q` (from `A₉`'s
`B_s = { q_j + σ(p_{Δ_{[s+1:m]}}) + σ(v,u) | j ∈ Δ_s }`, which is `q`-fresh) but
`Ω₁, Ω₂ → P`. The structural reason: `M₂` reads `q`, so `q_Ω` is shared and lies in the common
key, leaving `p_Ω` as the only possible `M₄`-private `Ω` slot; `q_Δ`, by contrast, is not in
the common key.

Row 4's copy selection cannot be inferred from rows 1–3: `M₁` takes `P` throughout
`Δtail`/`Ω₁`/`Ω₂`, `M₂` takes `Q` throughout, and `M₃` takes both, but row 4 mixes. In
particular, its `Q` choice for `Δtail` does not imply a `Q` choice for `Ω`.

The `Δ`/`Ω₁`/`Ω₂` readout calculations use
`Basis26.Source.finalPureLeftAmbientReadout_privatePStaticBasis` (in
`Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing`) and its `Q` counterpart
`Basis26.Source.finalPureLeftAmbientReadout_privateQStaticBasis`, proved here; the two have
the same statement up to `P`/`Q`. The readout identities alone do not determine which copy
belongs to the paper's private block; that choice uses the argument above.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Pure-left vanishing for the `Q` copy and the `Ψ₇b` block

These are the `Q`-copy and `Ψ₇b` counterparts of the `P`-copy vanishing identities in
`Grassmann.Pseudorandom.Basis26.Genuine.PureLeftVanishing`. -/

/-- The complete original `q` axis has no pure-left form-(18) coordinate. `Q`-copy counterpart
of `Basis26.fullPAxisMap_pureLeftVariable`. -/
theorem Basis26.fullQAxisMap_pureLeftVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (q : NormalForm.BlockCount.CoreQ A)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.fullQAxisMap A U q
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0 := by
  change
    (Finsupp.mapDomain (Basis26.FullQIndex A U) q)
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qIndex, hqIndex⟩
  simp [Basis26.FullQIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable,
    NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable] at hqIndex

/-- Every physical `q`-axis row reads zero in the final `Γ`/`Γ̄` basis. `Q`-copy
counterpart of `Basis26.finalPureLeftAmbientReadout_pAxis_eq_zero`. -/
theorem Basis26.finalPureLeftAmbientReadout_qAxis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullQAxisMap A U q))) = 0 :=
  Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero A hnormal hUsup H _
    (fun pl => by
      rw [FinePartition.Step1.step1AmbientShear_apply_qAxis]
      exact Basis26.fullQAxisMap_pureLeftVariable A U q pl)

/-- Every private `Q`-static basis vector of basis (26) is the `q`-axis vector of its coordinate
in the matched `q` basis after the A7 coordinate change of Step 2
(`a7QHeadCoordinateEquiv`). `Q`-copy counterpart of
`Basis26.Source.privatePStaticBasis_eq_pAxisVector`. -/
theorem Basis26.Source.privateQStaticBasis_eq_qAxisVector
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullQAxisMap A U
            ((source.sharedA2.a7QHeadCoordinateEquiv source.finePartition).symm
              (Finsupp.single (source.privateStaticHeadIndex A slot) 1)))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (source.privateQStaticIndex A slot)) := by
  let head := source.privateStaticHeadIndex A slot
  let q := (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition).symm
    (Finsupp.single head 1)
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.fullQAxisMap A U q))
  show x = _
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
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply]
  have hq :
      (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition).toLinearMap q =
        Finsupp.single head 1 := by
    dsimp [q]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hq]
  rw [show
      (Finsupp.lmapDomain F2 F2
          (source.sharedA2.a7QHeadTargetIndex source.finePartition))
          (Finsupp.single head 1) =
        Finsupp.single
          (source.sharedA2.a7QHeadTargetIndex source.finePartition head) 1 by
    simp]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rw [show (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.a7QHeadTargetIndex source.finePartition head) =
    Sum.inl (Sum.inl
      (source.sharedA2.a7QHeadTargetIndex source.finePartition head)) by
    rfl]
  exact congrArg (fun index => Finsupp.single index 1)
    (source.privateStaticQHead_route A slot)

/-- A private `Q`-static basis atom reads zero in the final `Γ`/`Γ̄` basis. `Q`-copy
counterpart of `Basis26.Source.finalPureLeftAmbientReadout_privatePStaticBasis`. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_privateQStaticBasis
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inl (source.privateQStaticIndex A slot))) = 0 := by
  rw [← source.privateQStaticBasis_eq_qAxisVector A hnormal hUsup slot]
  exact Basis26.finalPureLeftAmbientReadout_qAxis_eq_zero A hnormal hUsup
    source.finePartition _

/-- The complete original `z` axis has no pure-left form-(18) coordinate. This is the
`hshear` step inside the proof of
`FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis`, stated on its own. -/
theorem Basis26.fullZAxisMap_pureLeftVariable
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (z : NormalForm.BlockCount.ZIndex A →₀ F2)
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    Basis26.fullZAxisMap A U z
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0 := by
  change
    (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨zIndex, hzIndex⟩
  simp [Basis26.FullZIndex,
    FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hzIndex

/-- Every physical `z`-axis row reads zero in the final `Γ`/`Γ̄` basis. -/
theorem Basis26.finalPureLeftAmbientReadout_zAxis_eq_zero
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
    (H : Basis26.FinePartition A hPairDis)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullZAxisMap A U z))) = 0 :=
  Basis26.finalPureLeftAmbientReadout_axisVector_eq_zero A hnormal hUsup H _
    (fun pl => by
      rw [FinePartition.Step1.step1AmbientShear_apply_zAxis]
      exact Basis26.fullZAxisMap_pureLeftVariable A U z pl)

/-- The `Ψ₇b` (A7-kernel) half of the `Z7` residual block sits at the
`a7ZTargetIndex` image of the original simultaneous basis. -/
theorem Basis26.Source.simultaneousOriginalResidualIndex_z7
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z7 : source.sharedA2.simultaneousZ7Index source.finePartition) :
    source.simultaneousOriginalResidualIndex A (Sum.inl (Sum.inr z7)) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7ZTargetIndex source.finePartition (Sum.inr z7))) :=
  rfl

/-- The `Ψ₇b` half of the `Z7` block is sent to the named `psi7b` static slot. Analogue of
`Basis26.Source.privateStaticQHead_route`. -/
theorem Basis26.Source.a7KernelZ_route
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7ZTargetIndex source.finePartition
            (Sum.inr (Sum.inr j))))) =
      Sum.inl (cleanKStaticPsi7bIndex
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        source.deltaTailCount source.omega1Count source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j) := by
  have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (Sum.inl (Sum.inr (Sum.inr j)))
  rw [source.simultaneousOriginalResidualIndex_z7 A (Sum.inr j)] at h
  exact h.trans rfl

/-- Every semantic `Ψ₇b` static basis atom is the `z`-axis vector of its A7-kernel
coordinate plus the `q`-axis vector of its §5.5 Step 1 correction
`FinePartition.Step1.step1ZTailCorrection`. `Z`-copy counterpart of
`Basis26.Source.privatePStaticBasis_eq_pAxisVector`. -/
theorem Basis26.Source.a7KernelStaticBasis_eq_zAxisVector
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
    (j : Fin source.a7KernelCount) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Basis26.fullZAxisMap A U
              ((source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
                source.finePartition).symm
                ((Finsupp.single (Sum.inr (Sum.inr j)) 1 :
                  source.sharedA2.a7ZIndex source.finePartition →₀ F2))) +
            Basis26.fullQAxisMap A U
              (FinePartition.Step1.step1ZTailCorrection source.sharedA2
                source.finePartition
                ((source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
                  source.finePartition).symm
                  ((Finsupp.single (Sum.inr (Sum.inr j)) 1 :
                    source.sharedA2.a7ZIndex source.finePartition →₀ F2)))))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (cleanKStaticPsi7bIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          source.deltaTailCount source.omega1Count source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j)) := by
  let z := (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
    source.finePartition).symm
    ((Finsupp.single (Sum.inr (Sum.inr j)) 1 :
      source.sharedA2.a7ZIndex source.finePartition →₀ F2))
  -- §5.5 Step 1 of the paper writes the `z` axis as `z_k + σ_k(q)`, so the vector at the
  -- `Ψ₇b` static slot is the `z` axis corrected by that `q` term; over `F₂` the correction
  -- cancels the extra `Q` head that the readout acquires.
  let qFix : NormalForm.BlockCount.CoreQ A :=
    FinePartition.Step1.step1ZTailCorrection source.sharedA2
      source.finePartition z
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (Basis26.fullZAxisMap A U z + Basis26.fullQAxisMap A U qFix))
  show x = _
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
  rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap,
    LinearMap.comp_apply]
  have hz :
      (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
          source.finePartition).toLinearMap z =
        (Finsupp.single (Sum.inr (Sum.inr j)) 1 :
          source.sharedA2.a7ZIndex source.finePartition →₀ F2) := by
    dsimp [z]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hz]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rw [show (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.a7ZTargetIndex source.finePartition
        (Sum.inr (Sum.inr j))) =
    Sum.inl (Sum.inl
      (source.sharedA2.a7ZTargetIndex source.finePartition
        (Sum.inr (Sum.inr j)))) by
    rfl]
  exact congrArg (fun index => Finsupp.single index 1)
    (source.a7KernelZ_route A j)

/-- The `Ψ₇b` (A7-kernel) static basis atom reads zero in the final
`Γ`/`Γ̄` basis. -/
theorem Basis26.Source.finalPureLeftAmbientReadout_a7KernelStaticBasis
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
    (j : Fin source.a7KernelCount) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup source.finePartition
        (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
          (Sum.inl (cleanKStaticPsi7bIndex
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            source.deltaTailCount source.omega1Count source.omega2Count
            (FinePartition.FourthRowRank.fourthGamma A hPairDis)
            (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
            (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j))) = 0 := by
  rw [← source.a7KernelStaticBasis_eq_zAxisVector A hnormal hUsup j,
    Finsupp.embDomain_add, map_add, map_add]
  rw [Basis26.finalPureLeftAmbientReadout_zAxis_eq_zero A hnormal hUsup
      source.finePartition _,
    Basis26.finalPureLeftAmbientReadout_qAxis_eq_zero A hnormal hUsup
      source.finePartition _, add_zero]

/-! ### The row-4 static index -/

/-- The index type of the row-4 static `Qt` slots: the five atomic `t`-block slots
`r24, Δ_{[2:m]}, Ω₁, Ω₂, Ψ₇b`, then `Γ`. -/
abbrev Basis26.RoutingData.FourthQtStaticIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :=
  FourthInputQtStaticIndex data.n1 data.deltaTail data.omega1 data.omega2
      data.psi7b ⊕
    Fin data.gamma

/-- The basis-(26) coordinate selected by one atomic row-4 `Qt` role. -/
def Basis26.RoutingData.fourthGenuineSelectedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (q : FourthInputQtStaticIndex data.n1 data.deltaTail data.omega1
      data.omega2 data.psi7b) :
    (Basis26.source A hPairDis).simultaneousSplitIndex A :=
  Sum.inl (Basis26.fourthSelectedPrivateStaticIndex (n0 := data.n0)
    (n2 := data.n2) (n3 := data.n3)
    data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
    data.countsMatch.omega1_eq data.countsMatch.omega2_eq
    data.countsMatch.psi7b_eq q)

/-- Distinct atomic row-4 roles select distinct basis-(26) atoms. -/
theorem Basis26.RoutingData.fourthGenuineSelectedIndex_injective
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    Function.Injective data.fourthGenuineSelectedIndex := by
  intro a b h
  exact Basis26.fourthSelectedPrivateStaticIndex_injective
    (n0 := data.n0) (n2 := data.n2) (n3 := data.n3)
    data.countsMatch.rRows_eq data.countsMatch.deltaTail_eq
    data.countsMatch.omega1_eq data.countsMatch.omega2_eq
    data.countsMatch.psi7b_eq (Sum.inl.inj h)

/-! ### `hQtheta`, corner by corner -/

/-- Every atomic row-4 selected atom reads zero in the final `Γ`/`Γ̄` basis. This is the
"atom vs. `Γ`" corner of the row-4 Kronecker law, and also what makes the `Γ` correction
invisible to the `Γ` readout. Row-1 analogue:
`Basis26.RoutingData.finalPureLeftAmbientReadout_genuineSelectedAtom`. -/
theorem Basis26.RoutingData.finalPureLeftAmbientReadout_fourthGenuineSelectedAtom
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (s : FourthInputQtStaticIndex data.n1 data.deltaTail data.omega1
      data.omega2 data.psi7b) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup
        (Basis26.source A hPairDis).finePartition
        ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup (data.fourthGenuineSelectedIndex s)) = 0 := by
  rcases s with (((q | q) | q) | q) | q
  · -- `r24 = Fin n1` is empty: `data.hn1` records `n1 = 0`, so this case is vacuous.
    exact (Fin.cast data.hn1 q).elim0
  · -- `Δ_{[2:m]}`: the `Q` copy (row 1 takes `P`).
    exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privateQStaticBasis
      A hnormal hUsup (Sum.inl (Sum.inl (Fin.cast data.countsMatch.deltaTail_eq q)))
  · -- `Ω₁`: the `P` copy (see the module docstring for why eq. (26) forces it).
    exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privatePStaticBasis
      A hnormal hUsup (Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega1_eq q)))
  · -- `Ω₂`: the `P` copy.
    exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_privatePStaticBasis
      A hnormal hUsup (Sum.inr (Fin.cast data.countsMatch.omega2_eq q))
  · -- `Ψ₇b`
    exact (Basis26.source A hPairDis).finalPureLeftAmbientReadout_a7KernelStaticBasis
      A hnormal hUsup (Fin.cast data.countsMatch.psi7b_eq q)

/-! ### The family and its readout -/

/-- The `Γ` row of the row-4 family: the final pure-left `Γ` vector, corrected by
`selectedCorrection` against the five selected basis-(26) atoms so that the Kronecker law holds
exactly. Row-1 analogue: `genuineSelectedGammaBarRow`. -/
noncomputable def Basis26.RoutingData.fourthGenuineSelectedGammaRow
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (gamma : Fin data.gamma) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  selectedCorrection
    ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
      A hnormal hUsup)
    data.fourthGenuineSelectedIndex
    (Basis26.finalPureLeftAmbientVector A hnormal hUsup
      (Basis26.source A hPairDis).finePartition
      (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma)))

/-- The selected row-4 static family `Q`. The five atomic slots are basis-(26) atoms; `Γ` is
the corrected final pure-left row `fourthGenuineSelectedGammaRow`. -/
noncomputable def Basis26.RoutingData.fourthSelectedFamily
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    data.FourthQtStaticIndex → (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
  | Sum.inl q =>
      (Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
        A hnormal hUsup (data.fourthGenuineSelectedIndex q)
  | Sum.inr gamma => data.fourthGenuineSelectedGammaRow gamma

/-- The row-4 static readout `theta`: basis-(26) coordinates on the five atomic slots, and the
final pure-left `Γ` readout on `Γ`. -/
noncomputable def Basis26.RoutingData.fourthSelectedReadout
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      (data.FourthQtStaticIndex → F2) :=
  LinearMap.pi fun selected =>
    match selected with
    | Sum.inl q =>
        (Finsupp.lapply (data.fourthGenuineSelectedIndex q)).comp
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr.toLinearMap
    | Sum.inr gamma =>
        (LinearMap.proj
          (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma))).comp
            (Basis26.finalPureLeftAmbientReadout A hnormal hUsup
              (Basis26.source A hPairDis).finePartition)

/-- `hQtheta` for row 4: the readout `fourthSelectedReadout` of the family
`fourthSelectedFamily` is the identity (Kronecker) matrix on the six-slot index type. Row-1
analogue: `Basis26.RoutingData.firstSelectedReadout_family`. -/
@[simp] theorem Basis26.RoutingData.fourthSelectedReadout_family
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (selected : data.FourthQtStaticIndex) :
    data.fourthSelectedReadout (data.fourthSelectedFamily selected) =
      Pi.single selected 1 := by
  classical
  funext target
  rcases selected with q | gamma
  · rcases target with q' | gamma'
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup (data.fourthGenuineSelectedIndex q))
          (data.fourthGenuineSelectedIndex q') = _
      rw [Module.Basis.repr_self_apply]
      by_cases hq : q = q'
      · subst q'
        simp
      · have hindex :
            data.fourthGenuineSelectedIndex q ≠
              data.fourthGenuineSelectedIndex q' :=
          fun h => hq (data.fourthGenuineSelectedIndex_injective h)
        simp [hq, hindex]
    · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
              A hnormal hUsup (data.fourthGenuineSelectedIndex q))
            (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma')) = _
      rw [data.finalPureLeftAmbientReadout_fourthGenuineSelectedAtom q]
      simp
  · rcases target with q' | gamma'
    · change ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr
          (data.fourthGenuineSelectedGammaRow gamma)
          (data.fourthGenuineSelectedIndex q') = _
      rw [Basis26.RoutingData.fourthGenuineSelectedGammaRow,
        selectedCorrection_repr_eq_zero _ _
          data.fourthGenuineSelectedIndex_injective]
      simp
    · change Basis26.finalPureLeftAmbientReadout A hnormal hUsup
            (Basis26.source A hPairDis).finePartition
            (data.fourthGenuineSelectedGammaRow gamma)
            (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma')) = _
      rw [Basis26.RoutingData.fourthGenuineSelectedGammaRow,
        map_selectedCorrection _ _ _ _
          (fun s => data.finalPureLeftAmbientReadout_fourthGenuineSelectedAtom s),
        Basis26.finalPureLeftAmbientReadout_vector]
      by_cases hgamma : gamma = gamma'
      · subst gamma'
        simp
      · have hcast :
            Fin.cast data.countsMatch.gamma_eq gamma ≠
              Fin.cast data.countsMatch.gamma_eq gamma' :=
          fun h => hgamma ((Fin.cast_injective data.countsMatch.gamma_eq) h)
        simp [hgamma, hcast]

/-! ### Linear independence

Membership of the bare selected atoms in `M₄`'s row space (`hQmem`) is not claimed: eq. (26)
supplies only sheared generators at four of the five atomic slots and at `Γ` (see
`Grassmann.Pseudorandom.Basis26.FourthRow.Space`). A family satisfying `hQmem`, `hQlive` and
`hQtheta` together is given by `Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular`. -/

/-- The selected row-4 static family is linearly independent, since its readout is the
identity matrix (`fourthSelectedReadout_family`). -/
theorem Basis26.RoutingData.fourthSelectedFamily_linearIndependent
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {hi : 0 < i}
    {hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex] :
    LinearIndependent F2 data.fourthSelectedFamily := by
  apply LinearIndependent.of_comp data.fourthSelectedReadout
  have hfamily :
      data.fourthSelectedReadout ∘ data.fourthSelectedFamily =
        Pi.basisFun F2 data.FourthQtStaticIndex := by
    funext selected
    simp [Pi.basisFun_apply]
  rw [hfamily]
  exact (Pi.basisFun F2 data.FourthQtStaticIndex).linearIndependent

end Grassmann.Pseudorandom
