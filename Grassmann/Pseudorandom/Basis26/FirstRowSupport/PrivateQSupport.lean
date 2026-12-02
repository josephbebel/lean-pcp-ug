import Grassmann.Pseudorandom.Basis26.FirstRowSupport.OuterA11Atoms
import Grassmann.Pseudorandom.Basis26.Private.StaticPQAtoms

/-!
# First-row support away from a general private `Q` static slot

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), `Basis26.Source.firstRow_qDelta_eq_zero` says
that every vector of M₁'s rowspace has zero basis-(26) coordinate on the `Q` copy of
`Delta_[2:m]`.  The `M₁` dependency claim in the proof of Lemma 7.2 ("λ₁ does not depend on
`q_{Ω₁∪Ω₂}` and `w`") needs the same statement at every private static `Q` slot, i.e. also on
the `Q` copies of `Ω₁` and `Ω₂`; this file proves it (`Basis26.Source.firstRow_privateQ_eq_zero`).

The `Ω` slots are handled atom by atom. The corresponding statement for a private `P` slot is
false for the `p`-axis atom (`privatePStaticBasis_eq_pAxisVector` exhibits the `p` axis as a
private `P`-static basis atom), so only the `Q` copy is treated.

The six atom types of the `M₁` block (`Basis26.isFirstRowVariable` holds precisely on
`{v, p, u, y}`, plus the two quotient-kernel blocks) are covered as follows:

| atom | `Δ`-`Q` slot | `Ω₁`/`Ω₂`-`Q` slots |
|---|---|---|
| `v` | `vAtom_qDelta_eq_zero` | `vAtom_qOmega_eq_zero` (this file) |
| `p` | `pAxisAtom_qDelta_eq_zero` | `pAxisAtom_qOmega_eq_zero` |
| `u` | `pureLeftAxisAtom_privateStatic_eq_zero` | (same, general slot) |
| `y` | `yAxisAtom_qDelta_eq_zero` | `yAxisAtom_qOmega_eq_zero` |
| first kernel | `firstKernelAtom_privateStatic_eq_zero` | (same, general slot) |
| fourwise kernel | `fourwiseKernelAtom_privateStatic_eq_zero` | (same, general slot) |

The tied `Q`-`Ω₂` atom and the pure-right `w` atom are not in the `M₁` block
(`isFirstRowVariable` is false on `a, q, w, z`). This matters: the tied `Q`-`Ω₂` atom has a
nonzero `Ω₂`-`Q` coefficient (see `qOmegaTwoAtom_qOmegaOne_eq_zero`), so the same statement
for the `M₂` block would be false.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A common-`V` atom has zero `Q`-`Ω` coefficient.  The `Ω` sibling of
`Basis26.Source.vAtom_qDelta_eq_zero`. -/
theorem Basis26.Source.vAtom_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  let vFin := Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl v
  let staticV : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr vFin)))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) =
        Sum.inl staticV := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  rcases omega with omega | omega <;>
    simp [staticV, Basis26.Source.qOmegaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]

/-! ## The three `Q`-slot atom laws, general slot -/

/-- A common-`V` atom has zero coefficient on every private `Q` static
slot. -/
theorem Basis26.Source.vAtom_privateQ_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (source.privateQStaticIndex A slot)) = 0 := by
  rcases slot with (delta | omega) | omega
  · exact source.vAtom_qDelta_eq_zero A v a delta
  · exact source.vAtom_qOmega_eq_zero A v a (Sum.inl omega)
  · exact source.vAtom_qOmega_eq_zero A v a (Sum.inr omega)

/-- An original `P`-axis atom has zero coefficient on every private `Q` static
slot.  (Its private `P` static coefficients are nonzero.) -/
theorem Basis26.Source.pAxisAtom_privateQ_eq_zero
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
    (p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A)
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullPIndex A U p))) a))
        (Sum.inl (source.privateQStaticIndex A slot)) = 0 := by
  rcases slot with (delta | omega) | omega
  · exact source.pAxisAtom_qDelta_eq_zero A hnormal hUsup p a delta
  · exact source.pAxisAtom_qOmega_eq_zero A hnormal hUsup p a (Sum.inl omega)
  · exact source.pAxisAtom_qOmega_eq_zero A hnormal hUsup p a (Sum.inr omega)

/-- An original `Y`-axis atom has zero coefficient on every private `Q` static
slot. -/
theorem Basis26.Source.yAxisAtom_privateQ_eq_zero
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
    (y : NormalForm.BlockCount.YIndex A) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullYIndex A U y))) a))
        (Sum.inl (source.privateQStaticIndex A slot)) = 0 := by
  rcases slot with (delta | omega) | omega
  · exact source.yAxisAtom_qDelta_eq_zero A hnormal hUsup y a delta
  · exact source.yAxisAtom_qOmega_eq_zero A hnormal hUsup y a (Sum.inl omega)
  · exact source.yAxisAtom_qOmega_eq_zero A hnormal hUsup y a (Sum.inr omega)

/-! ## The `M₁` support statement -/

/-- TR18-006, proof of Lemma 7.2 ("λ₁ does not depend on `q_{Ω₁∪Ω₂}`"), first half.
Every vector of M₁'s rowspace has zero basis-(26) coordinate on the simultaneous static `Q`
copy of any private block (`Delta_[2:m]`, `Ω₁`, `Ω₂`).

This is the general-slot version of `Basis26.Source.firstRow_qDelta_eq_zero`, proved atom by
atom (see the module docstring). -/
theorem Basis26.Source.firstRow_privateQ_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.privateQStaticIndex A slot)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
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
        exact source.vAtom_privateQ_eq_zero A v 1 slot
      · exact source.pAxisAtom_privateQ_eq_zero A hnormal hUsup p 1 slot
      · exact source.pureLeftAxisAtom_privateStatic_eq_zero
          A hnormal hUsup u 1 (Sum.inr slot)
      · exact False.elim hj
      · exact False.elim hj
      · exact source.yAxisAtom_privateQ_eq_zero A hnormal hUsup y 1 slot
      · exact False.elim hj
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_privateStatic_eq_zero
        A firstKernel 1 (Sum.inr slot)
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_privateStatic_eq_zero
        A fourwiseKernel 1 (Sum.inr slot)
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
