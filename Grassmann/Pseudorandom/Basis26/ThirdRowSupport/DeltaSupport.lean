import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaGenerators

/-!
# Third-row private-Delta support

In the basis-(26) construction of Khot–Minzer–Safra (ECCC TR18-006), the Section 5.2 generating
family of the twice-quotiented third rowspace has equal readouts on the P and Q copies of each
private Delta coordinate (`Basis26.Source.thirdQuotient_pDelta_eq_qDelta`).  Since the quotient
kernels contribute to neither coordinate, the same equality holds on every vector of the
original third rowspace `Basis26.PhysicalRowSpace A 2`
(`Basis26.Source.thirdRow_pDelta_eq_qDelta`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- On the twice-quotiented third rowspace `Basis26.TripleQuotientRowSpace A 2`, the readouts on
the P and Q copies of each private Delta coordinate agree. -/
theorem Basis26.Source.thirdQuotient_pDelta_eq_qDelta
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
    (x : Basis26.TripleQuotientRowSpace A 2)
    (delta : Fin source.deltaTailCount) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta) x.1 =
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta) x.1 := by
  have hxspan : x.1 ∈ Submodule.span F2
      (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
        A U)) := by
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
      A hUsup]
    exact x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro _ ⟨j, rfl⟩
    rcases j with a | (mixed | (pureLeft | pureRight))
    · exact source.thirdRowA_pDelta_eq_qDelta A hnormal hUsup delta a
    · exact source.thirdRowMixed_pDelta_eq_qDelta A hnormal hUsup delta mixed
    · exact source.thirdRowPureLeft_pDelta_eq_qDelta
        A hnormal hUsup delta pureLeft
    · exact source.thirdRowPureRight_pDelta_eq_qDelta
        A hnormal hUsup delta pureRight
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

/-- TR18-006 equation (26): every vector of the third rowspace `Basis26.PhysicalRowSpace A 2`
has equal basis-(26) coefficients on the P and Q copies (`pDeltaStaticIndex`,
`qDeltaStaticIndex`) of each private Delta coordinate. -/
theorem Basis26.Source.thirdRow_pDelta_eq_qDelta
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
    (x : Basis26.PhysicalRowSpace A 2)
    (delta : Fin source.deltaTailCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.pDeltaStaticIndex A delta)) =
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.qDeltaStaticIndex A delta)) := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  let coords := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1
  let fullCoords :=
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1
  have hp := source.ambientPrivateDeltaReadout_ignoresKernelBlocks
    A hnormal hUsup coords (Sum.inl delta)
  have hq := source.ambientPrivateDeltaReadout_ignoresKernelBlocks
    A hnormal hUsup coords (Sum.inr delta)
  change source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta) coords =
    source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta) coords
  calc
    source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta) coords =
        source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := hp
    _ = source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := by
      rw [show fullCoords =
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (Basis26.toTripleQuotient A 2 x).1 by
        exact Basis26.physical_fullVariableCoordinates A hnormal hUsup 2 x]
      simpa [Basis26.Source.thirdQuotientPrivateDeltaReadout,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain] using
        source.thirdQuotient_pDelta_eq_qDelta
          A hnormal hUsup (Basis26.toTripleQuotient A 2 x) delta
    _ = source.ambientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta) coords :=
      hq.symm

end Grassmann.Pseudorandom
