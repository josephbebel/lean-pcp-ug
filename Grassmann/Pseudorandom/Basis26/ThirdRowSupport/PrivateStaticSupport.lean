import Grassmann.Pseudorandom.Basis26.Private.StaticPQAtoms

/-!
# Third-row private static support (the three duplicated static blocks)

In the basis-(26) construction of Khot–Minzer–Safra (ECCC TR18-006),
`Basis26.Source.thirdRow_pDelta_eq_qDelta` proves equation (26) for the `M₃` row at the
`Δ_[2:m]` block.  This file proves the same statement at a general private static slot, i.e.
also at `Ω₁` and `Ω₂`: every vector of the third rowspace has equal coefficients on the P and Q
copies of each private static coordinate (`Basis26.Source.thirdRow_privateP_eq_privateQ_physical`).

The argument is not `Δ`-specific:

* the input for the matched mixed diagonals,
  `Basis26.Source.mixedDiagonal_privateStatic_eq`, is stated at a
  general `CleanKStaticPrivatePQIndex` slot;
* the `A`-axis input `Basis26.Source.fullBasis26_aAxis_static_eq_zero` is
  stated at a general static coordinate;
* the pure-left, pure-right and quotient-kernel vanishing statements of
  `Grassmann.Pseudorandom.Basis26.Private.StaticPQAtoms` are stated at a general slot.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Readouts at a general private static slot -/

/-- The linear functional reading the P copy (`Sum.inl slot`) or the Q copy (`Sum.inr slot`) of
a private static basis-(26) coordinate from original ambient coordinates. -/
noncomputable def Basis26.Source.ambientPrivateStaticReadout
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    ((((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) →ₗ[F2] F2) :=
  source.ambientStaticReadout A hnormal hUsup
    (source.privatePQStaticIndex A slot)

/-- The two quotient-kernel blocks do not affect any private static readout. -/
theorem Basis26.Source.ambientPrivateStaticReadout_ignoresKernelBlocks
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
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.ambientPrivateStaticReadout A hnormal hUsup slot coords =
      source.ambientPrivateStaticReadout A hnormal hUsup slot
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) := by
  unfold Basis26.Source.ambientPrivateStaticReadout
  exact source.ambientStaticReadout_ignoresKernelBlocks
    A hnormal hUsup (source.privatePQStaticIndex A slot)
    (fun firstKernel a =>
      source.firstKernelAtom_privateStatic_eq_zero A firstKernel a slot)
    (fun fourwiseKernel a =>
      source.fourwiseKernelAtom_privateStatic_eq_zero A fourwiseKernel a slot)
    coords

/-- The linear functional reading one copy of a private static coordinate of a vector of the
twice-quotiented ambient, through its `NormalForm.firstThreeBasis` coordinates. -/
noncomputable def Basis26.Source.thirdQuotientPrivateStaticReadout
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.ambientPrivateStaticReadout A hnormal hUsup slot).comp
    ((Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap)

/-- Evaluates a quotient private static readout in the original ambient coordinates. -/
theorem Basis26.Source.thirdQuotientPrivateStaticReadout_apply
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count)
    (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup slot x =
      source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr x)))
        (Sum.inl (source.privatePQStaticIndex A slot)) := by
  rfl

/-! ### The four third-row generator classes -/

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

/-- The `A` generators of the third rowspace have zero, hence equal, private static
readouts. -/
theorem Basis26.Source.thirdRowA_privateStatic_eq
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count)
    (a : NormalForm.BlockCount.AIndex U) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inl slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a)) =
      source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inr slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a)) := by
  let basis := NormalForm.firstThreeBasis A hnormal hPairDis hUsup
  have hrepr :
      basis.repr
          (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
            A U (Sum.inl a)) =
        Finsupp.single (Basis26.FullAIndex A U a) 1 := by
    rw [show
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a) =
        NormalForm.firstThreeBasis A hnormal hPairDis hUsup
          (Basis26.FullAIndex A U a) by
      rw [NormalForm.firstThreeBasis_apply]
      rfl]
    exact basis.repr_self _
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  rw [hrepr]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hp := source.fullBasis26_aAxis_static_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.privatePStaticIndex A slot)
  have hq := source.fullBasis26_aAxis_static_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.privateQStaticIndex A slot)
  rw [show Basis26.fullAAxisMap A U (Finsupp.single a 1) =
      Finsupp.single (Basis26.FullAIndex A U a) 1 by
    simp [Basis26.fullAAxisMap]] at hp hq
  simp only [Basis26.Source.privatePQStaticIndex]
  rw [hp, hq]

/-- The mixed third-row generators are the matched `p+q` diagonals, which by
`mixedDiagonal_privateStatic_eq` read equally on the two copies of every
private static coordinate. -/
theorem Basis26.Source.thirdRowMixed_privateStatic_eq
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count)
    (mixed : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inl slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) =
      source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inr slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  simp only [map_add, (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  have haxis :
    Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable
            A U mixed) 1 +
        Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable
            A U mixed) 1 =
      Basis26.fullPAxisMap A U (Finsupp.single mixed 1) +
        Basis26.fullQAxisMap A U (Finsupp.single mixed 1) := by
    simp [Basis26.fullPAxisMap, Basis26.FullPIndex,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
      Basis26.fullQAxisMap, Basis26.FullQIndex]
  rw [haxis]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hdiag := source.mixedDiagonal_privateStatic_eq A hnormal hUsup
    (Finsupp.single mixed 1) slot
  rw [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    Finsupp.embDomain_eq_mapDomain]
  simp only [Basis26.Source.privatePQStaticIndex]
  exact hdiag

/-- The pure-left third-row generators have equal (zero) readouts on both copies of every private
static coordinate. -/
theorem Basis26.Source.thirdRowPureLeft_privateStatic_eq
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count)
    (pureLeft : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inl slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) =
      source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inr slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  simp only [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.embDomain_single]
  rw [show
    (Function.Embedding.inl.trans Function.Embedding.inl)
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
          A U pureLeft) =
      Sum.inl (Sum.inl
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pureLeft)) by
    rfl]
  have hp := source.pureLeftAxisAtom_privateStatic_eq_zero
    A hnormal hUsup pureLeft 1 (Sum.inl slot)
  have hq := source.pureLeftAxisAtom_privateStatic_eq_zero
    A hnormal hUsup pureLeft 1 (Sum.inr slot)
  rw [hp, hq]

/-- The pure-right third-row generators have equal (zero) readouts on both copies of every
private static coordinate. -/
theorem Basis26.Source.thirdRowPureRight_privateStatic_eq
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count)
    (pureRight : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inl slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) =
      source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inr slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateStaticReadout_apply]
  simp only [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.embDomain_single]
  rw [show
    (Function.Embedding.inl.trans Function.Embedding.inl)
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
          A U pureRight) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
          A U pureRight)) by
    rfl]
  have hp := source.pureRightAxisAtom_privateStatic_eq_zero
    A hnormal hUsup pureRight 1 (Sum.inl slot)
  have hq := source.pureRightAxisAtom_privateStatic_eq_zero
    A hnormal hUsup pureRight 1 (Sum.inr slot)
  rw [hp, hq]

/-! ### The span induction and the statement on the original rowspace -/

/-- On the twice-quotiented third rowspace `Basis26.TripleQuotientRowSpace A 2`, the `P` and `Q`
readouts of any private static coordinate agree. -/
theorem Basis26.Source.thirdQuotient_privateP_eq_privateQ
    (x : Basis26.TripleQuotientRowSpace A 2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inl slot) x.1 =
      source.thirdQuotientPrivateStaticReadout A hnormal hUsup (Sum.inr slot) x.1 := by
  have hxspan : x.1 ∈ Submodule.span F2
      (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
        A U)) := by
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
      A hUsup]
    exact x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro _ ⟨j, rfl⟩
    rcases j with a | (mixed | (pureLeft | pureRight))
    · exact source.thirdRowA_privateStatic_eq A hnormal hUsup slot a
    · exact source.thirdRowMixed_privateStatic_eq A hnormal hUsup slot mixed
    · exact source.thirdRowPureLeft_privateStatic_eq
        A hnormal hUsup slot pureLeft
    · exact source.thirdRowPureRight_privateStatic_eq
        A hnormal hUsup slot pureRight
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

/-- TR18-006 equation (26): every vector of the third rowspace `Basis26.PhysicalRowSpace A 2`
has equal basis-(26) coefficients on the P and Q copies of every private static coordinate. -/
theorem Basis26.Source.thirdRow_privateP_eq_privateQ_physical
    (x : Basis26.PhysicalRowSpace A 2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.privatePStaticIndex A slot)) =
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.privateQStaticIndex A slot)) := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  let coords := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1
  let fullCoords :=
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1
  have hp := source.ambientPrivateStaticReadout_ignoresKernelBlocks
    A hnormal hUsup coords (Sum.inl slot)
  have hq := source.ambientPrivateStaticReadout_ignoresKernelBlocks
    A hnormal hUsup coords (Sum.inr slot)
  change source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inl slot) coords =
    source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inr slot) coords
  calc
    source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inl slot) coords =
        source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inl slot)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := hp
    _ = source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inr slot)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := by
      rw [show fullCoords =
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (Basis26.toTripleQuotient A 2 x).1 by
        exact Basis26.physical_fullVariableCoordinates A hnormal hUsup 2 x]
      simpa [Basis26.Source.thirdQuotientPrivateStaticReadout,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain] using
        source.thirdQuotient_privateP_eq_privateQ
          A hnormal hUsup (Basis26.toTripleQuotient A 2 x) slot
    _ = source.ambientPrivateStaticReadout A hnormal hUsup (Sum.inr slot) coords :=
      hq.symm

end Grassmann.Pseudorandom
