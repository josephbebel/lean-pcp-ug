import Grassmann.Pseudorandom.Basis26.Private.LiveCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PrivateStaticSupport

/-!
# Third-row private live support (the three duplicated live blocks)

Part of the proof of display (26) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), for the line
`M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w`. The basis-(26) coordinates split into *live* ones
(the variables of the `K` blocks that §7 Fourier-expands) and *static* ones (held fixed). The
matched `p`/`q` index has three live blocks: `Δ₀'` (of size `|Ψ₇a| = |Δ₀'|`, from the Step 2
split of §5.5), its complement `Δ₀''` in `Δ₀` (size `d0Right`), and `Δ₁` (Lemma A.3). Each has a
`P` copy (`p`) and a `Q` copy (`q`); a `Basis26.Source.LivePQSlot` names one position in these
blocks. This file proves the `pᵢ + qᵢ` part of the `M₃` line at a live slot: every vector of the
third rowspace has equal coefficients on the P and Q copies of each such coordinate
(`Basis26.Source.thirdRow_privateLiveP_eq_privateLiveQ_physical`). The module
`Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PrivateStaticSupport` proves the same statement
at the three private *static* blocks `Δ_[2:m]`, `Ω₁`, `Ω₂` by the same four-class argument.

The four generator classes of the `M₃` family behave as follows at a live
`P`/`Q` slot:

* the `A` generators (the form-(18) `a` variables) land in the other live block
  (`Sum.inr (Sum.inl ·)`, the `σ`-free (*clean*) `K₃` `A`/`Y`/`Z` coordinates; see
  `Basis26.Source.cleanAAtomCoordinates` and
  `Basis26.Source.a4AtomCoordinates`), so both live `P`/`Q` readouts vanish;
* the mixed generators are the matched `p+q` diagonals, handled by
  `Basis26.Source.mixedDiagonal_privateLive_eq`;
* the pure-left (`u`) and pure-right (`w`) generators, and both quotient-kernel blocks (the
  `r` rows of `M₁ ∩ M₂ ∩ M₃` and the `g` rows of the fourwise intersection),
  go to *static* coordinates (`Sum.inl ·`), so again both live readouts
  vanish.

The statement on the rowspace with the two §5.1 quotients applied follows by span induction,
and the kernel blocks are then added back.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Readouts at a general private live slot -/

/-- The linear functional reading the basis-(26) live coordinate `Sum.inr (Sum.inr c)` (one copy
of a matched private live coordinate) from original ambient coordinates.  Live analogue of
`Basis26.Source.ambientStaticReadout`, which reads a static coordinate. -/
noncomputable def Basis26.Source.ambientPrivateLiveReadout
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
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    ((((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) →ₗ[F2] F2) :=
  (Finsupp.lapply (Sum.inr (Sum.inr c))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
        A hnormal hUsup source.finePartition).toLinearMap)

/-! ### Quotient-kernel atoms at a live slot -/

/-- No matched private live copy receives a first-three quotient-kernel atom:
the atom goes to a static coordinate. -/
theorem Basis26.Source.firstKernelAtom_privateLive_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inr (Sum.inr c)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := rfl
  rw [hroute, Finsupp.single_apply, ite_eq_right (by simp)]

/-- No matched private live copy receives a fourwise quotient-kernel atom. -/
theorem Basis26.Source.fourwiseKernelAtom_privateLive_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inr (Sum.inr c)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := rfl
  rw [hroute, Finsupp.single_apply, ite_eq_right (by simp)]

/-- A live private readout vanishes on both quotient-kernel blocks, hence factors
through the full-variable coordinates.  Live analogue of
`Basis26.Source.ambientStaticReadout_ignoresKernelBlocks`; the two kernel
hypotheses of that lemma are `firstKernelAtom_privateLive_eq_zero` and
`fourwiseKernelAtom_privateLive_eq_zero`. -/
theorem Basis26.Source.ambientPrivateLiveReadout_ignoresKernelBlocks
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
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count)
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2)) :
    source.ambientPrivateLiveReadout A hnormal hUsup c coords =
      source.ambientPrivateLiveReadout A hnormal hUsup c
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) := by
  classical
  let Old := NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
  let FirstKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let FourwiseKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  unfold Basis26.Source.ambientPrivateLiveReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  induction coords using Finsupp.induction with
  | zero => simp
  | single_add j a coords hj ha ih =>
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
                A hnormal hUsup source.finePartition (Finsupp.single j a))
              (Sum.inr (Sum.inr c)) =
            source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
                A hnormal hUsup source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                    ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                      (Finsupp.single j a)).1)).1))
              (Sum.inr (Sum.inr c)) := by
        rcases j with (j | firstKernel) | fourwiseKernel
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inl j)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 =
                Finsupp.single j a := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq]
          rw [hproj]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            Basis26.extendByKernelBlocks_apply_fullVariables]
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq,
              Sum.inr_ne_inl, Sum.inl_ne_inr, ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
          exact source.firstKernelAtom_privateLive_eq_zero A firstKernel a c
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inr fourwiseKernel) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inr_ne_inl, Sum.inl_ne_inr,
              ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
          exact source.fourwiseKernelAtom_privateLive_eq_zero A fourwiseKernel a c
      simpa only [map_add, Prod.fst_add, Finsupp.embDomain_add,
        Finsupp.add_apply, Finsupp.lapply_apply] using
          congrArg₂ (fun p q : F2 => p + q) hatom ih

/-! ### The `A` axis at a live `P`/`Q` slot -/

/-- **Every matched live `P`/`Q` coordinate vanishes on the image of the `A` axis.**  Live
analogue of `Basis26.Source.fullBasis26_aAxis_static_eq_zero`.

By `Basis26.Source.cleanAAtomCoordinates` and `Basis26.Source.a4AtomCoordinates` every `A`
atom has a single coordinate of the form `Sum.inr (Sum.inl ·)`, i.e. a clean `K₃` `A`/`Y`/`Z`
coordinate, never one of the matched `P`/`Q` copies `Sum.inr (Sum.inr ·)`. -/
theorem Basis26.Source.fullBasis26_aAxis_livePQ_eq_zero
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
    (a : NormalForm.BlockCount.AIndex U →₀ F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.fullAAxisMap A U a)))
        (Sum.inr (Sum.inr c)) = 0 := by
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  rw [Finsupp.embDomain_eq_mapDomain]
  let S := source.sharedA2
  let b := S.aCoordinateBasis A hnormal hUsup
  let readLive : (NormalForm.BlockCount.AIndex U →₀ F2) →ₗ[F2] F2 :=
    (Finsupp.lapply (Sum.inr (Sum.inr c))).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (Function.Embedding.inl.trans Function.Embedding.inl)).comp
          ((S.fullA7SimultaneousCoordinateEquiv
            source.finePartition).toLinearMap.comp
            ((S.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition).toLinearMap.comp
              (Basis26.fullAAxisMap A U)))))
  change readLive a = 0
  have ha :
      a = ∑ j, (b.repr a j) • AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j := by
    calc
      a = ∑ j, (b.repr a j) • b j := (b.sum_repr a).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show b j = AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j by
          simp [b, S, FinePartition.SevenBlockData.aCoordinateBasis]]
  rw [ha, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  suffices readLive (AppendixA2.aFamily S.a1 S.a2 S.a3 S.a4 j) = 0 by
    rw [this, smul_zero]
  rcases j with clean | a4
  · have hcoordinates := source.cleanAAtomCoordinates A hnormal hUsup clean
    have hlive := congrArg (fun x => x (Sum.inr (Sum.inr c))) hcoordinates
    rw [Finsupp.single_eq_of_ne (by simp)] at hlive
    simpa [readLive, S, Finsupp.lapply_apply] using hlive
  · have hcoordinates := source.a4AtomCoordinates A hnormal hUsup a4
    have hlive := congrArg (fun x => x (Sum.inr (Sum.inr c))) hcoordinates
    rw [Finsupp.single_eq_of_ne (by simp)] at hlive
    simpa [readLive, S, AppendixA2.aFamily, Finsupp.lapply_apply] using hlive

/-! ### Pure-left and pure-right atoms at a live slot -/

/-- A pure-left `P` atom has zero coefficient on every matched live copy: it
goes to the static `Γ`/`Γ̄` blocks. -/
theorem Basis26.Source.pureLeftAtom_privateLive_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inr (Sum.inr c)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inr (Sum.inr c)) = 0
    rw [Finsupp.single_apply, ite_eq_right (by simp)]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inr (Sum.inr c)) = 0
    rw [Finsupp.single_apply, ite_eq_right (by simp)]

/-- A pure-right `Q` atom has zero coefficient on every matched live copy: it
goes to the static pure-right block. -/
theorem Basis26.Source.pureRightAtom_privateLive_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inr (Sum.inr c)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  simp [Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

/-! ### The pure-left axis at a general private live slot -/

/-- The linear functional reading the live coordinate `Sum.inr (Sum.inr c)` of a full-variable
coefficient vector after the Lemma A.2 coordinate change and both `A₇` coordinate changes of
§5.5 Step 2, before the Step 3 shear of `A₁₁`.  Live analogue of
`Basis26.Source.privateStaticReadout`. -/
noncomputable def Basis26.Source.privateLiveReadout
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
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inr (Sum.inr c))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- A pure-left (`u`) coefficient vector has zero live private readout `privateLiveReadout`,
that is, before the Step 3 shear of `A₁₁`. -/
theorem Basis26.Source.pureLeftAxis_privateLive_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.privateLiveReadout A hnormal hUsup c
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [ih, add_eq_zero_iff_eq_neg]
      rw [Basis26.Source.privateLiveReadout]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        FinePartition.SevenBlockData.fullA7CoordinateEquiv,
        LinearEquiv.trans_apply,
        Basis26.PureLeft.matchedA2_single A hnormal hUsup,
        Basis26.PureLeft.simultaneousA7_single, Finsupp.mapDomain_single]
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
          (Sum.inr (Sum.inr c)) = -0
      rw [source.pureLeftAtom_privateLive_eq_zero A u a c, neg_zero]

/-- The image of a pure-left vector under the complete Step 3 shear of `A₁₁` has zero live
private readout. -/
theorem Basis26.Source.shearedPureLeft_privateLive_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.privateLiveReadout A hnormal hUsup c
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.pureLeftAxis_privateLive_eq_zero A hnormal hUsup]

/-- A pure-left atom has zero matched-live coefficient after the complete
basis-(26) transform. -/
theorem Basis26.Source.pureLeftAxisAtom_privateLive_eq_zero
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inr (Sum.inr c)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (Finsupp.single u a) by
    simp [FinePartition.A11.AmbientShear.pureLeftAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition
    (FinePartition.A11.AmbientShear.fineA11AmbientShear A source.finePartition
      (Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a))
  change source.simultaneousStaticLiveCoordinateEquiv A
      (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
        A source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y))
      (Sum.inr (Sum.inr c)) = 0
  have hrefine :
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) y) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition y) := by
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b y hj hb ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [hrefine, Finsupp.embDomain_eq_mapDomain]
  have hs := source.shearedPureLeft_privateLive_eq_zero
    A hnormal hUsup (Finsupp.single u a) c
  rw [Basis26.Source.privateLiveReadout] at hs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at hs
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hs
  exact hs

/-- A pure-right axis atom has zero matched-live coefficient. -/
theorem Basis26.Source.pureRightAxisAtom_privateLive_eq_zero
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
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
                A U w))) a))
        (Sum.inr (Sum.inr c)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) a =
      Basis26.fullPureRightAxisMap A U (Finsupp.single w a) by
    ext j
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
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight]
  rw [Finsupp.embDomain_single,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (extendFinsuppLinearEquivByTwoKernelBlocks
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition)
          (Finsupp.single
            (Sum.inl (Sum.inl
              (source.sharedA2.pureRightA7Index source.finePartition w))) a))
        (Sum.inr (Sum.inr c)) = 0
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
    Finsupp.embDomain_single]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inr (Sum.inr c)) = 0
  exact source.pureRightAtom_privateLive_eq_zero A w a c

/-! ### The quotient-level live readout -/

/-- The linear functional reading the live coordinate `Sum.inr (Sum.inr c)` of a vector of the
ambient space with the two §5.1 quotients applied, through its `NormalForm.firstThreeBasis`
coordinates.  Live analogue of `Basis26.Source.thirdQuotientPrivateStaticReadout`. -/
noncomputable def Basis26.Source.thirdQuotientPrivateLiveReadout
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
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.ambientPrivateLiveReadout A hnormal hUsup c).comp
    ((Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap)

/-- Evaluates a quotient live readout in the original ambient coordinates. -/
theorem Basis26.Source.thirdQuotientPrivateLiveReadout_apply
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
    (c : CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count)
    (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup c x =
      source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr x)))
        (Sum.inr (Sum.inr c)) := by
  rfl

/-! ### The four third-row generator classes, at a live slot -/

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

/-- The `A` generators of the third rowspace have zero, hence equal, readouts on the two
matched live copies. -/
theorem Basis26.Source.thirdRowA_privateLive_eq
    (slot : source.LivePQSlot)
    (a : NormalForm.BlockCount.AIndex U) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privatePLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a)) =
      source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privateQLiveIndex slot)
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
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
  rw [hrepr]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hp := source.fullBasis26_aAxis_livePQ_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.privatePLiveIndex slot)
  have hq := source.fullBasis26_aAxis_livePQ_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.privateQLiveIndex slot)
  rw [show Basis26.fullAAxisMap A U (Finsupp.single a 1) =
      Finsupp.single (Basis26.FullAIndex A U a) 1 by
    simp [Basis26.fullAAxisMap]] at hp hq
  rw [hp, hq]

/-- The mixed third-row generators are the matched `p+q` diagonals, which by
`mixedDiagonal_privateLive_eq` read equally on the two matched live copies. -/
theorem Basis26.Source.thirdRowMixed_privateLive_eq
    (slot : source.LivePQSlot)
    (mixed : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privatePLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) =
      source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privateQLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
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
  have hdiag := source.mixedDiagonal_privateLive_eq A hnormal hUsup
    (Finsupp.single mixed 1) slot
  rw [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    Finsupp.embDomain_eq_mapDomain]
  exact hdiag

/-- The pure-left third-row generators have equal (zero) readouts on the two matched live
copies. -/
theorem Basis26.Source.thirdRowPureLeft_privateLive_eq
    (slot : source.LivePQSlot)
    (pureLeft : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privatePLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) =
      source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privateQLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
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
  have hp := source.pureLeftAxisAtom_privateLive_eq_zero
    A hnormal hUsup pureLeft 1 (source.privatePLiveIndex slot)
  have hq := source.pureLeftAxisAtom_privateLive_eq_zero
    A hnormal hUsup pureLeft 1 (source.privateQLiveIndex slot)
  rw [hp, hq]

/-- The pure-right third-row generators have equal (zero) readouts on the two matched live
copies. -/
theorem Basis26.Source.thirdRowPureRight_privateLive_eq
    (slot : source.LivePQSlot)
    (pureRight : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privatePLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) =
      source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privateQLiveIndex slot)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateLiveReadout_apply]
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
  have hp := source.pureRightAxisAtom_privateLive_eq_zero
    A hnormal hUsup pureRight 1 (source.privatePLiveIndex slot)
  have hq := source.pureRightAxisAtom_privateLive_eq_zero
    A hnormal hUsup pureRight 1 (source.privateQLiveIndex slot)
  rw [hp, hq]

/-! ### The span induction and the statement on the original rowspace -/

/-- On the third rowspace with the two §5.1 quotients applied,
`Basis26.TripleQuotientRowSpace A 2`, the readouts on the P and Q copies of any matched live
coordinate agree. -/
theorem Basis26.Source.thirdQuotient_privateLiveP_eq_privateLiveQ
    (x : Basis26.TripleQuotientRowSpace A 2)
    (slot : source.LivePQSlot) :
    source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privatePLiveIndex slot) x.1 =
      source.thirdQuotientPrivateLiveReadout A hnormal hUsup
        (source.privateQLiveIndex slot) x.1 := by
  have hxspan : x.1 ∈ Submodule.span F2
      (Set.range (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
        A U)) := by
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq
      A hUsup]
    exact x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro _ ⟨j, rfl⟩
    rcases j with a | (mixed | (pureLeft | pureRight))
    · exact source.thirdRowA_privateLive_eq A hnormal hUsup slot a
    · exact source.thirdRowMixed_privateLive_eq A hnormal hUsup slot mixed
    · exact source.thirdRowPureLeft_privateLive_eq
        A hnormal hUsup slot pureLeft
    · exact source.thirdRowPureRight_privateLive_eq
        A hnormal hUsup slot pureRight
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

/-- TR18-006 equation (26), live half: every vector of the third rowspace
`Basis26.PhysicalRowSpace A 2` has equal basis-(26) coefficients on the P and Q copies of every
`Δ₀'`/`Δ₀''`/`Δ₁` coordinate. -/
theorem Basis26.Source.thirdRow_privateLiveP_eq_privateLiveQ_physical
    (x : Basis26.PhysicalRowSpace A 2)
    (slot : source.LivePQSlot) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) =
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inr (Sum.inr (source.privateQLiveIndex slot))) := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  let coords := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1
  let fullCoords :=
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1
  have hp := source.ambientPrivateLiveReadout_ignoresKernelBlocks
    A hnormal hUsup (source.privatePLiveIndex slot) coords
  have hq := source.ambientPrivateLiveReadout_ignoresKernelBlocks
    A hnormal hUsup (source.privateQLiveIndex slot) coords
  change source.ambientPrivateLiveReadout A hnormal hUsup
      (source.privatePLiveIndex slot) coords =
    source.ambientPrivateLiveReadout A hnormal hUsup
      (source.privateQLiveIndex slot) coords
  calc
    source.ambientPrivateLiveReadout A hnormal hUsup
          (source.privatePLiveIndex slot) coords =
        source.ambientPrivateLiveReadout A hnormal hUsup
          (source.privatePLiveIndex slot)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := hp
    _ = source.ambientPrivateLiveReadout A hnormal hUsup
          (source.privateQLiveIndex slot)
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            fullCoords) := by
      rw [show fullCoords =
          (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
            (Basis26.toTripleQuotient A 2 x).1 by
        exact Basis26.physical_fullVariableCoordinates A hnormal hUsup 2 x]
      simpa [Basis26.Source.thirdQuotientPrivateLiveReadout,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply, Finsupp.embDomain_eq_mapDomain] using
        source.thirdQuotient_privateLiveP_eq_privateLiveQ
          A hnormal hUsup (Basis26.toTripleQuotient A 2 x) slot
    _ = source.ambientPrivateLiveReadout A hnormal hUsup
          (source.privateQLiveIndex slot) coords := hq.symm

end Grassmann.Pseudorandom
