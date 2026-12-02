import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Basis26.Private.StaticPQAtoms

/-!
# Second-row support away from a private `P` static slot

Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Lemma 7.3 ("λ₂ does not depend on `r(4)\r(2)`, `u_Γ`, `p_{Ω₁∪Ω₂}`") needs:
every vector of the row space of `M₂` has zero basis-(26) coordinate on the `P` copy (the
static `p` coordinates) of each private block `Δ_{[2:m]}`, `Ω₁`, `Ω₂`. A static block is
*private* to one factor of `Term₂` in (30) when only that factor reads it; these blocks are read
by `M₄` and not by `M₂`. The `Δ_{[2:m]}` case is
`Basis26.Source.secondRow_pDelta_eq_zero`; this file proves the statement for every private
`P` slot (`Basis26.Source.secondRow_privateP_eq_zero`).

This is the `M₂`/`P` counterpart of `Basis26.Source.firstRow_privateQ_eq_zero`. The two `Ω`
slots are handled atom by atom rather than by transport from the `Δ` slot, because the
analogous statement for `Q` slots is false (see below).

Equation (26) of the paper reads `M₂x = g, r(2), v, q, w, z`, so the `M₂` block
(`Basis26.isSecondRowVariable` holds exactly on `{v, q, w, z}`, plus the two quotient-kernel
blocks) is covered as follows:

| atom | `Δ`-`P` slot | `Ω₁`/`Ω₂`-`P` slots |
|---|---|---|
| `v` | `vAtom_pDelta_eq_zero` | `vAtom_privateP_eq_zero` (this file) |
| `q` | `qAxisAtom_pDelta_eq_zero` | `qAxisAtom_privateP_eq_zero` (this file) |
| `w` | `pureRightAxisAtom_privateStatic_eq_zero` | (same, general slot) |
| `z` | `zAxisAtom_pDelta_eq_zero` | `zAxisAtom_privateP_eq_zero` (this file) |
| first kernel | `firstKernelAtom_privateStatic_eq_zero` | (same, general slot) |
| fourwise kernel | `fourwiseKernelAtom_privateStatic_eq_zero` | (same, general slot) |

Only the `P` copy is claimed. The corresponding statement for `Q` copies fails for the `M₂`
block: `M₂` reads `q` by eq. (26), and the tied `Q`-`Ω₂` atom keeps its own `Ω₂`-`Q`
coefficient (see `Basis26.Source.qOmegaTwoAtom_qOmegaOne_eq_zero`). The routed `Q` atoms
(`Basis26.routedQSource`) never land in a `P` block, which is `Basis26.routedQ_ne_privateP`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ## The routed `Q` source misses every private `P` block -/

/-- A routed `q`-copy coordinate (`Basis26.routedQSource`) never lands in any private `P` static
block. -/
theorem Basis26.routedQ_ne_privateP
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (q : Basis26.RoutedQSourceIndex w psi7a d0Right delta1 deltaTail omega1
      omega2)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) ≠
      Sum.inl (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b slot) := by
  rcases q with ((q0 | q0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | pureRight <;>
    rcases slot with (d | o1) | o2 <;>
    simp [Basis26.routedQSource, Eq29.routedResidualAtomEquiv,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex,
      cleanKStaticOmega1PIndex, cleanKStaticOmega2PIndex]

/-! ## The four `M₂` atom families at a general private `P` slot -/

/-- Every matched `q`-head atom (a basis vector at a matched `q` coordinate after the A₇ change)
has zero coefficient on every private `P` static slot. -/
theorem Basis26.Source.qHead_privateP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7QHeadIndex source.finePartition) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) =
        source.simultaneousOriginalQIndex A (Sum.inl j) := by
    rcases j with deltaZero | nonDelta <;> rfl
  rw [hindex]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl j))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q] at hroute
  rw [hroute]
  let atom :=
    Eq29.routedResidualAtomEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
      source.a7Rank source.a7ComplementCount source.delta1Count
      source.deltaTailCount source.omega1Count source.omega2Count
      (Basis26.routedQSource
        (source.simultaneousQRoutingEquiv A (Sum.inl j)))
  have hatom : atom ≠ Sum.inl (source.privatePStaticIndex A slot) := by
    exact Basis26.routedQ_ne_privateP
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
      source.a7Rank source.a7ComplementCount source.delta1Count
      source.deltaTailCount source.omega1Count source.omega2Count
      (source.simultaneousQRoutingEquiv A (Sum.inl j)) slot
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.privatePStaticIndex A slot) hatom))

/-- Every vector on the matched `q`-head coordinates has zero private `P` coefficient. -/
theorem Basis26.Source.qHeadCoordinates_privateP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.a7QHeadIndex source.finePartition →₀ F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) q)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  induction q using Finsupp.induction with
  | zero => simp
  | single_add j a q hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.qHead_privateP_eq_zero A j a slot, ih, zero_add]

/-- A `Q`-axis atom has zero private `P` coefficient after the full basis-(26) coordinate
change followed by the static/live coordinate equivalence. -/
theorem Basis26.Source.qAxisAtom_privateP_eq_zero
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
    (q : NormalForm.BlockCount.CoreQIndex A) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullQIndex A U q))) a))
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullQIndex A U q) a =
      Basis26.fullQAxisMap A U (Finsupp.single q a) by
    ext j
    simp [Basis26.fullQAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
    LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  exact source.qHeadCoordinates_privateP_eq_zero A
    (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
      (Finsupp.single q a)) slot

/-- A basis vector at a common `v` coordinate has zero coefficient on every private `P` static
slot. -/
theorem Basis26.Source.vAtom_privateP_eq_zero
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
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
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
  rcases slot with (d | o1) | o2 <;>
    simp [staticV, Basis26.Source.privatePStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex,
      cleanKStaticOmega1PIndex, cleanKStaticOmega2PIndex]

/-- Every basis vector at a `z` coordinate after the A₇ change has zero coefficient on every
private `P` static slot. -/
theorem Basis26.Source.zAtom_privateP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition z))) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rcases z with (((z1 | z3) | z5) | (z0 | z7b))
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inl (Sum.inl z1)))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z1 z1)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inl (Sum.inr z3)))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z3 z3)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inl (Sum.inr z5))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z5 z5)) := by
      rfl
    rw [hroute]
    simp
  · have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inr (Sum.inl z0))))) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) (eq29ClearedK2_Z0 z0)) := by
      rfl
    rw [hroute]
    simp
  · let staticPsi : source.simultaneousStaticIndex A := Sum.inr z7b
    have hroute :
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7ZTargetIndex source.finePartition
                (Sum.inr (Sum.inr z7b))))) =
          Sum.inl staticPsi := by
      rfl
    rw [hroute]
    rcases slot with (d | o1) | o2 <;>
      simp [staticPsi, Basis26.Source.privatePStaticIndex,
        cleanKStaticPrivatePIndex, cleanKStaticDeltaTailPIndex,
        cleanKStaticOmega1PIndex, cleanKStaticOmega2PIndex]

/-- Every vector on the `z` coordinates after the A₇ change has zero private `P` coefficient. -/
theorem Basis26.Source.zCoordinates_privateP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (z : source.sharedA2.a7ZIndex source.finePartition →₀ F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (fun j => Sum.inl (Sum.inl
            (source.sharedA2.a7ZTargetIndex source.finePartition j))) z)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j a z hj ha ih =>
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
        Finsupp.add_apply]
      rw [source.zAtom_privateP_eq_zero A j a slot, ih, zero_add]

/-- A `Z`-axis atom has zero private `P` coefficient after the full basis-(26) coordinate
change followed by the static/live coordinate equivalence. -/
theorem Basis26.Source.zAxisAtom_privateP_eq_zero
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
    (z : NormalForm.BlockCount.ZIndex A) (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullZIndex A U z))) a))
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullZIndex A U z) a =
      Basis26.fullZAxisMap A U (Finsupp.single z a) by
    ext j
    simp [Basis26.fullZAxisMap]]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis,
    Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add, map_add,
    Finsupp.add_apply]
  refine Basis26.Source.add_eq_zero_of_eq_zero ?_ ?_
  · rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap,
      LinearMap.comp_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact source.zCoordinates_privateP_eq_zero A
      (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
        source.finePartition (Finsupp.single z a)) slot
  · rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
      LinearMap.comp_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact source.qHeadCoordinates_privateP_eq_zero A
      (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
        (FinePartition.Step1.step1ZTailCorrection source.sharedA2
          source.finePartition (Finsupp.single z a))) slot

/-! ## Support of the row space of `M₂` -/

/-- Lemma 7.3 of TR18-006, the `p_{Ω₁∪Ω₂}` part: every vector in the row space of `M₂`
(`FullRowRankMap.fourRowSpaceFactorMap A 1`) has zero basis-(26) coordinate on the simultaneous
static `P` copy of every private block (`Δ_{[2:m]}`, `Ω₁`, `Ω₂`).

This generalises `Basis26.Source.secondRow_pDelta_eq_zero` to all private slots; the proof spans
`M₂` by the second-row atoms and applies the per-atom lemmas listed in the module docstring. -/
theorem Basis26.Source.secondRow_privateP_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.secondRowSpace_le_span_secondRowBlock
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
        exact source.vAtom_privateP_eq_zero A v 1 slot
      · exact False.elim hj
      · exact False.elim hj
      · exact source.qAxisAtom_privateP_eq_zero A hnormal hUsup q 1 slot
      · exact source.pureRightAxisAtom_privateStatic_eq_zero
          A hnormal hUsup w 1 (Sum.inl slot)
      · exact False.elim hj
      · exact source.zAxisAtom_privateP_eq_zero A hnormal hUsup z 1 slot
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_privateStatic_eq_zero
        A firstKernel 1 (Sum.inl slot)
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_privateStatic_eq_zero
        A fourwiseKernel 1 (Sum.inl slot)
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
