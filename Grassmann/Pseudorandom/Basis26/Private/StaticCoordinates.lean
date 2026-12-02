import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Live
import Grassmann.Pseudorandom.Basis26.SecondRow.A7QSplit
import Grassmann.Pseudorandom.Eq30.StaticPQ.Shear

/-!
# Private static coordinates in basis (26)

In basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (proof of Theorem 1.8, Section 5.5 and Appendix A), the static coordinates (those
held fixed in the Fourier expansion of §7) contain two copies, `P` and `Q`, of each of the
three Lemma A.3 blocks `Δ_[2:m] = Δ₂ ∪ … ∪ Δ_m`, `Ω₁` and `Ω₂` of the matched `p`/`q` index;
they are *private* coordinates, each read by only one factor of `Term₁` or `Term₂` in (30), and
they share one Lemma A.3 ordering. This file defines the indices of their `P` and `Q` copies in
the static index type. It shows that the `P` and `Q` copies of the corresponding matched head
coordinate land on them; the matched head (`FinePartition.SevenBlockData.a7PHeadIndex`) is the
matched `p`/`q` index after the A₇ change of Step 2 of §5.5 (the split `Δ₀ = Δ₀' ∪ Δ₀''`
followed by the other Lemma A.3 blocks). Finally it proves that pure-left atoms (basis vectors
of the `u` family of form (18)) have zero private static coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The inclusion of the three private static blocks (`Δ_[2:m]`, `Ω₁`, `Ω₂`) into
the full fine non-`Δ₀` index type, skipping the live `Δ₁` block. -/
def Basis26.Source.privateStaticFineIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count →
      (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
          Fin source.omega1Count) ⊕ Fin source.omega2Count)
  | Sum.inl (Sum.inl delta) => Sum.inl (Sum.inl (Sum.inr delta))
  | Sum.inl (Sum.inr omega) => Sum.inl (Sum.inr omega)
  | Sum.inr omega => Sum.inr omega

/-- The index of the static `P` copy of a private `Δ`/`Ω` coordinate. -/
def Basis26.Source.privatePStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) : source.simultaneousStaticIndex A :=
  cleanKStaticPrivatePIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A) source.deltaTailCount
    source.omega1Count source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount slot

/-- The index of the static `Q` copy of a private `Δ`/`Ω` coordinate. -/
def Basis26.Source.privateQStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) : source.simultaneousStaticIndex A :=
  cleanKStaticPrivateQIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A) source.deltaTailCount
    source.omega1Count source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount slot

/-- The matched head coordinate (after the A₇ change) whose `P` and `Q` copies form the
private static pair `slot`: its non-`Δ₀` fine-block coordinate. -/
def Basis26.Source.privateStaticHeadIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.sharedA2.a7PHeadIndex source.finePartition :=
  Sum.inr (source.nonDeltaCountEquiv.symm (source.privateStaticFineIndex slot))

/-- The `P` copy of a private static head is routed to its static `P` index. -/
theorem Basis26.Source.privateStaticPHead_route
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
            (source.privateStaticHeadIndex A slot)))) =
      Sum.inl (source.privatePStaticIndex A slot) := by
  let fine := source.privateStaticFineIndex slot
  let head := source.nonDeltaCountEquiv.symm fine
  have hfine : source.nonDeltaCountEquiv head = fine :=
    source.nonDeltaCountEquiv.apply_symm_apply fine
  have hroute :
      source.simultaneousPRoutingEquiv A (Sum.inl (Sum.inr head)) =
        Sum.inl (Sum.inr fine) := by
    change Sum.inl (Sum.inr (source.nonDeltaCountEquiv head)) = _
    rw [hfine]
  have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition
      (Sum.inl (Sum.inr head)))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hroute] at h
  rcases slot with (delta | omega) | omega <;> exact h.trans rfl

/-- The `Q` copy of a private static head is routed to its static `Q` index. -/
theorem Basis26.Source.privateStaticQHead_route
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition
            (source.privateStaticHeadIndex A slot)))) =
      Sum.inl (source.privateQStaticIndex A slot) := by
  let fine := source.privateStaticFineIndex slot
  let head := source.nonDeltaCountEquiv.symm fine
  have hfine : source.nonDeltaCountEquiv head = fine :=
    source.nonDeltaCountEquiv.apply_symm_apply fine
  have hroute :
      source.simultaneousQRoutingEquiv A (Sum.inl (Sum.inr head)) =
        Sum.inl (Sum.inr fine) := by
    change Sum.inl (Sum.inr (source.nonDeltaCountEquiv head)) = _
    rw [hfine]
  have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition
      (Sum.inl (Sum.inr head)))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hroute] at h
  rcases slot with (delta | omega) | omega <;> exact h.trans rfl

/-- A pure-left atom has zero private-`P` static coordinate. -/
theorem Basis26.Source.pureLeftAtom_privatePStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0 := by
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
        (Sum.inl (source.privatePStaticIndex A slot)) = 0
    rcases slot with (d | o1) | o2 <;>
      simp [Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
        cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
        cleanKStaticOmega2PIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.privatePStaticIndex A slot)) = 0
    rcases slot with (d | o1) | o2 <;>
      simp [Basis26.Source.privatePStaticIndex, cleanKStaticPrivatePIndex,
        cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
        cleanKStaticOmega2PIndex]

/-- A pure-left atom has zero private-`Q` static coordinate. -/
theorem Basis26.Source.pureLeftAtom_privateQStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.privateQStaticIndex A slot)) = 0 := by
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
        (Sum.inl (source.privateQStaticIndex A slot)) = 0
    rcases slot with (d | o1) | o2 <;>
      simp [Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
        cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
        cleanKStaticOmega2QIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.privateQStaticIndex A slot)) = 0
    rcases slot with (d | o1) | o2 <;>
      simp [Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
        cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
        cleanKStaticOmega2QIndex]

end Grassmann.Pseudorandom
