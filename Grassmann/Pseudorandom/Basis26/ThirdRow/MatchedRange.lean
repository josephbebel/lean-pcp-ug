import Grassmann.Pseudorandom.Basis26.ThirdRow.PhysicalCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.Map

/-!
# The mixed diagonals lie in the third-row range

The same Lemma A.3 head coordinate vector (the coordinates of the matched `p` and `q` variables
after the Lemma A.3 change of basis) occurs on the `P` and `Q` copies of a third-row diagonal
`p + q` (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*, ECCC TR18-006, basis (26) of §7). After the final static/live split only the heads
in the two `Δ₀` blocks `Δ₀'`, `Δ₀''` and in `Δ₁` are live, i.e. among the Fourier-expanded
coordinates `K₃ = (a, (p+q)_{Δ₀∪Δ₁})`; those in `Δtail = Δ₂ ∪ … ∪ Δ_m`, `Ω₁` and `Ω₂` are
static (held fixed) on both copies (`Basis26.Source.matchedNonDeltaHead_static`). Hence the live
coordinates of every mixed diagonal lie in the range of the third-row map
(`Basis26.Source.mixedDiagonalLive_mem_thirdRowMap_range`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A matched head in the non-`Δ₀` index (`FineNonDeltaIndex`) that is not in `Δ₁`, i.e. one in
`Δtail`, `Ω₁` or `Ω₂`, is sent by the static/live equivalence to a static coordinate, on both its
`P` and its `Q` copy. -/
theorem Basis26.Source.matchedNonDeltaHead_static
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex source.finePartition)
    (hdeltaOne : ∀ d : Fin source.delta1Count,
      source.nonDeltaCountEquiv j ≠ Sum.inl (Sum.inl (Sum.inl d))) :
    (∃ pStatic : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
              (Sum.inr j)))) =
        Sum.inl pStatic) ∧
      ∃ qStatic : source.simultaneousStaticIndex A,
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7QHeadTargetIndex source.finePartition
                (Sum.inr j)))) =
          Sum.inl qStatic := by
  let routedSlot :
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
          source.omega2Count →
        (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
          Fin source.omega1Count) ⊕ Fin source.omega2Count)
    | Sum.inl (Sum.inl deltaTail) =>
        Sum.inl (Sum.inl (Sum.inr deltaTail))
    | Sum.inl (Sum.inr omegaOne) => Sum.inl (Sum.inr omegaOne)
    | Sum.inr omegaTwo => Sum.inr omegaTwo
  have hstatic
      (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
        source.omega1Count source.omega2Count)
      (hrouted : source.nonDeltaCountEquiv j = routedSlot slot) :
      (∃ pStatic : source.simultaneousStaticIndex A,
        source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inl
              (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
                (Sum.inr j)))) =
          Sum.inl pStatic) ∧
        ∃ qStatic : source.simultaneousStaticIndex A,
          source.simultaneousStaticLiveEquiv A
              (Sum.inl (Sum.inl
                (source.sharedA2.a7QHeadTargetIndex source.finePartition
                  (Sum.inr j)))) =
            Sum.inl qStatic := by
    have hpRouting :
        source.simultaneousPRoutingEquiv A (Sum.inl (Sum.inr j)) =
          Sum.inl (Sum.inr
            (source.nonDeltaCountEquiv j)) := by
      rfl
    have hqRouting :
        source.simultaneousQRoutingEquiv A (Sum.inl (Sum.inr j)) =
          Sum.inl (Sum.inr
            (source.nonDeltaCountEquiv j)) := by
      rfl
    have hp := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualPIndex A source.finePartition
        (Sum.inl (Sum.inr j)))
    have hq := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualQIndex A source.finePartition
        (Sum.inl (Sum.inr j)))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_p,
      hpRouting, hrouted] at hp
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_q,
      hqRouting, hrouted] at hq
    let pStatic : source.simultaneousStaticIndex A :=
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
    let qStatic : source.simultaneousStaticIndex A :=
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
    refine ⟨⟨pStatic, hp.trans ?_⟩, ⟨qStatic, hq.trans ?_⟩⟩
    · rcases slot with (deltaTail | omegaOne) | omegaTwo <;> rfl
    · rcases slot with (deltaTail | omegaOne) | omegaTwo <;> rfl
  generalize hrouted : source.nonDeltaCountEquiv j = routed
  rcases routed with (((deltaOne | deltaTail) | omegaOne) | omegaTwo)
  · exact False.elim (hdeltaOne deltaOne hrouted)
  · exact hstatic (Sum.inl (Sum.inl deltaTail)) hrouted
  · exact hstatic (Sum.inl (Sum.inr omegaOne)) hrouted
  · exact hstatic (Sum.inr omegaTwo) hrouted

/-- For every mixed diagonal `p + q`, its live coordinates under the full basis-(26) coordinate
change lie in the range of the third-row map `thirdRowMap`. This is the `(p+q)` case of
equation (26); the `Δtail`, `Ω₁`, `Ω₂` parts are static and do not appear. -/
theorem Basis26.Source.mixedDiagonalLive_mem_thirdRowMap_range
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
    (p : NormalForm.BlockCount.CoreP A) :
    (fun live =>
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
        (Sum.inr live)) ∈
      LinearMap.range (source.thirdRowMap A) := by
  classical
  let head := source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p
  have hatom
      (j : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2) :
      (fun live =>
        source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single
              (Sum.inl (Sum.inl
                (source.sharedA2.a7SimultaneousPHeadTargetIndex
                  source.finePartition j))) a +
            Finsupp.single
              (Sum.inl (Sum.inl
                (source.sharedA2.a7QHeadTargetIndex source.finePartition j))) a)
          (Sum.inr live)) ∈
        LinearMap.range (source.thirdRowMap A) := by
    have single_scale (index live : source.simultaneousLiveIndex) (a : F2) :
        a * (Pi.single index 1 : source.simultaneousLiveIndex → F2) live =
          (Pi.single index a : source.simultaneousLiveIndex → F2) live := by
      by_cases h : live = index
      · subst live
        simp
      · simp [Pi.single, h]
    have single_inr (index live : source.simultaneousLiveIndex) (a : F2) :
        (Pi.single index a : source.simultaneousLiveIndex → F2) live =
          (Pi.single (Sum.inr index) a :
            source.simultaneousSplitIndex A → F2) (Sum.inr live) := by
      by_cases h : live = index
      · subst live
        simp
      · simp [Pi.single, h]
    rcases j with deltaZero | nonDelta
    · let k := source.matchedK3Index (Sum.inl deltaZero)
      refine ⟨a • Pi.single k 1, ?_⟩
      funext live
      have hpair := congrArg (fun x => x (Sum.inr live))
        (source.matchedK3AtomCoordinates A (Sum.inl deltaZero) a)
      simp [Basis26.Source.privateK1HeadIndex] at hpair
      calc
        source.thirdRowMap A (a • Pi.single k 1) live =
            a * source.shearedK3Atom A k live := by
          rw [map_smul, Pi.smul_apply, Basis26.Source.thirdRowMap,
            frequencyCombination_single]
          simp [smul_eq_mul]
        _ = _ := by
          rw [map_add, Finsupp.add_apply, hpair]
          rcases deltaZero with p0 | p0pp <;>
          simp [Basis26.Source.shearedK3Atom, k,
            Basis26.Source.matchedK3Index, eq29ClearedK3TargetP,
            eq29ClearedK3TargetQ, eq29ClearedK3_PQ0,
            eq29ClearedK3_PQ0pp, Finsupp.single_eq_pi_single]
          all_goals
            rw [mul_add, single_scale, single_scale, single_inr, single_inr]
    · generalize hrouted : source.nonDeltaCountEquiv nonDelta = routed
      rcases routed with (((deltaOne | deltaTail) | omegaOne) | omegaTwo)
      · have hj : nonDelta = source.nonDeltaCountEquiv.symm
            (Sum.inl (Sum.inl (Sum.inl deltaOne))) := by
          apply source.nonDeltaCountEquiv.injective
          rw [source.nonDeltaCountEquiv.apply_symm_apply, hrouted]
        subst nonDelta
        let k := source.matchedK3Index (Sum.inr deltaOne)
        refine ⟨a • Pi.single k 1, ?_⟩
        funext live
        have hpair := congrArg (fun x => x (Sum.inr live))
          (source.matchedK3AtomCoordinates A (Sum.inr deltaOne) a)
        simp [Basis26.Source.privateK1HeadIndex] at hpair
        calc
          source.thirdRowMap A (a • Pi.single k 1) live =
              a * source.shearedK3Atom A k live := by
            rw [map_smul, Pi.smul_apply, Basis26.Source.thirdRowMap,
              frequencyCombination_single]
            simp [smul_eq_mul]
          _ = _ := by
            rw [map_add, Finsupp.add_apply, hpair]
            simp [Basis26.Source.shearedK3Atom, k,
              Basis26.Source.matchedK3Index, eq29ClearedK3TargetP,
              eq29ClearedK3TargetQ, eq29ClearedK3_PQ1,
              Finsupp.single_eq_pi_single]
            rw [mul_add, single_scale, single_scale, single_inr, single_inr]
      all_goals
        have hnot : ∀ d : Fin source.delta1Count,
            source.nonDeltaCountEquiv nonDelta ≠
              Sum.inl (Sum.inl (Sum.inl d)) := by
          intro d hd
          rw [hrouted] at hd
          simp at hd
        obtain ⟨⟨pStatic, hpStatic⟩, ⟨qStatic, hqStatic⟩⟩ :=
          source.matchedNonDeltaHead_static A nonDelta hnot
        refine ⟨0, ?_⟩
        funext live
        rw [map_zero]
        have hpZero :
            source.simultaneousStaticLiveCoordinateEquiv A
                (Finsupp.single
                  (Sum.inl (Sum.inl
                    (source.sharedA2.a7SimultaneousPHeadTargetIndex
                      source.finePartition (Sum.inr nonDelta)))) a)
                (Sum.inr live) = 0 := by
          rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
            Finsupp.domLCongr_single, hpStatic]
          simp
        have hqZero :
            source.simultaneousStaticLiveCoordinateEquiv A
                (Finsupp.single
                  (Sum.inl (Sum.inl
                    (source.sharedA2.a7QHeadTargetIndex source.finePartition
                      (Sum.inr nonDelta)))) a)
                (Sum.inr live) = 0 := by
          rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
            Finsupp.domLCongr_single, hqStatic]
          simp
        rw [map_add, Finsupp.add_apply, hpZero, hqZero, add_zero]
        simp
  have hslot :
      (fun live =>
        source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
              (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
                source.finePartition
                (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
          (Sum.inr live)) =
        (fun live =>
          source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Finsupp.mapDomain
                  (source.sharedA2.a7SimultaneousPHeadTargetIndex
                    source.finePartition)
                  (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p) +
                Finsupp.mapDomain
                  (source.sharedA2.a7QHeadTargetIndex source.finePartition)
                  (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p)))
            (Sum.inr live)) := by
    funext live
    exact source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero
      A hnormal hUsup p (Sum.inr live)
      (fun u a =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live A u a live)
  rw [hslot]
  change (fun live =>
    source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition) head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
      (Sum.inr live)) ∈ _
  induction head using Finsupp.induction with
  | zero =>
      exact ⟨0, by funext live; simp⟩
  | single_add j a x hj ha ih =>
      have hadd := Submodule.add_mem _ (hatom j a) ih
      convert hadd using 1
      funext live
      simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        map_add, Finsupp.add_apply, Pi.add_apply,
        Function.Embedding.trans_apply, Function.Embedding.inl_apply]
      abel

end Grassmann.Pseudorandom
