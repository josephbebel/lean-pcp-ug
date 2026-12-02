import Grassmann.Pseudorandom.Basis26.AmbientIndexTransport
import Grassmann.Pseudorandom.Basis26.Slot.M1Predicate

/-!
# Transporting the `M₁` slot predicate along the count transport

`cleanKSplitIsM1` is the set of equation-(26) `M₁` slots of the clean-`K` split index at
arbitrary counts (part of the construction of basis (26) in Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006). This file shows that
`Basis26.NormalForm.splitIndexTransport`, which re-indexes from the block counts recorded in
`data.HN.carriers` to the source counts, preserves the predicate
(`Basis26.NormalForm.splitIndexTransport_mem_cleanKSplitIsM1_iff`).

The transport ends in an `Equiv.cast` over a type equality proved by rewriting with the
`countsMatch` fields. Each ingredient is therefore stated at arbitrary counts, where every count
equality can be `subst`ed and the cast reduces.

The pure-left rebalancing is the bijection between the pure-left pairs `Γ ⊕ Γ̄` (the `u`
variables, split into the `A₁₂` pivots `Γ` and the rest `Γ̄`) at the two systems of counts. It
needs no special treatment: `Γ ⊕ Γ̄` lies inside `M1Block`
(`Basis26.isFirstRowVariable_pureLeftVariable`), and the predicate holds on the whole
pure-left pair on both sides.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Casts along count equalities -/

/-- Casting the clean-`K` static index along a count equality preserves the `M₁` slot
predicate. The counts are variables, so they can be `subst`ed and the cast reduces. -/
theorem cleanKStaticIsM1_cast
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      g' rRows' v' deltaTail' omega1' omega2' gamma' gammaBar' w' psi7b' : ℕ}
    (hg : g = g') (hrRows : rRows = rRows') (hv : v = v')
    (hdeltaTail : deltaTail = deltaTail') (homega1 : omega1 = omega1')
    (homega2 : omega2 = omega2') (hgamma : gamma = gamma')
    (hgammaBar : gammaBar = gammaBar') (hw : w = w') (hpsi7b : psi7b = psi7b')
    (h : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b =
        CleanKAmbientStaticIndex g' rRows' v' deltaTail' omega1' omega2' gamma'
          gammaBar' w' psi7b')
    (c : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    (Equiv.cast h c ∈
        cleanKStaticIsM1 g' rRows' v' deltaTail' omega1' omega2' gamma'
          gammaBar' w' psi7b') ↔
      c ∈ cleanKStaticIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b := by
  subst hg; subst hrRows; subst hv; subst hdeltaTail; subst homega1
  subst homega2; subst hgamma; subst hgammaBar; subst hw; subst hpsi7b
  simp

/-- Casting the clean-`K` live index along a count equality preserves the `M₁` slot
predicate. -/
theorem cleanKLiveIsM1_cast
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
      sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a' d0Right' delta1' : ℕ}
    (h1 : sigma1 = sigma1') (h2 : sigma2 = sigma2') (h3 : sigma3 = sigma3')
    (h4 : sigma4 = sigma4') (h5 : phi5 = phi5') (h6 : phi6 = phi6')
    (h7 : psi7a = psi7a') (h8 : d0Right = d0Right') (h9 : delta1 = delta1')
    (h : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 =
        CleanKVariableIndex sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1')
    (c : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) :
    (Equiv.cast h c ∈
        cleanKLiveIsM1 sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1') ↔
      c ∈ cleanKLiveIsM1 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9
  simp

/-! ### The pure-left rebalancing -/

/-- The pure-left rebalancing preserves the `M₁` slot predicate. Every coordinate outside the
pure-left pair is fixed, and every coordinate of `Γ ⊕ Γ̄` is an `M₁` slot on both sides, so any
bijection `e` of the pair can be used. -/
theorem cleanKStaticIsM1_pureLeftCongr
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (c : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    (cleanKAmbientStaticIndexPureLeftCongr g rRows v deltaTail omega1 omega2
          gamma gammaBar gamma' gammaBar' w psi7b e c ∈
        cleanKStaticIsM1 g rRows v deltaTail omega1 omega2 gamma' gammaBar' w
          psi7b) ↔
      c ∈ cleanKStaticIsM1 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b := by
  rcases c with ((((((((gg | rr) | vv) | (dtP | dtQ)) | (o1P | o1Q)) |
      (o2P | o2Q)) | ga) | gb) | ww) | pp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases hga : e (Sum.inl ga) with a' | b' <;>
      · simp only [cleanKAmbientStaticIndexPureLeftCongr, hga, Equiv.coe_trans,
          Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_symm_apply_inr_inl,
          Equiv.sumAssoc_symm_apply_inr_inr]
        exact Iff.rfl
  · rcases hgb : e (Sum.inr gb) with a' | b' <;>
      · simp only [cleanKAmbientStaticIndexPureLeftCongr, hgb, Equiv.coe_trans,
          Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inr_inl,
          Equiv.sumAssoc_symm_apply_inr_inr]
        exact Iff.rfl
  · rfl
  · rfl

/-! ### The record-level count transport -/

section Record

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The static count transport preserves the `M₁` slot predicate: `c` is an `M₁` slot at the
`data.HN.carriers` counts iff its image is one at the source counts. The cast is handled by
`cleanKStaticIsM1_cast`, the pure-left rebalancing by `cleanKStaticIsM1_pureLeftCongr`. -/
theorem Basis26.NormalForm.staticIndexTransport_mem_cleanKStaticIsM1_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b) :
    (data.staticIndexTransport c ∈
        cleanKStaticIsM1
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A)
          data.source.a7KernelCount) ↔
      c ∈ cleanKStaticIsM1 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b := by
  rw [Basis26.NormalForm.staticIndexTransport, Equiv.trans_apply,
    cleanKStaticIsM1_cast data.countsMatch.g_eq data.countsMatch.rRows_eq
      data.countsMatch.v_eq data.countsMatch.deltaTail_eq
      data.countsMatch.omega1_eq data.countsMatch.omega2_eq
      (rfl : FinePartition.FourthRowRank.fourthGamma A data.hPairDis =
        FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (rfl : FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis =
        FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      data.countsMatch.w_eq data.countsMatch.psi7b_eq]
  exact cleanKStaticIsM1_pureLeftCongr data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    data.HN.carriers.w data.HN.carriers.psi7b data.pureLeftIndexTransport c

/-- The live count transport preserves the `M₁` slot predicate (in both directions). -/
theorem Basis26.NormalForm.liveIndexTransport_mem_cleanKLiveIsM1_iff
    (data : Basis26.NormalForm A)
    (c : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    (data.liveIndexTransport c ∈
        cleanKLiveIsM1 data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ↔
      c ∈ cleanKLiveIsM1 data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 := by
  rw [Basis26.NormalForm.liveIndexTransport]
  exact cleanKLiveIsM1_cast data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
    data.countsMatch.sigma3_eq data.countsMatch.sigma4_eq
    data.countsMatch.phi5_eq data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
    data.countsMatch.d0Right_eq data.countsMatch.delta1_eq _ c

/-- The full count transport `splitIndexTransport` preserves the `M₁` slot predicate: `c` is an
`M₁` slot at the `data.HN.carriers` counts iff `splitIndexTransport c` is one at the source
counts. -/
theorem Basis26.NormalForm.splitIndexTransport_mem_cleanKSplitIsM1_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    (data.splitIndexTransport c ∈
        cleanKSplitIsM1
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ↔
      c ∈ cleanKSplitIsM1 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 := by
  rcases c with st | lv
  · exact data.staticIndexTransport_mem_cleanKStaticIsM1_iff st
  · exact data.liveIndexTransport_mem_cleanKLiveIsM1_iff lv

/-- The equation-(26) `M₁` slot set `cleanKSplitIsM1` at the source counts of the normal form
(the index `data.source.simultaneousSplitIndex A`). -/
abbrev Basis26.NormalForm.sourceCleanKIsM1 (data : Basis26.NormalForm A) :
    Set (data.source.simultaneousSplitIndex A) :=
  cleanKSplitIsM1
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count

/-- The `M₁` slot set at the source counts is contained in the `splitIndexTransport`-image of the
`M₁` slot set at the `data.HN.carriers` counts. -/
theorem Basis26.NormalForm.cleanKSplitIsM1_source_subset_image
    (data : Basis26.NormalForm A) :
    data.sourceCleanKIsM1 ⊆
      data.splitIndexTransport ''
        cleanKSplitIsM1 data.HN.carriers.g data.HN.carriers.rRows
          data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.gammaBar data.HN.carriers.w data.HN.carriers.psi7b
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 := by
  intro s hs
  refine ⟨data.splitIndexTransport.symm s, ?_,
    data.splitIndexTransport.apply_symm_apply s⟩
  rw [← data.splitIndexTransport_mem_cleanKSplitIsM1_iff
    (data.splitIndexTransport.symm s), Equiv.apply_symm_apply]
  exact hs

end Record

end Grassmann.Pseudorandom
