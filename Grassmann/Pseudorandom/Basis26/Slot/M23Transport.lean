import Grassmann.Pseudorandom.Basis26.AmbientIndexTransport
import Grassmann.Pseudorandom.Basis26.Slot.M23Predicate

/-!
# Transporting the `M₂` and `M₃` slot predicates along the count transport

The `M₂`/`M₃` counterpart of `Basis26.NormalForm.splitIndexTransport_mem_cleanKSplitIsM1_iff`:
the count transport `Basis26.NormalForm.splitIndexTransport` preserves the equation-(26) slot
predicates `cleanKSplitIsM2` and `cleanKSplitIsM3` (part of the construction of basis (26) in
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*,
ECCC TR18-006). A slot is a position of the clean-`K` split index `CleanKAmbientSplitIndex`
(the basis-(26) index split into static and live coordinates, with the `σ(·)` shifts cleared),
and an `M₂` (`M₃`) slot is one that `M₂` (`M₃`) reads in (26).

The two technical points are the same as for `M₁`:

* every ingredient is stated at arbitrary counts, so all ten (static) or nine (live) count
  equalities can be `subst`ed and the `Equiv.cast` inside `splitIndexTransport` reduces;
* the `Γ`/`Γ̄` pure-left rebalancing (a bijection between the pairs `Γ ⊕ Γ̄` of `u` indices,
  `Γ` the `A₁₂` pivots, at the two systems of counts) does not matter because each predicate is
  constant on the pure-left pair: both parts are `M₃` slots (as `u ∈ M₃`) and neither is an `M₂`
  slot (as `u ∉ M₂`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-! ### Casts along count equalities -/

/-- Casting the clean-`K` static index along a count equality preserves the `M₂` slot
predicate. -/
theorem cleanKStaticIsM2_cast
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
        cleanKStaticIsM2 g' rRows' v' deltaTail' omega1' omega2' gamma'
          gammaBar' w' psi7b') ↔
      c ∈ cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b := by
  subst hg; subst hrRows; subst hv; subst hdeltaTail; subst homega1
  subst homega2; subst hgamma; subst hgammaBar; subst hw; subst hpsi7b
  simp

/-- Casting the clean-`K` static index along a count equality preserves the `M₃` slot
predicate. -/
theorem cleanKStaticIsM3_cast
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
        cleanKStaticIsM3 g' rRows' v' deltaTail' omega1' omega2' gamma'
          gammaBar' w' psi7b') ↔
      c ∈ cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b := by
  subst hg; subst hrRows; subst hv; subst hdeltaTail; subst homega1
  subst homega2; subst hgamma; subst hgammaBar; subst hw; subst hpsi7b
  simp

/-- Casting the clean-`K` live index along a count equality preserves the `M₂` slot
predicate. -/
theorem cleanKLiveIsM2_cast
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
        cleanKLiveIsM2 sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1') ↔
      c ∈ cleanKLiveIsM2 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9
  simp

/-- Casting the clean-`K` live index along a count equality preserves the `M₃` slot
predicate. -/
theorem cleanKLiveIsM3_cast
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
        cleanKLiveIsM3 sigma1' sigma2' sigma3' sigma4' phi5' phi6' psi7a'
          d0Right' delta1') ↔
      c ∈ cleanKLiveIsM3 sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9
  simp

/-! ### The pure-left rebalancing -/

/-- The pure-left rebalancing preserves the `M₂` slot predicate. Neither `Γ` nor `Γ̄` is an `M₂`
slot (`u ∉ M₂`), so any bijection of the pair stays outside the block. -/
theorem cleanKStaticIsM2_pureLeftCongr
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (c : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    (cleanKAmbientStaticIndexPureLeftCongr g rRows v deltaTail omega1 omega2
          gamma gammaBar gamma' gammaBar' w psi7b e c ∈
        cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma' gammaBar' w
          psi7b) ↔
      c ∈ cleanKStaticIsM2 g rRows v deltaTail omega1 omega2 gamma gammaBar w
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

/-- The pure-left rebalancing preserves the `M₃` slot predicate. Both `Γ` and `Γ̄` are `M₃` slots
(`u ∈ M₃`), so any bijection of the pair stays inside the block. -/
theorem cleanKStaticIsM3_pureLeftCongr
    (g rRows v deltaTail omega1 omega2 gamma gammaBar gamma' gammaBar' w psi7b : ℕ)
    (e : Fin gamma ⊕ Fin gammaBar ≃ Fin gamma' ⊕ Fin gammaBar')
    (c : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    (cleanKAmbientStaticIndexPureLeftCongr g rRows v deltaTail omega1 omega2
          gamma gammaBar gamma' gammaBar' w psi7b e c ∈
        cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma' gammaBar' w
          psi7b) ↔
      c ∈ cleanKStaticIsM3 g rRows v deltaTail omega1 omega2 gamma gammaBar w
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

/-- The static count transport preserves the `M₂` slot predicate (in both directions). -/
theorem Basis26.NormalForm.staticIndexTransport_mem_cleanKStaticIsM2_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b) :
    (data.staticIndexTransport c ∈
        cleanKStaticIsM2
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
      c ∈ cleanKStaticIsM2 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b := by
  rw [Basis26.NormalForm.staticIndexTransport, Equiv.trans_apply,
    cleanKStaticIsM2_cast data.countsMatch.g_eq data.countsMatch.rRows_eq
      data.countsMatch.v_eq data.countsMatch.deltaTail_eq
      data.countsMatch.omega1_eq data.countsMatch.omega2_eq
      (rfl : FinePartition.FourthRowRank.fourthGamma A data.hPairDis =
        FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (rfl : FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis =
        FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      data.countsMatch.w_eq data.countsMatch.psi7b_eq]
  exact cleanKStaticIsM2_pureLeftCongr data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    data.HN.carriers.w data.HN.carriers.psi7b data.pureLeftIndexTransport c

/-- The static count transport preserves the `M₃` slot predicate (in both directions). -/
theorem Basis26.NormalForm.staticIndexTransport_mem_cleanKStaticIsM3_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b) :
    (data.staticIndexTransport c ∈
        cleanKStaticIsM3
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
      c ∈ cleanKStaticIsM3 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b := by
  rw [Basis26.NormalForm.staticIndexTransport, Equiv.trans_apply,
    cleanKStaticIsM3_cast data.countsMatch.g_eq data.countsMatch.rRows_eq
      data.countsMatch.v_eq data.countsMatch.deltaTail_eq
      data.countsMatch.omega1_eq data.countsMatch.omega2_eq
      (rfl : FinePartition.FourthRowRank.fourthGamma A data.hPairDis =
        FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (rfl : FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis =
        FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      data.countsMatch.w_eq data.countsMatch.psi7b_eq]
  exact cleanKStaticIsM3_pureLeftCongr data.HN.carriers.g data.HN.carriers.rRows
    data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
    data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    data.HN.carriers.w data.HN.carriers.psi7b data.pureLeftIndexTransport c

/-- The live count transport preserves the `M₂` slot predicate (in both directions). -/
theorem Basis26.NormalForm.liveIndexTransport_mem_cleanKLiveIsM2_iff
    (data : Basis26.NormalForm A)
    (c : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    (data.liveIndexTransport c ∈
        cleanKLiveIsM2 data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ↔
      c ∈ cleanKLiveIsM2 data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 := by
  rw [Basis26.NormalForm.liveIndexTransport]
  exact cleanKLiveIsM2_cast data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
    data.countsMatch.sigma3_eq data.countsMatch.sigma4_eq
    data.countsMatch.phi5_eq data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
    data.countsMatch.d0Right_eq data.countsMatch.delta1_eq _ c

/-- The live count transport preserves the `M₃` slot predicate (in both directions). -/
theorem Basis26.NormalForm.liveIndexTransport_mem_cleanKLiveIsM3_iff
    (data : Basis26.NormalForm A)
    (c : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    (data.liveIndexTransport c ∈
        cleanKLiveIsM3 data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) ↔
      c ∈ cleanKLiveIsM3 data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 := by
  rw [Basis26.NormalForm.liveIndexTransport]
  exact cleanKLiveIsM3_cast data.countsMatch.sigma1_eq data.countsMatch.sigma2_eq
    data.countsMatch.sigma3_eq data.countsMatch.sigma4_eq
    data.countsMatch.phi5_eq data.countsMatch.phi6_eq data.countsMatch.psi7a_eq
    data.countsMatch.d0Right_eq data.countsMatch.delta1_eq _ c

/-- The full count transport preserves the `M₂` slot predicate: `c` is an `M₂` slot at the
`data.HN.carriers` counts iff `splitIndexTransport c` is one at the source counts. -/
theorem Basis26.NormalForm.splitIndexTransport_mem_cleanKSplitIsM2_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    (data.splitIndexTransport c ∈
        cleanKSplitIsM2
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
      c ∈ cleanKSplitIsM2 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 := by
  rcases c with st | lv
  · exact data.staticIndexTransport_mem_cleanKStaticIsM2_iff st
  · exact data.liveIndexTransport_mem_cleanKLiveIsM2_iff lv

/-- The full count transport preserves the `M₃` slot predicate: `c` is an `M₃` slot at the
`data.HN.carriers` counts iff `splitIndexTransport c` is one at the source counts. -/
theorem Basis26.NormalForm.splitIndexTransport_mem_cleanKSplitIsM3_iff
    (data : Basis26.NormalForm A)
    (c : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    (data.splitIndexTransport c ∈
        cleanKSplitIsM3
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
      c ∈ cleanKSplitIsM3 data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 := by
  rcases c with st | lv
  · exact data.staticIndexTransport_mem_cleanKStaticIsM3_iff st
  · exact data.liveIndexTransport_mem_cleanKLiveIsM3_iff lv

/-- The equation-(26) `M₂` slot set `cleanKSplitIsM2` at the source counts of the normal form. -/
abbrev Basis26.NormalForm.sourceCleanKIsM2 (data : Basis26.NormalForm A) :
    Set (data.source.simultaneousSplitIndex A) :=
  cleanKSplitIsM2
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

/-- The equation-(26) `M₃` slot set `cleanKSplitIsM3` at the source counts of the normal form. -/
abbrev Basis26.NormalForm.sourceCleanKIsM3 (data : Basis26.NormalForm A) :
    Set (data.source.simultaneousSplitIndex A) :=
  cleanKSplitIsM3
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

/-- The `M₂` slot set at the source counts is contained in the `splitIndexTransport`-image of the
`M₂` slot set at the `data.HN.carriers` counts. -/
theorem Basis26.NormalForm.cleanKSplitIsM2_source_subset_image
    (data : Basis26.NormalForm A) :
    data.sourceCleanKIsM2 ⊆
      data.splitIndexTransport ''
        cleanKSplitIsM2 data.HN.carriers.g data.HN.carriers.rRows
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
  rw [← data.splitIndexTransport_mem_cleanKSplitIsM2_iff
    (data.splitIndexTransport.symm s), Equiv.apply_symm_apply]
  exact hs

/-- The `M₃` slot set at the source counts is contained in the `splitIndexTransport`-image of the
`M₃` slot set at the `data.HN.carriers` counts. -/
theorem Basis26.NormalForm.cleanKSplitIsM3_source_subset_image
    (data : Basis26.NormalForm A) :
    data.sourceCleanKIsM3 ⊆
      data.splitIndexTransport ''
        cleanKSplitIsM3 data.HN.carriers.g data.HN.carriers.rRows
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
  rw [← data.splitIndexTransport_mem_cleanKSplitIsM3_iff
    (data.splitIndexTransport.symm s), Equiv.apply_symm_apply]
  exact hs

end Record

end Grassmann.Pseudorandom
