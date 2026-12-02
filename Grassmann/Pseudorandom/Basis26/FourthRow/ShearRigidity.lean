import Grassmann.Pseudorandom.Eq30.FourthSource.HeadRecovery
import Grassmann.Pseudorandom.Eq30.FourthRange.Recovery
import Grassmann.Pseudorandom.Eq30.FourthSource.DeltaOneReadout
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualPQSupport

/-!
# Rigidity of the fourth-row shear

The head and A7-range readouts force those coordinates of a shear to
vanish whenever it transports the static block to the live block.
For an A7-kernel generator the delta-one readout forces the remaining
coordinates to vanish as well.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

section ShearRigidity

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

/-- Any shear-fold witness `T` has zero head components: evaluation of `hT`
at the clean AYZ head pivots, both sides read off by the compiled recovery
`fourthSourceLiveMap_apply_headLivePivot`. -/
theorem shearFold_head_eq_zero
    (T : (Basis26.FourthRow.StaticIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index source.sharedA2
          source.finePartition → F2))
    (hT : ∀ fs, source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (T fs) 0)
        = source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs))
    (fs : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition → F2)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    T fs (Sum.inl head) = 0 := by
  have hL := source.fourthSourceLiveMap_apply_headLivePivot A hnormal hUsup
    (Sum.elim (T fs) 0) head
  have hR := source.fourthSourceLiveMap_apply_headLivePivot A hnormal hUsup
    (Sum.elim 0 fs) head
  exact hL.symm.trans ((congrFun (hT fs)
    (source.fourthHeadLivePivot head)).trans hR)

/-- Any shear-fold witness `T` has zero `Ψ7a` components: evaluation at the
`Z0` pivots, both sides read off by the compiled recovery
`fourthSourceLiveMap_apply_a7RangeZ`. -/
theorem shearFold_a7Range_eq_zero
    (T : (Basis26.FourthRow.StaticIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index source.sharedA2
          source.finePartition → F2))
    (hT : ∀ fs, source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (T fs) 0)
        = source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs))
    (fs : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition → F2)
    (range : Fin source.a7Rank) :
    T fs (Sum.inr (Sum.inl range)) = 0 := by
  have hL := source.fourthSourceLiveMap_apply_a7RangeZ A hnormal hUsup
    (Sum.elim (T fs) 0) range
  have hR := source.fourthSourceLiveMap_apply_a7RangeZ A hnormal hUsup
    (Sum.elim 0 fs) range
  exact hL.symm.trans ((congrFun (hT fs)
    (Sum.inr (cleanKPQ_Z0Index range))).trans hR)

/-- **The `Ψ7b` generator's `P₁` readout vanishes** — from the compiled
`A8.absorb` normalisation of the A7 lift. -/
theorem fourthSourceLiveMap_a7Kernel_p1_eq_zero
    [DecidableEq (Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition)]
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition))
    (j : source.finePartition.delta1) :
    source.fourthSourceLiveMap A hnormal hUsup
        (Sum.elim 0 (Pi.single (Sum.inl psi) 1))
        (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) = 0 := by
  classical
  have h := source.fourthSourceLiveMap_deltaOneP A hnormal hUsup
    (Sum.elim 0 (Pi.single (Sum.inl psi) 1)) j
  dsimp only at h
  rw [h, ← FinePartition.A8.deltaOneProjection_apply]
  have hsingle :
      (Sum.elim
          (0 : Basis26.FourthRow.K4Index source.sharedA2
            source.finePartition → F2)
          (Pi.single (Sum.inl psi) (1 : F2)) :
        Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) =
        Pi.single (Sum.inr (Sum.inl psi)) 1 := by
    funext coordinate
    rcases coordinate with k | t
    · simp [Pi.single]
    · by_cases ht : t = Sum.inl psi
      · subst ht
        simp
      · simp [Pi.single, ht]
  rw [hsingle]
  have hcoeff :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm
          (Pi.single (Sum.inr (Sum.inl psi)) 1) =
        Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi) := by
    have hbasis :
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun.symm
            (Pi.single (Sum.inr (Sum.inl psi)) 1) =
          Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inr (Sum.inl psi)) := by
      simp
    exact hbasis.trans (Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel
      source.sharedA2 source.finePartition psi)
  rw [hcoeff]
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1 =
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)).1 := by
    change FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition)
        (Basis26.FourthRow.a7AmbientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)) =
      Basis26.FourthRow.a7AmbientLift A source.sharedA2
        source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi)
    exact Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition _
  rw [hstep1]
  have hzero :=
    Basis26.FourthRow.deltaOneProjection_a7CoefficientLift
      A source.sharedA2 source.finePartition
      (source.sharedA2.a7KernelVector source.finePartition psi)
  have hzero_j := congrArg
    (fun v : source.finePartition.delta1 →₀ F2 => v j) hzero
  simpa using hzero_j

/-- Any shear-fold witness `T` vanishes identically on every `Ψ7b`
(A7-kernel) static generator: the head and `Ψ7a` components by the two
recoveries above, and the `N1` components by the compiled pure-`K4` `P₁`
recovery `fourthSourceLiveMap_k4_deltaOneP` against the `P₁` vanishing of the
`A8.absorb`-normalised A7 lift. -/
theorem shearFold_apply_a7Kernel_eq_zero
    [DecidableEq (Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition)]
    (T : (Basis26.FourthRow.StaticIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index source.sharedA2
          source.finePartition → F2))
    (hT : ∀ fs, source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (T fs) 0)
        = source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs))
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition)) :
    T (Pi.single (Sum.inl psi) 1) = 0 := by
  classical
  funext k
  rcases k with head | (range | d)
  · exact shearFold_head_eq_zero A hnormal hUsup source T hT _ head
  · exact shearFold_a7Range_eq_zero A hnormal hUsup source T hT _ range
  · obtain ⟨j, hj⟩ :
        ∃ j : source.finePartition.delta1,
          Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j = d :=
      ⟨(Basis26.FourthRow.deltaOneIndexEquiv source.finePartition).symm d,
        (Basis26.FourthRow.deltaOneIndexEquiv
          source.finePartition).apply_symm_apply d⟩
    have hL := source.fourthSourceLiveMap_k4_deltaOneP A hnormal hUsup
      (T (Pi.single (Sum.inl psi) 1)) j
    have hR := fourthSourceLiveMap_a7Kernel_p1_eq_zero A hnormal hUsup source psi j
    have hcombined :
        T (Pi.single (Sum.inl psi) 1)
            (Sum.inr (Sum.inr
              (Basis26.FourthRow.deltaOneIndexEquiv
                source.finePartition j))) = 0 :=
      hL.symm.trans ((congrFun (hT (Pi.single (Sum.inl psi) 1))
        (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j)))).trans hR)
    rw [hj] at hcombined
    exact hcombined

/-- A shear-fold witness forces the live image of every A7-kernel generator to vanish. -/
theorem a7Kernel_liveMap_eq_zero_of_shearFold
    [DecidableEq (Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition)]
    (T : (Basis26.FourthRow.StaticIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index source.sharedA2
          source.finePartition → F2))
    (hT : ∀ fs, source.fourthSourceLiveMap A hnormal hUsup (Sum.elim (T fs) 0)
        = source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs))
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition)) :
    source.fourthSourceLiveMap A hnormal hUsup
        (Sum.elim 0 (Pi.single (Sum.inl psi) 1)) = 0 := by
  classical
  have hzero := shearFold_apply_a7Kernel_eq_zero A hnormal hUsup source T hT psi
  have h := hT (Pi.single (Sum.inl psi) 1)
  rw [hzero] at h
  have helim :
      (Sum.elim
          (0 : Basis26.FourthRow.K4Index source.sharedA2
            source.finePartition → F2)
          (0 : Basis26.FourthRow.StaticIndex source.sharedA2
            source.finePartition → F2) :
        Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) = 0 := by
    funext k
    rcases k with k | s <;> rfl
  rw [helim, map_zero] at h
  exact h.symm

end ShearRigidity

end Grassmann.Pseudorandom
