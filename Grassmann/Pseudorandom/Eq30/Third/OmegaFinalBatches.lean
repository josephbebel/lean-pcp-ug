import Grassmann.Pseudorandom.Eq30.Third.OmegaAmplitude
import Grassmann.Pseudorandom.Eq30.Physical.DeltaDependence
import Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation

/-!
# The private `P`/`Q` sum law in final static coordinates

`Eq30.Third.OmegaAmplitude` proves, in the static batch coordinates before Step 3 of §5.5 of
Khot–Minzer–Safra (ECCC TR18-006), that the `M₃` character is unchanged under

```text
staticAssignmentOfBatches ((core, pΩ), qΩ) γ̄ ψ Δ_P Δ_Q
  ↦ staticAssignmentOfBatches ((core, 0), pΩ + qΩ) γ̄ ψ 0 (Δ_P + Δ_Q)
```

This file transfers that identity to the final batch coordinates after Step 3, i.e. to
`semanticStaticOfFinalBatches`, and also sets `ψ` to `0` there
(`thirdSplitRowFourierCoeff_finalBatches_privatePQ_sum`). The transfer uses
`semanticStaticOfFinalBatches_eq_staticBatches`: the transport
`(data.semanticOuterGammaBarEquivFinal V).symm` acts only on the `Gamma`/`GammaBar` pair, so the two
`Ω` halves of the outer assignment pass through unchanged, and the reconstructed core and
`GammaBar` batch do not depend on them.

The last section records how the two `Ω` halves sit in the split `termOneStaticOuterEquiv` of the
final outer assignment into a common part, an `M1`-private part and an `M3`-private part.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The `P` half of `Ω` in a final static outer assignment is unchanged by the inverse Step-3
transport. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaP
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.1.2 =
      outer.1.2 := rfl

/-- The `Q` half of `Ω` in a final static outer assignment is unchanged by the inverse Step-3
transport. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_omegaQ
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.2 =
      outer.2 := rfl

/-- The static core reconstructed by the inverse Step-3 transport does not depend on either `Ω`
half. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_omega_indep
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm
        (((outer.1.1, pOmega), qOmega), gammaBar)).1.1.1 =
      ((data.semanticOuterGammaBarEquivFinal V).symm
        (outer, gammaBar)).1.1.1 := rfl

/-- The `GammaBar` batch reconstructed by the inverse Step-3 transport does not depend on either
`Ω` half. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_omega_indep
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    ((data.semanticOuterGammaBarEquivFinal V).symm
        (((outer.1.1, pOmega), qOmega), gammaBar)).2 =
      ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2 :=
  rfl

/-- A final static batch whose outer assignment has `Ω` halves `pOmega`, `qOmega` is the static
assignment, in the coordinates before Step 3, whose outer assignment has the same `Ω` halves and
whose core and `GammaBar` batch are the ones reconstructed from `(outer, gammaBar)`. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V
        ((outer.1.1, pOmega), qOmega) gammaBar psi deltaP deltaQ =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
        ((((data.semanticOuterGammaBarEquivFinal V).symm
            (outer, gammaBar)).1.1.1, pOmega), qOmega)
        (((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2)
        psi deltaP deltaQ := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticBatches,
    ← Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_core_omega_indep
      data V outer pOmega qOmega gammaBar,
    ← Basis26.NormalForm.semanticOuterGammaBarEquivFinal_symm_gammaBar_omega_indep
      data V outer pOmega qOmega gammaBar]
  have hfst : ((data.semanticOuterGammaBarEquivFinal V).symm
      (((outer.1.1, pOmega), qOmega), gammaBar)).1 =
      ((((data.semanticOuterGammaBarEquivFinal V).symm
        (((outer.1.1, pOmega), qOmega), gammaBar)).1.1.1, pOmega), qOmega) := rfl
  exact congrArg (fun o => MainTheorem.Eq30.staticAssignmentOfBatches data V o
    ((data.semanticOuterGammaBarEquivFinal V).symm
      (((outer.1.1, pOmega), qOmega), gammaBar)).2 psi deltaP deltaQ) hfst

/-- The `P`/`Q` sum law at final batches. For an orthogonal pairing `B`, the `M₃` split-row Fourier
coefficient at a final static batch is unchanged when the private `P`/`Q` pair (the two `Ω` halves
of the outer assignment and the two `Δ_[2:m]` batches) is replaced by `(0, P + Q)` and the `Ψ₇b`
batch by `0`.

This extends `thirdSplitRowFourierCoeff_finalBatches_zeroPsi_deltaSum`, which changes only the two
`Δ` batches (and `Ψ₇b`). -/
theorem MainTheorem.Eq30.thirdSplitRowFourierCoeff_finalBatches_privatePQ_sum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psi : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((outer.1.1, pOmega), qOmega) gammaBar psi deltaP deltaQ)
        liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
        (data.paperRows hnormal) 2
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
          ((outer.1.1, 0), fun i => pOmega i + qOmega i) gammaBar 0 0
          (fun d => deltaP d + deltaQ d)) liveFrequency := by
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_omegaSplit,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2,
    MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F (data.paperRows hnormal) 2]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  have hsum := MainTheorem.Eq30.thirdRowFiber_privatePQ_sum
    data hnormal B F (data.paperRows hnormal) (fun _ => rfl)
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).1.1.1
    pOmega qOmega
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2
    psi deltaP deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 2) liveFrequency
  rw [hsum]
  exact MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
    data hnormal B F (data.paperRows hnormal) (fun _ => rfl) 2 (Or.inr rfl)
    ((((data.semanticOuterGammaBarEquivFinal V).symm
      (outer, gammaBar)).1.1.1, 0), fun i => pOmega i + qOmega i)
    ((data.semanticOuterGammaBarEquivFinal V).symm (outer, gammaBar)).2
    psi 0 0 (fun d => deltaP d + deltaQ d)
    (MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 2) liveFrequency

/-! ## The `Ω` halves under the split into common and private outer blocks -/

/-- The reindexing of the duplicated `Ω` index by the equal block counts
(`data.countsMatch.omega1_eq`, `data.countsMatch.omega2_eq`), as used by
`termOneStaticCountEquiv`. On either `Ω` half, `termOneStaticOuterEquiv` acts by this
reindexing. -/
def MainTheorem.Eq30.termOneOmegaIndexEquiv (data : Basis26.NormalForm A) :
    (Fin data.source.omega1Count ⊕ Fin data.source.omega2Count) ≃
      (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2) :=
  Equiv.sumCongr (finCongr data.countsMatch.omega1_eq.symm)
    (finCongr data.countsMatch.omega2_eq.symm)

/-- The `P`-copy `Ω` half of the reconstructed final outer assignment is the
`Ω` part of the M1-private block, reindexed by block counts. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaP
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).1.2 =
      fun o => first (Sum.inr (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)) :=
  rfl

/-- The `Q`-copy `Ω` half of the reconstructed final outer assignment is the
`Ω` part of the M3-private block, reindexed by block counts. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaQ
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V) :
    ((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, first), third)).2 =
      fun o => third (Sum.inr (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)) :=
  rfl

/-- Replacing the `Ω` parts of the `M1`-private and `M3`-private blocks by `pOmega` and `qOmega`
replaces exactly the two `Ω` halves of the reconstructed final outer assignment (reindexed by
`termOneOmegaIndexEquiv`) and leaves its static core unchanged. -/
theorem MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omega_replace
    (data : Basis26.NormalForm A) (V : Type v)
    (common : MainTheorem.Eq30.TermOneCommonOuterIndex data → V)
    (first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V)
    (third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V)
    (pOmega qOmega :
      (Fin data.HN.carriers.omega1 ⊕ Fin data.HN.carriers.omega2) → V) :
    (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        ((common, Sum.elim (fun i => first (Sum.inl i)) pOmega),
          Sum.elim (fun i => third (Sum.inl i)) qOmega) =
      ((((MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
            ((common, first), third)).1.1,
          fun o => pOmega (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)),
        fun o => qOmega (MainTheorem.Eq30.termOneOmegaIndexEquiv data o)) :=
  rfl

end Grassmann.Pseudorandom
