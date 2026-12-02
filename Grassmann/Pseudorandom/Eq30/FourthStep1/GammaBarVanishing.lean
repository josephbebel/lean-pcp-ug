import Grassmann.Pseudorandom.FinePartition.Step1.GammaBarKernelVanishing
import Grassmann.Pseudorandom.Eq30.FourthSource.TailShear
import Grassmann.Pseudorandom.Eq30.FourthSource.DeltaOneReadout

/-!
# Step-1 `GammaBar` vanishing for a fourth (`M₄`) coefficient source

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §7. This file lifts the geometric statement of the
module `Grassmann.Pseudorandom.FinePartition.Step1.GammaBarKernelVanishing` to a complete `M₄`
coefficient source `f` (an `M₄` coefficient vector written as its `K₄` part and its static
part), which is where the equation-(30) guards are stated. `GammaBar` denotes the coordinates
`u_{Γ̄}`, the pure-left `u` variables outside the `A₁₂` pivots `Γ`.

`FinePartition.Step1.step1GammaBarKernelReadout_eq_zero_of_a9_repr_eq_zero`
says: a post-A.2 fourth-row kernel vector (a fourth-row coefficient vector left after the seven
Lemma A.2 blocks `A₁ … A₇` are removed) whose `A₉` kernel-basis coordinates vanish has vanishing
Step-1 normalised final `GammaBar` readout. This file identifies those `A₉` coordinates with the
source's private-`Q` readout (its coordinates on the static `q_{Δ_{[2:m]}}` batch), so that the
three equation-(30) guards

* `hk4`      — vanishing `K4` source coordinates,
* `hpsi`     — vanishing `Psi7b` readouts (the `z_{Ψ₇b}` coordinates of `A₇b`),
* `hqDelta`  — vanishing private-`Q` readouts,

together force the Step-1 `GammaBar` readout to vanish.

This is §5.5 read on the Fourier side: after Step 1 the `u`-variables are absorbed into the
pivot `p`-variables (`A₈`, `A₁₀`) and after Step 3 the residual `A₁₁` pure-left content is
absorbed into `Γ`, so the only `u` left in the fourth-row kernel sits on
`A₉ = B₂ ∪ … ∪ B_m`, and the paper's `(p_{Δ_s}, q_{Δ_s})` Cauchy–Schwarz (here `hqDelta`)
removes it.

The `A₉` coordinates are computed by
`Basis26.FourthKernelBasis.fourthKernelBasis_repr_fine` followed by
`FinePartition.a9Coeff_eq_zero_of_a8Coeff_qTail_eq_zero`, whose `A₈` hypothesis
is supplied by `hk4` through
`Basis26.Source.fourthK4Source_deltaOne_eq_pDeltaOne`, as in
`Basis26.Source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_k4_psi_zero`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- **The `A₉` kernel coordinates of an `M₄` source vanish under the `K4` and
private-`Q` guards.**

`hk4` kills the `A₈` coefficients (via `fourthK4Source_deltaOne_eq_pDeltaOne`)
and `hqDelta` kills the `Q`-tail coordinates; Lemma A.3 triangularity
together with terminal `Q`-support then forces every `A₉` coefficient to
vanish. -/
theorem Basis26.Source.fourthKernelBasis_repr_a9_eq_zero_of_k4_qDelta_zero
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hk4 :
      (fun k : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition => f (Sum.inl k)) = 0)
    (hqDelta : ∀ t : source.finePartition.deltaTail,
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inr (source.deltaTailIndexEquiv t)) f = 0)
    (t : source.finePartition.deltaTail) :
    (Basis26.FourthKernelBasis.fourthKernelBasis A source.finePartition).repr
        (⟨(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun.symm f, hkernel⟩ :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))) = 0 := by
  classical
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  let kernelCoefficient :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨coefficient, hkernel⟩
  let pq : NormalForm.BlockCount.corePQBlock A hPairDis :=
    Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A kernelCoefficient
  -- `hk4` kills the A₈ coefficients.
  have hA8 (j : source.finePartition.delta1) :
      source.finePartition.wBasis.repr pq
          (Sum.inl (Sum.inl (Sum.inl j))) = 0 := by
    rw [FinePartition.a8Coeff_eq_pDeltaOne]
    change source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis coefficient)
          (FinePartition.delta1PIndex source.finePartition j) = 0
    rw [← source.fourthK4Source_deltaOne_eq_pDeltaOne A f hkernel j]
    exact congrFun hk4
      (Sum.inr (Sum.inr
        (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j)))
  -- `hqDelta` kills the Q-tail coordinates.
  have hQ (j : source.finePartition.deltaTail) :
      source.finePartition.qBasis.repr pq.1.2
          (FinePartition.deltaTailQIndex source.finePartition j) = 0 := by
    have hread :=
      source.fourthSourcePrivateDeltaReadout_qDeltaTail A hnormal hUsup f j
    have ha2 :=
      Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
        (U := U) A coefficient hkernel
    have hzero := hqDelta j
    rw [hread,
      FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
        A U _ _ ha2,
      FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
        A U _ _ ha2] at hzero
    exact hzero
  -- Lemma A.3 triangularity then forces the A₉ coefficients to vanish.
  have ha9 :=
    FinePartition.a9Coeff_eq_zero_of_a8Coeff_qTail_eq_zero
      source.finePartition source.terminalQ.2 pq hA8 hQ
  rw [Basis26.FourthKernelBasis.fourthKernelBasis_repr_fine A
    source.finePartition kernelCoefficient (Sum.inl (Sum.inl (Sum.inr t)))]
  exact ha9 t

/-- **Step-1 `GammaBar` vanishing for an M4 source.**

A complete M4 coefficient source whose `K4`, `Psi7b` and private-`Q` readouts
all vanish has vanishing Step-1 normalised final `GammaBar` readout.

This is the `F2`-coefficient form of
`MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_k4_psi_qDelta_eq`, which is the
`V`-valued pair statement used to clear the M4 `GammaBar` block in equation (30). It concerns the
final (Step-1 normalised) `GammaBar` block. The corresponding pointwise statement for the
pre-Step-3 semantic `GammaBar` block does not follow in this model; the module docstring of
`Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarPsiGuard` explains why.

`hkernel` is not an extra assumption: it is the conclusion of
`Basis26.Source.fourthSourceCoefficient_mem_fourthA2Kernel` applied to `hk4`
and `hpsi`, and is passed explicitly only so that the subtype element in the
conclusion can be named. -/
theorem Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hk4 :
      (fun k : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition => f (Sum.inl k)) = 0)
    (hqDelta : ∀ t : source.finePartition.deltaTail,
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inr (source.deltaTailIndexEquiv t)) f = 0)
    (gammaBar :
      FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
        (hPairDis := hPairDis) source.finePartition) :
    FinePartition.Step1.step1GammaBarKernelReadout A source.finePartition
        gammaBar
        (⟨(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun.symm f, hkernel⟩ :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis) = 0 := by
  classical
  refine FinePartition.Step1.step1GammaBarKernelReadout_eq_zero_of_a9_repr_eq_zero
    A source.finePartition gammaBar _ ?_
  intro t
  exact source.fourthKernelBasis_repr_a9_eq_zero_of_k4_qDelta_zero
    A hnormal hUsup f hkernel hk4 hqDelta t

end Grassmann.Pseudorandom
