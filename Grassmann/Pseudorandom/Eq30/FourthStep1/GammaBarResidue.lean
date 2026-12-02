import Grassmann.Pseudorandom.Eq30.FourthStep1.GammaBarVanishing

/-!
# The Step-1 residue of the final `GammaBar` readout

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The paper reads the final pure-left coordinates in
the form-(18) ambient after the §5.5 Step-1 substitution `p_i ↦ p_i + σ_i(u)`.  This file compares
that reading with the reading in the unsheared ambient of `Basis26.NormalForm`, and computes the
difference. Here `GammaBar` (`Γ̄`) is the set of pure-left `u` variables outside the `A₁₂`
pivots `Γ`; the *final* `GammaBar` coordinates are those after Step 3 of §5.5. The post-A.2
fourth-row kernel `NormalForm.BlockCount.fourthA2Kernel` is the space of fourth-row coefficient
vectors left after the seven Lemma A.2 blocks `A₁ … A₇` are removed; the families `A₈ … A₁₁` of
basis (19) come from Lemma A.3.

## The residue

`FinePartition.Step1.step1PureLeftProjOnFourthA2Kernel` is by construction
`pureLeftProjOnFourthA2Kernel + step1PCorrection ∘ corePProjOnFourthA2Kernel`,
so on the post-A.2 fourth-row kernel

```text
step1GammaBarKernelReadout A H gammaBar x
  = finalGammaBarKernelReadout A H gammaBar x
      + finalGammaBarPureLeftCoordinate A H gammaBar
          (step1PCorrection A H (corePProjOnFourthA2Kernel A hPairDis x)).
```

`step1PCorrection` is supported on the `Δ₁` and `Ω₁ ⊕ Ω₂` matched `p`-pivots, where its value
is the pure-left content of the corresponding A₈ and A₁₀ row lift
(`FinePartition.Step1.step1Value`).  Hence the difference is controlled by finitely many `F₂`
scalars, and `step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_iff` shows that the two
readouts agree exactly when those scalars vanish, i.e. when the chosen A₈ and A₁₀ rows are
`u_{Γ̄}`-free. TR18-006's Step 1 arranges this; the unsheared ambient does not.

## Consequence for the `M₄` `GammaBar` clearing in the unsheared ambient

The basis-(26) chart `FinePartition.SevenBlockData.fullBasis26CoordinateEquiv` contains
`FinePartition.Step1.step1AmbientShear`, so there `step1PCorrection = 0`, the residue vanishes,
and `MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` holds. The rest of
this section concerns the unsheared ambient.

`FinePartition.FourthRowRank.fourthGamma` is defined as
`finrank (range (pureLeftProjOnFourthAfterPQ A hPairDis))`, so `Γ` is the pure-left content of
the A₁₂/A₁₃ residual alone, and `FinePartition.A11.FinalPureLeftBasis.finalGammaFamily` extends
it only by representatives of the absorbed A₁₁ rows.  In basis (19)
`A₈ = {p_i + σ(q) + σ(v,u,w)}` and `A₁₀ = {p_i + σ(q_{Ω₁}) + σ(v,u,w)}` contain arbitrary
`σ(u)`, hence a generically nonzero `Γ̄` component.

The chosen A₁₀ row lift `fineCorePQLift A H (Sum.inl (Sum.inr o))` lies in
`NormalForm.BlockCount.fourthA2Kernel` by construction, so it satisfies the three hypotheses of
`MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` (its `K4` head/range and
`Ψ₇b` readouts vanish because it is in the kernel, and its core-`Q` component is `q_{Ω₁}` by
`TriangularPartition.a10_snd`, not a `deltaTail` index).  Yet
`step1GammaBarKernelReadout_a10_eq_zero` gives `0` for the sheared readout while
`finalGammaBarKernelReadout_a10_eq_pureLeftCoordinate` gives the A₁₀ row's own `Γ̄` content for
the unsheared one.  So the unsheared form of that statement is false unless this content
vanishes, and no later average can clear it: the `Ω` `p`-coordinates lie in the fixed `outer`
batch (the static coordinates outside the `GammaBar`, `Psi7b` and private-`Δ` batches).

Re-choosing the lifts does not help: `finalGammaBarKernelReadout` is a function of the core
`(p,q)` image alone (`finalGammaBarKernelReadout_lift_eq_of_corePQProj_eq`), and the sheared
vector `Φ x` leaves the fourth-row form-(18) submodule because the pure-left axes belong to `M₁`'s
row space (`Basis26.pureLeftAxis_mem_firstRowSpace`).  What is needed is the ambient basis change
itself, which is why `FinePartition.Step1.step1AmbientShear` is composed into the basis-(26)
chart, as `FinePartition.Step1.step1YAmbientShear` is.

For a complete `M₄` coefficient source (an `M₄` coefficient vector written as its `K₄` part and
its static part),
`Basis26.Source.finalGammaBarKernelReadout_eq_step1Residue_of_k4_qDelta_zero` (at the end of this
file) says that under these hypotheses the unsheared final `GammaBar` readout equals the Step-1
`p`-pivot absorption term.
-/

noncomputable section

namespace Grassmann.Pseudorandom
open Boolean



namespace FinePartition.Step1

open FinePartition.A11.ResidualGraph
open Grassmann.Pseudorandom.FinePartition.A11.FinalPureLeftBasis Boolean

/-- The final-`GammaBar` coordinate of a pure-left form-(18) coefficient, in
the same `finalPureLeftBasis` that
`FinePartition.A11.FinalPureLeftBasis.finalGammaBarKernelReadout` and
`FinePartition.Step1.step1GammaBarKernelReadout` use. -/
def finalGammaBarPureLeftCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    FinePartition.FourthRowRank.PureLeftCoeff A →ₗ[F2] F2 :=
  (Finsupp.lapply
      (Sum.inr gammaBar :
        FinalGammaIndex A (hPairDis := hPairDis) H ⊕
          FinalGammaBarIndex A (hPairDis := hPairDis) H)).comp
    ((finalPureLeftBasis A H).repr.toLinearMap)

/-- **The Step-1 residue.**  Reading the final `GammaBar`
coordinate in the Step-1 normalised ambient differs from reading it in the
unsheared ambient by the `GammaBar` coordinate of the Step-1 `p`-pivot
absorption applied to the core-`p` readout. -/
theorem step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_add_residue
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    step1GammaBarKernelReadout A H gammaBar x =
      finalGammaBarKernelReadout A H gammaBar x +
        finalGammaBarPureLeftCoordinate A H gammaBar
          (step1PCorrection A H (corePProjOnFourthA2Kernel A hPairDis x)) := by
  simp only [step1GammaBarKernelReadout, finalGammaBarKernelReadout,
    step1PureLeftProjOnFourthA2Kernel, finalGammaBarPureLeftCoordinate,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, Finsupp.lapply_apply,
    LinearEquiv.coe_toLinearMap]

/-- **A₈ in closed form.**  The unsheared final `GammaBar` readout of the chosen
A₈ row lift is that row's own pure-left `Γ̄` content, the `σ(u)` that
Step 1 absorbs into the `p_{Δ₁}` pivot. -/
theorem finalGammaBarKernelReadout_a8_eq_pureLeftCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (d : H.delta1) :
    finalGammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inl d)))) =
      finalGammaBarPureLeftCoordinate A H gammaBar
        (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inl (Sum.inl d)))) := rfl

/-- **A₁₀ in closed form.**  The unsheared final `GammaBar` readout of the
chosen A₁₀ row lift is that row's own pure-left `Γ̄` content.  Compare
`step1GammaBarKernelReadout_a10_eq_zero`, which is `0`: together they show that
`finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` would fail in the unsheared ambient. -/
theorem finalGammaBarKernelReadout_a10_eq_pureLeftCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (o : H.omega1 ⊕ H.omega2) :
    finalGammaBarKernelReadout A H gammaBar
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) =
      finalGammaBarPureLeftCoordinate A H gammaBar
        (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr o))) := rfl

/-- The Step-1 absorption map has vanishing final `GammaBar` coordinate as soon
as the A₈ and A₁₀ rows are `Γ̄`-free: `step1Value` is zero on the `Δ₀` and
`Δ_{[2:m]}` blocks, so those two families exhaust the matched `p`-basis. -/
theorem finalGammaBarPureLeftCoordinate_step1PCorrection_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H)
    (h8 : ∀ d : H.delta1,
      finalGammaBarPureLeftCoordinate A H gammaBar
        (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inl (Sum.inl d)))) = 0)
    (h10 : ∀ o : H.omega1 ⊕ H.omega2,
      finalGammaBarPureLeftCoordinate A H gammaBar
        (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr o))) = 0)
    (p : NormalForm.BlockCount.CoreP A) :
    finalGammaBarPureLeftCoordinate A H gammaBar (step1PCorrection A H p) = 0 := by
  have hbasis : ∀ s : H.ι,
      finalGammaBarPureLeftCoordinate A H gammaBar
        (step1PCorrection A H (H.pBasis s)) = 0 := by
    intro s
    rw [step1PCorrection_pBasis]
    rcases hs : H.partition s with ((((_ | d) | _) | o) | o)
    · simp [step1Value]
    · simpa [step1Value] using h8 d
    · simp [step1Value]
    · simpa [step1Value] using h10 (Sum.inl o)
    · simpa [step1Value] using h10 (Sum.inr o)
  have hcomp :
      (finalGammaBarPureLeftCoordinate A H gammaBar).comp (step1PCorrection A H) =
        (0 : NormalForm.BlockCount.CoreP A →ₗ[F2] F2) :=
    H.pBasis.ext fun s => by simpa using hbasis s
  simpa using DFunLike.congr_fun hcomp p

/-- **When the sheared and unsheared readouts agree.**  The Step-1 normalised and the unsheared
final `GammaBar` readouts agree on the whole post-A.2 fourth-row kernel if and only if the chosen
A₈ and A₁₀ rows have no `Γ̄` pure-left content.

In Step-1 `p`-pivot coordinates the two conditions hold by construction
(`pureLeftProj_step1AmbientShear_a8`, `pureLeftProj_step1AmbientShear_a10`); in the unsheared
ambient those scalars are unconstrained. -/
theorem step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_iff
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    (∀ x : NormalForm.BlockCount.fourthA2Kernel A hPairDis,
        step1GammaBarKernelReadout A H gammaBar x =
          finalGammaBarKernelReadout A H gammaBar x) ↔
      ((∀ d : H.delta1,
          finalGammaBarPureLeftCoordinate A H gammaBar
            (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inl (Sum.inl d)))) = 0) ∧
        (∀ o : H.omega1 ⊕ H.omega2,
          finalGammaBarPureLeftCoordinate A H gammaBar
            (fineCorePQLiftPureLeft A H (Sum.inl (Sum.inr o))) = 0)) := by
  constructor
  · intro heq
    refine ⟨fun d => ?_, fun o => ?_⟩
    · rw [← finalGammaBarKernelReadout_a8_eq_pureLeftCoordinate A H gammaBar d,
        ← heq]
      exact step1GammaBarKernelReadout_a8_eq_zero A H gammaBar d
    · rw [← finalGammaBarKernelReadout_a10_eq_pureLeftCoordinate A H gammaBar o,
        ← heq]
      exact step1GammaBarKernelReadout_a10_eq_zero A H gammaBar o
  · rintro ⟨h8, h10⟩ x
    rw [step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_add_residue,
      finalGammaBarPureLeftCoordinate_step1PCorrection_eq_zero A H gammaBar h8 h10,
      add_zero]

end FinePartition.Step1

/-- **The unsheared `M₄` `GammaBar` readout is the Step-1 residue.**  Let `f` be a complete `M₄`
coefficient source whose reconstructed coefficient lies in the post-A.2 fourth-row kernel and
whose `K4` coordinates and private-`Q` readouts vanish. Then its unsheared final `GammaBar`
kernel readout equals the `GammaBar` coordinate of the Step-1 `p`-pivot absorption term.

The proof combines `Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero`
(the Step-1 normalised readout is `0`) with the residue identity. By
`FinePartition.Step1.step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_iff`, the residue
vanishes exactly when the chosen A₈ and A₁₀ rows are `Γ̄`-free. -/
theorem Basis26.Source.finalGammaBarKernelReadout_eq_step1Residue_of_k4_qDelta_zero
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
    FinePartition.A11.FinalPureLeftBasis.finalGammaBarKernelReadout A
        source.finePartition gammaBar
        (⟨(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun.symm f, hkernel⟩ :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis) =
      FinePartition.Step1.finalGammaBarPureLeftCoordinate A
        source.finePartition gammaBar
        (FinePartition.Step1.step1PCorrection A source.finePartition
          (FinePartition.Step1.corePProjOnFourthA2Kernel A hPairDis
            (⟨(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
                source.finePartition).equivFun.symm f, hkernel⟩ :
              NormalForm.BlockCount.fourthA2Kernel A hPairDis))) := by
  have hzero :=
    source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero
      A hnormal hUsup f hkernel hk4 hqDelta gammaBar
  rw [FinePartition.Step1.step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_add_residue]
    at hzero
  exact (add_eq_zero_iff_eq_of_f2 _ _).mp hzero

end Grassmann.Pseudorandom
