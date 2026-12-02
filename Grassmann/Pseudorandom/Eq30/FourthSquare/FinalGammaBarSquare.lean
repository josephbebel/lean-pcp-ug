import Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarPsiGuard
import Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare
import Grassmann.Pseudorandom.Eq30.Final.GammaBarStaticFrequency
import Grassmann.Pseudorandom.Eq30.FourthStep1.PaperFinalGammaBarBridge

/-!
# M₄ `Psi7b`-averaged square invariance under the final GammaBar

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). This is the M₄ counterpart of
`Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare`, and the second half of the
equation-(30) `GammaBar` clearing: the proof that, after the `z_{Ψ7b}` average, the M₄ square
in (30) does not depend on the `u_{Γ̄}` coordinates (`GammaBar`, the pure-left `u` variables
that are not pivots of `A₁₂`; their pivots are `Gamma`, `u_Γ`). *Semantic* coordinates are
the pure-left coordinates before Step 3 of §5.5 (which moves part of `A₁₁` into `A₁₂`)
re-splits `u` into `Γ` and `Γ̄`; *final* coordinates are those after it (adapted pure-left
basis `FinePartition.A11.FinalPureLeftBasis`). `Psi7b` are the `z_{Ψ₇b}` coordinates of the
rows `A₇b` of §5.5 Step 2, and *private `Q`* (`deltaQ`) the static `q_{Δ[2:m]}`
coordinates.

TR18-006 §7, footnote 4, says `u_{\bar\Gamma}` may be dropped from `λ₄` once
the `z_{Ψ7b}` expectation has been taken.  A statement in semantic coordinates would not give
blindness to the final `GammaBar`, because Step 3 re-splits `u`.

For M₂ the final statement follows by transport: semantic-`GammaBar` blindness, the
`replaceStaticGamma` transport, semantic-`Gamma` blindness, and `replaceStaticGamma_self`.
This works because M₂ is blind to the whole pure-left block
(`Basis26.Source.secondRow_gamma_eq_zero`).  For M₄ the middle step is false:
`u_Γ` is the M₄ pivot family `A₁₂ = {u_i + σ(q_{Ω₂}, v, w) ∣ i ∈ Γ}`
(`FinePartition.FourthRowRank.fourthGamma` is defined as the rank of the fourth row's pure-left
projection), so translating the `Gamma` values moves a `J₄` coordinate that no available
expectation averages over.  Moreover the semantic `GammaBar` readout does not annihilate
`NormalForm.BlockCount.fourthA2Kernel` (see
`Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarPsiGuard`).

The clearing is therefore proved directly in final coordinates. There the final `GammaBar`
coordinates vanish on `fourthAfterPQ` (A₁₂/A₁₃) and on the A₁₁ lifts (whose
pure-left content Step 3 absorbs into `Gamma`), leaving only the A₈/A₉/A₁₀
lifts. This is the paper's situation, and is why the clearing is a
`deltaQ`-averaged statement.

## Main results

* `finalPaperFourthBatchFourierCoeff_eq_semantic`: the final-coordinate M₄ batch
  coefficient in semantic coordinates;
* `finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq`: two fourth-row frequencies with equal
  `K4`, `Psi7b` and private-`Q` frequencies have equal final `GammaBar` frequency. It holds
  because `FinePartition.Step1.step1AmbientShear` is part of the basis-(26) chart, and fails in
  the unsheared ambient; see its docstring;
* `avg_qDelta_avg_psi_finalPaperFourthBatchFourierCoeff_sq_finalGammaBar_independent`:
  the `deltaQ`- and `Psi7b`-averaged M₄ square does not depend on the final `GammaBar`. This is
  the form used in equation (30), and the level at which TR18-006's footnote-4 argument runs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The final-coordinate M₄ batch coefficient, written in semantic coordinates. -/
theorem MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff_eq_semantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ target =
      MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBarValues)).2
        psiValues deltaP deltaQ target := by
  unfold MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff
    MainTheorem.Eq30.paperFourthBatchFourierCoeff
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]

/-- **Final `GammaBar` frequency from the `K4`, `Psi7b` and private-`Q` frequencies.**

Two fourth-row frequencies with equal `K4` source frequency, equal `Psi7b` frequency and equal
private-`Q` frequency have equal final `GammaBar` static frequency.

The corresponding statement for the semantic `GammaBar` block fails
(`Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarPsiGuard` explains why).  The final `Gamma`
block is the semantic one enlarged by `FinePartition.A11.ResidualGraph.absorbedCount`
(`FinalPureLeftBasis.finalGammaCount = FourthRowRank.fourthGamma + absorbedCount`), so the final
`GammaBar` block is a subspace of the semantic one and blindness to it is a strictly weaker
assertion.  The extra directions are the A₁₁ pure-left directions that §5.5 Step 3 moves into
`Gamma` because they cannot be cleared.  The weakening alone does not make the statement true:
in the unsheared ambient it fails (see below).  It holds because of the Step-1 shear built into
the basis-(26) chart.

## Proof

The `F2`-scalar fact is
`Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero`: a complete M₄
coefficient source whose `K4`, `Psi7b` and private-`Q` readouts vanish has vanishing Step-1
normalised final `GammaBar` kernel readout `FinePartition.Step1.step1GammaBarKernelReadout`.
It splits into five cases (A₈, A₁₀, A₁₁, A₁₂/A₁₃, and the `deltaQ`-absorbed A₉).

`FinePartition.Step1.step1AmbientShear` is the innermost factor of
`FinePartition.SevenBlockData.fullBasis26CoordinateEquiv`, so the paper's row-4 static
coordinates read the Step-1 normalised `Γ̄` block (`finalGammaBarStaticFrequency_paperRowFourth`)
and the vanishing applies through
`MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_complete_k4_psi_qDelta_eq`.  This matches
TR18-006, which applies Step 1 as an ambient substitution before the L/J/K split, so that all
four `λ̂ₛ` are read in the sheared coordinates.

## The statement fails in the unsheared ambient

The module `Grassmann.Pseudorandom.Eq30.FourthStep1.GammaBarResidue` computes the difference:

```text
step1GammaBarKernelReadout A H gammaBar x
  = finalGammaBarKernelReadout A H gammaBar x
      + finalGammaBarPureLeftCoordinate A H gammaBar
          (step1PCorrection A H (corePProjOnFourthA2Kernel A hPairDis x))
```

and `FinePartition.Step1.step1GammaBarKernelReadout_eq_finalGammaBarKernelReadout_iff` proves
that the two readouts agree on the whole post-A2 kernel iff the chosen A₈ and A₁₀ row lifts have
no `Γ̄` pure-left content. For complete M₄ sources,
`Basis26.Source.finalGammaBarKernelReadout_eq_step1Residue_of_k4_qDelta_zero` says that under
the hypotheses of this theorem the unsheared readout is exactly the Step-1 absorption term.

In the unsheared ambient that content is unconstrained.  The chosen A₁₀ lift
`FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))` satisfies all three
hypotheses against the zero source: it is in `NormalForm.BlockCount.fourthA2Kernel` by
construction (so its `K4` and `Ψ7b` readouts vanish) and its core-`Q` component is `q_{Ω₁}`
(`TriangularPartition.a10_snd`), not a `deltaTail` index.  Yet
`FinePartition.Step1.finalGammaBarKernelReadout_a10_eq_pureLeftCoordinate` gives its unsheared
readout as that row's own `σ(u)` content, whereas `step1GammaBarKernelReadout_a10_eq_zero` gives
zero after the shear.  `hk4` controls only the `p_{Δ₁}` half of the correction; the
`p_{Ω₁∪Ω₂}` coordinates lie in the fixed `outer` batch, which is not averaged.  Re-choosing the
lifts does not help (`finalGammaBarKernelReadout_lift_eq_of_corePQProj_eq`).

In the unsheared ambient the M₄ `Ψ7b`/private-`Q`-averaged square is blind to
the final `GammaBar` only up to a translation of the `outer` batch by the
Step-1 `p`-pivot absorption of that `GammaBar` value (TR18-006 §5.5 Step 1's
"`u` absorbed into the pivot `p`-variables"):

  avg deltaQ, avg psi, λ̂₄(outer,           gammaBar, psi, 0, deltaQ)²
    = avg deltaQ, avg psi, λ̂₄(outer + ρ gammaBar, 0,  psi, 0, deltaQ)²,

where `ρ` is the adjoint of the `GammaBar` block of
`FinePartition.Step1.step1PCorrection`, supported on the `p_{Ω₁ ∪ Ω₂}`
(`omegaP`) block inside `outer`.  This translation cannot be undone by
reindexing the `outer` average, because M₁ and M₃ read `p` coordinates
(`M₁x = g, r(1), v, p, u, y`, `M₃x = g, r(3), a, (p+q), u, w`) and are not
blind to it.  With the Step-1 shear in the chart, `step1PCorrection = 0`,
hence `ρ ≡ 0`. -/
theorem MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hk4 : dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
      dualFrequencyAction (data.fourthK4SourceMap hnormal) second)
    (hpsi : MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second))
    (hqDelta : MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    MainTheorem.Eq30.finalGammaBarStaticFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first) =
      MainTheorem.Eq30.finalGammaBarStaticFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second) := by
  classical
  -- The basis-(26) chart contains the Step-1 shear, so the paper's row-4 static
  -- coordinates read the Step-1 normalised `Γ̄` block, where the vanishing
  -- `step1FinalGammaBarFrequency_eq_of_complete_k4_psi_qDelta_eq` applies.
  rw [MainTheorem.Eq30.finalGammaBarStaticFrequency_paperRowFourth data hnormal
      first,
    MainTheorem.Eq30.finalGammaBarStaticFrequency_paperRowFourth data hnormal
      second]
  refine MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_complete_k4_psi_qDelta_eq
    data hnormal _ _ ?_ ?_ ?_
  · funext k
    have hk := congrFun hk4 k
    rw [Basis26.NormalForm.fourthK4SourceMap, ← dualFrequencyAction_comp,
      dualFrequencyAction_funLeft_apply] at hk
    exact hk
  · funext psi
    have hp := congrFun hpsi psi
    rw [← data.fourthSourceStaticFrequency_psi hnormal first psi,
      ← data.fourthSourceStaticFrequency_psi hnormal second psi]
    exact hp
  · funext delta
    have hd := congrFun hqDelta delta
    rw [← data.fourthSourceStaticFrequency_privateDelta hnormal first
        (Sum.inr delta),
      ← data.fourthSourceStaticFrequency_privateDelta hnormal second
        (Sum.inr delta)]
    exact hd

/-- **Final-coordinate M₄ `GammaBar` clearing.**  The private-`Q` average of the
final-coordinate M₄ `Psi7b`-averaged square, at private `P` zero, is the same for any two final
`GammaBar` assignments. This is the form used in equation (30), at the level of averaging that
TR18-006 footnote 4 uses.

The proof works directly in final coordinates: transporting the semantic-coordinate clearing
would need semantic-`Gamma` blindness, whereas the paper's Term 2 keeps `u_Γ` in the outer
expectation.  The `deltaQ` and `Psi7b` averages reduce the square to source pairs with equal
`K4` frequency, equal `Psi7b` frequency and equal private-`Q` frequency
(`avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs`).  The proof then
uses `finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` and
`paperRowSourceAmplitude_finalGammaBar_factor` to clear the final readout.

In the underlying readout, the Step-1 substitution `p_i ↦ p_i + σ(u)` clears the `A₈` and `A₁₀`
cases; the `A₁₁` and `A₁₂`/`A₁₃` cases also vanish, and `A₉` is handled by the private-`Q`
hypothesis (`step1GammaBarKernelReadout_eq_zero_of_a9_repr_eq_zero`). -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_finalPaperFourthBatchFourierCoeff_sq_finalGammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.FinalStaticGammaBar data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
            outer gammaBarValues psiValues 0 deltaQ target ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff data hnormal B F
            outer gammaBarValues' psiValues 0 deltaQ target ^ 2)) := by
  classical
  simp_rw [MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff_eq_semantic
    data hnormal B F outer]
  rw [MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    data hnormal B hB F _ _ target]
  rw [MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    data hnormal B hB F _ _ target]
  rw [← MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches
    data V outer gammaBarValues 0 0 0]
  rw [← MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches
    data V outer gammaBarValues' 0 0 0]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first = target
  · by_cases hsecond :
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second = target
    · by_cases hpsi :
          MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first) =
            MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second)
      · by_cases hq :
            MainTheorem.Eq30.staticQDeltaFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first) =
              MainTheorem.Eq30.staticQDeltaFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second)
        · have hgamma :
              MainTheorem.Eq30.finalGammaBarStaticFrequency data
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 first) =
                MainTheorem.Eq30.finalGammaBarStaticFrequency data
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 second) :=
            MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq
              data hnormal first second (hfirst.trans hsecond.symm) hpsi hq
          simp only [hfirst, hsecond, hpsi, hq, ite_true, mul_one]
          rw [MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor
            data B F (data.paperRows hnormal) 3 outer gammaBarValues 0 0 0
            first]
          rw [MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor
            data B F (data.paperRows hnormal) 3 outer gammaBarValues 0 0 0
            second]
          rw [MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor
            data B F (data.paperRows hnormal) 3 outer gammaBarValues' 0 0 0
            first]
          rw [MainTheorem.Eq30.paperRowSourceAmplitude_finalGammaBar_factor
            data B F (data.paperRows hnormal) 3 outer gammaBarValues' 0 0 0
            second]
          rw [hgamma]
          have hsq :
              hCharacter B
                  (MainTheorem.Eq30.finalGammaBarStaticFrequency data
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 3 second))
                  gammaBarValues ^ 2 = 1 :=
            hCharacter_sq B _ gammaBarValues
          have hsq' :
              hCharacter B
                  (MainTheorem.Eq30.finalGammaBarStaticFrequency data
                    (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                      (data.paperRows hnormal) 3 second))
                  gammaBarValues' ^ 2 = 1 :=
            hCharacter_sq B _ gammaBarValues'
          rw [MainTheorem.Eq30.mul_mul_mul_of_sq_eq_one hsq,
            MainTheorem.Eq30.mul_mul_mul_of_sq_eq_one hsq']
        · simp only [hq, ite_false, mul_zero]
      · simp only [hpsi, ite_false, mul_zero, zero_mul]
    · simp only [hsecond, ite_false, mul_zero, zero_mul]
  · simp only [hfirst, ite_false, mul_zero, zero_mul]

end Grassmann.Pseudorandom
