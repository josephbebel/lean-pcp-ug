import Grassmann.Pseudorandom.Eq30.FourthPsi.K4Square
import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaOrthogonality

/-!
# The M₄ `GammaBar` clearing and the private-`Q`-averaged pair sum

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006): §7, the paragraphs after equation (29), and
footnote 4 there. In this file `GammaBar` (`Γ̄`) indexes the pure-left `u` variables that are
not pivots of `A₁₂` (those are `Gamma`, `Γ`); *semantic* `Γ`/`Γ̄` coordinates are taken
before §5.5 Step 3 re-splits `u`, *final* ones after it. `Psi7b` are the `z_{Ψ₇b}`
coordinates of the rows `A₇b` of §5.5 Step 2, *private `Q`* (`deltaQ`) the static
`q_{Δ[2:m]}` coordinates, and the post-A2 kernel
`NormalForm.BlockCount.fourthA2Kernel` is the span of the lifts of `A₈ … A₁₃`.

The paper justifies dropping `u_{\bar\Gamma}` from `λ₄` as follows:

> Next, we Cauchy-Schwartz over `u_{\bar Γ}`.  This is possible since it
> appears explicitly only in `J₁, J₃`.  It appears in `J₄` implicitly as part
> of several `σ(·)` terms, but all those terms got "ignored" or "eliminated"
> in prior steps!

and the prior step in question is the `z_{Ψ7b}` Cauchy--Schwarz:

> in `λ₄`, the variables `z_{Ψ7b}` actually appear along with additional
> `σ(p_{Δ[2:m]}, u)` terms. … once Cauchy-Schwarz, i.e. expectation over
> `z_{Ψ7b}`, is applied, we can ignore these `σ(·)` terms henceforth.

## The pointwise reading fails

A pointwise reading of this step would say: two complete M₄ sources with the same K4 target and
the same `Psi7b` frequency have the same semantic `GammaBar` frequency; equivalently,
`Basis26.Source.fourthSourceGammaBarReadout` annihilates `NormalForm.BlockCount.fourthA2Kernel`.
This does not hold. The readout is a pure-left (`u`) coordinate functional: it reads the
pure-left block (`FinePartition.FourthRowRank.pureLeftProj`) at the index
`Basis26.Source.gammaBarStaticIndex`, while `FinePartition.FourthRowRank.fourthGamma` is the rank
of the pure-left projection of `fourthAfterPQ` (the A₁₂/A₁₃ residual after the mixed `p,q`
pivots are removed) and `fourthGammaBar` is a complement of that range. Two facts prevent the
vanishing.

1. The A₈–A₁₁ row lifts `FinePartition.CorePQLift.fineCorePQLift` are specified only by their
   core-`(p,q)` image (`FinePartition.CorePQLift.corePQProjOnFineCorePQLift`), and their
   pure-left coordinates need not vanish; in the paper's final form (§5.4)
   `A₉ = B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u) …}` contains `u`.  Step 3 absorbs the pure-left
   content of the A₁₁ lifts into `Gamma` (`FinePartition.A11.ResidualGraph.residualProjection`,
   `absorbedCount`), and only of A₁₁.
2. The semantic `Gamma`/`GammaBar` split is a relabeling of the original pure-left axes, while
   the final split uses the adapted final basis (see
   `Basis26.NormalForm.finalToSemanticPureLeftCoordinateEquiv`). The semantic `GammaBar` readout
   therefore does not vanish even on `fourthAfterPQ`.

## The averaged statement

Footnote 4 and the `u_{\bar\Gamma}` sentence are the analytic step "ignore the `σ(·)` terms",
not a linear-algebra vanishing statement about the M₄ row: `u_{\bar\Gamma}` reaches `J₄` only
through `A₉`'s `σ(v,u)`, i.e. as a translation of the `q_{Δ[2:m]}` block, and by the time of the
`u_{\bar\Gamma}` Cauchy--Schwarz the expectation over `(p_{Δ_s}, q_{Δ_s})` has already been
taken.  The translation-invariance argument is therefore available only after the
private-`Delta` average.

This file proves the `deltaQ`-averaged pair-sum expansion
`avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs`, on which the
final-coordinate clearing
`avg_qDelta_avg_psi_finalPaperFourthBatchFourierCoeff_sq_finalGammaBar_independent` is built.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Cancelling a common sign from a product of two amplitudes. -/
theorem MainTheorem.Eq30.mul_mul_mul_of_sq_eq_one {c a b : ℝ} (h : c ^ 2 = 1) :
    c * a * (c * b) = a * b := by
  linear_combination a * b * h


/-- The private-`Q` character factors from one M₄ source amplitude taken at
private `P` zero.  This is
`MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor` with `deltaP = 0`,
where the private-`P` character is the character at the zero assignment. -/
theorem MainTheorem.Eq30.fourthSourceAmplitude_qDelta_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F
        (data.paperRows hnormal) 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 0 deltaQ) frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency)
          (((((0, 0), 0), 0), deltaQ)) *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 0 0) frequency := by
  rw [MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor data hnormal B F
    outer gammaBarValues 0 deltaQ frequency]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.StaticPsi data V)), 0), 0) :
        CleanKStaticBatchAssignment V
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
          data.source.a7KernelCount) = 0 := rfl
  rw [hzero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring

/-- **The `deltaQ`- and `Psi7b`-averaged M₄ square as a pair sum.**  At private `P` zero, the
average over private `Q` and `Psi7b` of the squared M₄ batch coefficient at `target` equals the
sum over pairs `(first, second)` of fourth-row frequencies of the product of their source
amplitudes at the zero private assignment, restricted to pairs whose `K4` source frequencies both
equal `target` and which have equal `Psi7b` and equal private-`Q` frequencies.

The proof averages
`MainTheorem.Eq30.avg_paperFourthBatchFourierCoeff_sq_eq_psiGuardedSourcePairs` once more over
private `Q`; by `MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq` this adds the
indicator of equal private-`Q` frequency.  This is the Fourier-side form of TR18-006's
`(p_{Δ_s}, q_{Δ_s})` Cauchy--Schwarz, the step that lets the paper ignore the
`σ(p_{Δ[s+1:m]}, v, u)` terms of `A₉ = B_s`. -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
            gammaBarValues psiValues 0 deltaQ target ^ 2)) =
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 0) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 0) second *
          (if dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
              target then 1 else 0) *
          (if dualFrequencyAction (data.fourthK4SourceMap hnormal) second =
              target then 1 else 0) *
          (if MainTheorem.Eq30.staticPsiFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first) =
              MainTheorem.Eq30.staticPsiFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second) then 1 else 0) *
          if MainTheorem.Eq30.staticQDeltaFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first) =
              MainTheorem.Eq30.staticQDeltaFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second) then 1 else 0 := by
  classical
  simp_rw [MainTheorem.Eq30.avg_paperFourthBatchFourierCoeff_sq_eq_psiGuardedSourcePairs
    data hnormal B hB F outer gammaBarValues 0 _ target]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  set g1 : ℝ :=
    (if dualFrequencyAction (data.fourthK4SourceMap hnormal) first = target then
      1 else 0) with hg1
  set g2 : ℝ :=
    (if dualFrequencyAction (data.fourthK4SourceMap hnormal) second = target then
      1 else 0) with hg2
  set g3 : ℝ :=
    (if MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second) then 1 else 0) with hg3
  have hrw : ∀ a : MainTheorem.Eq30.StaticDelta data V,
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 a) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 a) second *
            g1) * g2 * g3 =
        (g1 * g2 * g3 *
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 0) second)) *
          (MainTheorem.Eq30.staticBatchCharacter data B
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first)
              (((((0, 0), 0), 0), a)) *
            MainTheorem.Eq30.staticBatchCharacter data B
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second)
              (((((0, 0), 0), 0), a))) := by
    intro a
    rw [MainTheorem.Eq30.fourthSourceAmplitude_qDelta_factor data hnormal B F
      outer gammaBarValues a first,
      MainTheorem.Eq30.fourthSourceAmplitude_qDelta_factor data hnormal B F
        outer gammaBarValues a second]
    ring
  simp_rw [hrw]
  rw [Probability.avg_mul_left]
  rw [MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq data B hB
    (MainTheorem.Eq30.paperRowSourceStaticFrequency
      data (data.paperRows hnormal) 3 first)
    (MainTheorem.Eq30.paperRowSourceStaticFrequency
      data (data.paperRows hnormal) 3 second)]
  simp only [Prod.mk_zero_zero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring


end Grassmann.Pseudorandom
