import Grassmann.Pseudorandom.Eq30.StaticBatch.Fubini
import Grassmann.Pseudorandom.Eq30.Psi.Support

/-!
# Static batches for equation (30)

For equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in the proofs of Lemmas 7.2 and 7.3. The static coordinates of the
simultaneous basis (26) (those held fixed while the §7 variables `K₁, …, K₄` are
Fourier-expanded) split into the four batches over which the paper applies Cauchy–Schwarz and the
remaining outer coordinates (`g`, `r`, `v`, `Ω₁`, `Ω₂`, `Γ`, `w`). The four batches are `GammaBar`
(the coordinates `u_{Γ̄}` of the `u` variables outside the `A₁₂` pivots), `Psi7b` (the pivots
`z_{Ψ₇b}` of the Step-2 family `A₇b`), and the two private `Delta_[2:m]` batches (the `p` and `q`
copies of the `Δ₂ ∪ … ∪ Δ_m` coordinates of Lemma A.3). This file defines the types of these
batches, before and after the basis change of Step 3 of §5.5 (which moves part of `A₁₁` into
`A₁₂`, enlarging `Γ` and shrinking `Γ̄`), and the reconstruction of a static assignment from its
batches. It also proves that the `M₁` and `M₃` fixed-static Fourier fibers do not depend on the
`Psi7b` batch (`MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v w

/-- The static index type after Step 3, with the final `Gamma` and `GammaBar` counts of
`FinePartition.A11.FinalPureLeftBasis`. -/
abbrev MainTheorem.Eq30.FinalStaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  CleanKAmbientStaticIndex
    (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
      A data.source.finePartition)
    (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
      A data.source.finePartition)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount

/-- Assignments of the static coordinates outside the four Cauchy–Schwarz batches of equation (30),
before Step 3; its `Gamma` block is `FinePartition.FourthRowRank.fourthGamma`. The analogue after
Step 3 is `MainTheorem.Eq30.FinalStaticOuter`. -/
abbrev MainTheorem.Eq30.StaticOuter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKStaticOuterAssignment V
    (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A)

/-- Assignments of the `GammaBar` batch before Step 3. -/
abbrev MainTheorem.Eq30.StaticGammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V

/-- Assignments of the static coordinates outside the four Cauchy–Schwarz batches of equation (30),
after Step 3. Unlike `MainTheorem.Eq30.StaticOuter`, its `Gamma` block is the enlarged final block
of size `FinePartition.A11.FinalPureLeftBasis.finalGammaCount`. -/
abbrev MainTheorem.Eq30.FinalStaticOuter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKStaticOuterAssignment V
    (Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.omega1Count data.source.omega2Count
    (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
      A data.source.finePartition)
    (NormalForm.BlockCounts.pureRightCount A)

/-- Assignments of the final `GammaBar` batch after Step 3. -/
abbrev MainTheorem.Eq30.FinalStaticGammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
    A data.source.finePartition) → V

/-- Assignments of the `Psi7b` batch `z_{Ψ₇b}` after Step 3. -/
abbrev MainTheorem.Eq30.FinalStaticPsi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Fin data.source.a7KernelCount → V

/-- Assignments of one private `Delta_[2:m]` batch (one copy of the `Δ₂ ∪ … ∪ Δ_m` coordinates)
after Step 3. -/
abbrev MainTheorem.Eq30.FinalStaticDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKStaticDeltaAssignment V data.source.deltaTailCount

/-- Assignments of the `Psi7b` batch `z_{Ψ₇b}`. -/
abbrev MainTheorem.Eq30.StaticPsi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Fin data.source.a7KernelCount → V

/-- Assignments of one private `Delta_[2:m]` batch (one copy of the `Δ₂ ∪ … ∪ Δ_m`
coordinates). -/
abbrev MainTheorem.Eq30.StaticDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  CleanKStaticDeltaAssignment V data.source.deltaTailCount

/-- The simultaneous static assignment with the given outer, `GammaBar`, `Psi7b` and two private
`Delta` batches, in paper order. -/
def MainTheorem.Eq30.staticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  (cleanKStaticBatchAssignmentEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V).symm
    (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))

/-- The static assignment after Step 3 with the given final outer, `GammaBar`, `Psi7b` and two
private `Delta` batches, in paper order. -/
def MainTheorem.Eq30.finalStaticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    HVertex (MainTheorem.Eq30.FinalStaticIndex data) V :=
  (cleanKStaticBatchAssignmentEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
        A data.source.finePartition)
      (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
        A data.source.finePartition)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V).symm
    (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))

/-- For `s = 0` or `s = 2` (rows `M₁` and `M₃`), the source-fiber value `deltaFiberValue` of the
static assignment built from the batches does not depend on the `Psi7b` batch. -/
theorem MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (s : Fin 4) (hs : s = 0 ∨ s = 2)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues psiValues' : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ)) sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows s
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues' deltaP deltaQ)) sourceFrequency target := by
  apply MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_psi_zero
  · intro frequency psi
    rcases hs with hs | hs
    · subst s
      exact MainTheorem.Eq30.firstRowSourceStaticFrequency_psi_eq_zero
        data hnormal rows hrows frequency psi
    · subst s
      exact MainTheorem.Eq30.thirdRowSourceStaticFrequency_psi_eq_zero
        data hnormal rows hrows frequency psi
  · intro rest
    exact congrFun
      (cleanKStaticBatchAssignmentEquiv_symm_nonPsi
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
        outer gammaBarValues psiValues psiValues' deltaP deltaQ) rest

end Grassmann.Pseudorandom
