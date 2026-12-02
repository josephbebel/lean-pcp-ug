import Grassmann.Pseudorandom.Eq30.StaticBatch.Linear
import Grassmann.Pseudorandom.Eq30.StaticBatch.GammaBar
import Grassmann.Pseudorandom.Eq30.Psi.Cauchy

/-!
# Characters on the static batches of equation (30)

For equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006). The simultaneous static assignment
`MainTheorem.Eq30.staticAssignmentOfBatches` is additive in the five paper-ordered batches, so
its Walsh character factors into one character per batch
(`MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches`). Averaging a product of two such
characters over the `GammaBar` batch keeps the other batch characters and imposes equality of
the `GammaBar` frequencies (`MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Reconstructing simultaneous static coordinates commutes with addition of
paper-ordered batch assignments. -/
theorem MainTheorem.Eq30.staticAssignmentOfBatches_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (outer₁ outer₂ : MainTheorem.Eq30.StaticOuter data V)
    (gamma₁ gamma₂ : MainTheorem.Eq30.StaticGammaBar data V)
    (psi₁ psi₂ : MainTheorem.Eq30.StaticPsi data V)
    (deltaP₁ deltaP₂ deltaQ₁ deltaQ₂ : MainTheorem.Eq30.StaticDelta data V) :
    MainTheorem.Eq30.staticAssignmentOfBatches data V
        (outer₁ + outer₂) (gamma₁ + gamma₂) (psi₁ + psi₂)
        (deltaP₁ + deltaP₂) (deltaQ₁ + deltaQ₂) =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
          outer₁ gamma₁ psi₁ deltaP₁ deltaQ₁ +
        MainTheorem.Eq30.staticAssignmentOfBatches data V
          outer₂ gamma₂ psi₂ deltaP₂ deltaQ₂ := by
  unfold MainTheorem.Eq30.staticAssignmentOfBatches
  exact cleanKStaticBatchAssignmentEquiv_symm_add
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
    (((((outer₁, gamma₁), psi₁), deltaP₁), deltaQ₁))
    (((((outer₂, gamma₂), psi₂), deltaP₂), deltaQ₂))

/-- The character with frequency `frequency` evaluated at the static assignment reconstructed from
a five-batch assignment `batches`. -/
noncomputable def MainTheorem.Eq30.staticBatchCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (batches :
      CleanKStaticBatchAssignment V
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount) : ℝ :=
  hCharacter B frequency
    (MainTheorem.Eq30.staticAssignmentOfBatches data V batches.1.1.1.1
      batches.1.1.1.2 batches.1.1.2 batches.1.2 batches.2)

/-- The character of the zero static batch is trivial. -/
@[simp] theorem MainTheorem.Eq30.staticBatchCharacter_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.staticBatchCharacter data B frequency 0 = 1 := by
  unfold MainTheorem.Eq30.staticBatchCharacter
  have hzero :
      MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 0 0 = 0 := by
    unfold MainTheorem.Eq30.staticAssignmentOfBatches
    rw [← cleanKStaticBatchLinearEquiv_symm_apply]
    exact map_zero _
  change hCharacter B frequency
    (MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 0 0) = 1
  rw [hzero]
  simp [hCharacter, walsh]

/-- A simultaneous static character is the product of its five independent
paper-batch characters. -/
theorem MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gamma : MainTheorem.Eq30.StaticGammaBar data V)
    (psi : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    hCharacter B frequency
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gamma psi
          deltaP deltaQ) =
      MainTheorem.Eq30.staticBatchCharacter data B frequency
          (((((outer, 0), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B frequency
          (((((0, gamma), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B frequency
          (((((0, 0), psi), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B frequency
          (((((0, 0), 0), deltaP), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B frequency
          (((((0, 0), 0), 0), deltaQ)) := by
  let outerStatic :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0 0 0 0
  let gammaStatic :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V 0 gamma 0 0 0
  let psiStatic :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 psi 0 0
  let pStatic :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 deltaP 0
  let qStatic :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 0 deltaQ
  have hassignment :
      MainTheorem.Eq30.staticAssignmentOfBatches data V outer gamma psi
          deltaP deltaQ =
        outerStatic + gammaStatic + psiStatic + pStatic + qStatic := by
    rw [← MainTheorem.Eq30.staticAssignmentOfBatches_add,
      ← MainTheorem.Eq30.staticAssignmentOfBatches_add,
      ← MainTheorem.Eq30.staticAssignmentOfBatches_add,
      ← MainTheorem.Eq30.staticAssignmentOfBatches_add]
    simp
  rw [hassignment]
  unfold MainTheorem.Eq30.staticBatchCharacter
  change hCharacter B frequency
      (fun i => (((outerStatic i + gammaStatic i) + psiStatic i) + pStatic i) +
        qStatic i) = _
  rw [hCharacter_add_right, hCharacter_add_right, hCharacter_add_right,
    hCharacter_add_right]

/-- Restriction of a simultaneous static frequency to its `GammaBar`
coordinates. -/
def MainTheorem.Eq30.staticGammaBarFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (frequency : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.StaticGammaBar data V :=
  fun i => frequency (cleanKStaticGammaBarIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount i)

/-- Product of the four static-batch characters other than `GammaBar`. -/
noncomputable def MainTheorem.Eq30.staticBatchCharacterWithoutGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (psi : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) : ℝ :=
  MainTheorem.Eq30.staticBatchCharacter data B frequency
      (((((outer, 0), 0), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B frequency
      (((((0, 0), psi), 0), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B frequency
      (((((0, 0), 0), deltaP), 0)) *
    MainTheorem.Eq30.staticBatchCharacter data B frequency
      (((((0, 0), 0), 0), deltaQ))

/-- The character of a static assignment supported on the `GammaBar` batch is the character of the
`GammaBar` part of the frequency (`staticGammaBarFrequency`) at that batch. -/
theorem MainTheorem.Eq30.staticBatchCharacter_gammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (gamma : MainTheorem.Eq30.StaticGammaBar data V) :
    MainTheorem.Eq30.staticBatchCharacter data B frequency
        (((((0, gamma), 0), 0), 0)) =
      hCharacter B
        (MainTheorem.Eq30.staticGammaBarFrequency data frequency) gamma := by
  unfold MainTheorem.Eq30.staticBatchCharacter
    MainTheorem.Eq30.staticAssignmentOfBatches
    MainTheorem.Eq30.staticGammaBarFrequency
  exact hCharacter_cleanKStaticGammaBarBatch
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
    B frequency gamma

/-- Orthogonality on the `GammaBar` batch: the average over `gamma` of the product of the
characters of `first` and `second` at the `GammaBar` assignment `gamma` is `1` if the two
frequencies have the same `GammaBar` part and `0` otherwise. -/
theorem MainTheorem.Eq30.avg_staticBatchCharacter_gammaBar_mul_eq_if_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (first second : data.source.simultaneousStaticIndex A → V) :
    Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.staticBatchCharacter data B first
          (((((0, gamma), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((0, gamma), 0), 0), 0))) =
      if MainTheorem.Eq30.staticGammaBarFrequency data first =
          MainTheorem.Eq30.staticGammaBarFrequency data second then 1 else 0 := by
  simp_rw [MainTheorem.Eq30.staticBatchCharacter_gammaBar]
  exact avg_hCharacter_mul_eq_if_eq B hB _ _

/-- Averaging the product of two fixed-static Fourier summands `c₁ χ_first` and `c₂ χ_second` over
the `GammaBar` batch gives `c₁ c₂` times the characters of the other four batches of both
frequencies, times the indicator that the two `GammaBar` frequencies agree. -/
theorem MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (c₁ c₂ : ℝ)
    (first second : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (psi : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
      c₁ * hCharacter B first
          (MainTheorem.Eq30.staticAssignmentOfBatches
            data V outer gamma psi deltaP deltaQ) *
        (c₂ * hCharacter B second
          (MainTheorem.Eq30.staticAssignmentOfBatches
            data V outer gamma psi deltaP deltaQ))) =
      c₁ * c₂ *
        MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B first outer psi deltaP deltaQ *
        MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B second outer psi deltaP deltaQ *
        (if MainTheorem.Eq30.staticGammaBarFrequency data first =
            MainTheorem.Eq30.staticGammaBarFrequency data second then 1 else 0) := by
  simp_rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  calc
    _ = Probability.avg (fun gamma : MainTheorem.Eq30.StaticGammaBar data V =>
        (c₁ * MainTheorem.Eq30.staticBatchCharacterWithoutGamma
            data B first outer psi deltaP deltaQ *
          (c₂ * MainTheorem.Eq30.staticBatchCharacterWithoutGamma
            data B second outer psi deltaP deltaQ)) *
          (MainTheorem.Eq30.staticBatchCharacter data B first
              (((((0, gamma), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B second
              (((((0, gamma), 0), 0), 0)))) := by
      apply Probability.avg_eq_of_const
      intro gamma
      unfold MainTheorem.Eq30.staticBatchCharacterWithoutGamma
      ring
    _ = _ := by
      rw [Probability.avg_mul_left]
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_gammaBar_mul_eq_if_eq
        data B hB first second]
      ring

end Grassmann.Pseudorandom
