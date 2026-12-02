import Grassmann.Pseudorandom.Eq30.StaticBatch.Character
import Grassmann.Pseudorandom.Basis26.DeltaCoordinates

/-!
# Characters on the private `Delta` batches in equation (30)

For equation (30) and Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The two private copies `P` and `Q` of `Delta_[2:m]` are
coordinate subspaces of the simultaneous static coordinates. This file defines the restrictions
of a static frequency to them, proves that the character of a batch supported on one copy is
the character of the restricted frequency, and derives the character orthogonality over each
copy used in Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The restriction of a simultaneous static frequency to the `P`-`Delta` coordinates. -/
def MainTheorem.Eq30.staticPDeltaFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (frequency : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.StaticDelta data V :=
  fun delta => frequency (cleanKStaticDeltaTailPIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount delta)

/-- The restriction of a simultaneous static frequency to the `Q`-`Delta` coordinates. -/
def MainTheorem.Eq30.staticQDeltaFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (frequency : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.StaticDelta data V :=
  fun delta => frequency (cleanKStaticDeltaTailQIndex
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount delta)

/-- The character of a static assignment supported on the `P`-`Delta` batch is the character of
the restricted `P`-`Delta` frequency at that batch. -/
theorem MainTheorem.Eq30.staticBatchCharacter_pDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (delta : MainTheorem.Eq30.StaticDelta data V) :
    MainTheorem.Eq30.staticBatchCharacter data B frequency
        (((((0, 0), 0), delta), 0)) =
      hCharacter B (MainTheorem.Eq30.staticPDeltaFrequency data frequency)
        delta := by
  classical
  let split := cleanKStaticRestPQIndexEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
  let pAssignment :
      CleanKStaticPrivatePQIndex data.source.deltaTailCount
        data.source.omega1Count data.source.omega2Count → V :=
    Sum.elim (Sum.elim delta 0) 0
  have hvalues :
      (fun i => MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 delta 0
        (split.symm i)) =
        Sum.elim
          (0 : CleanKStaticRestIndex
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
            (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
            (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount → V)
          (Sum.elim pAssignment
            (0 : CleanKStaticPrivatePQIndex data.source.deltaTailCount
              data.source.omega1Count data.source.omega2Count → V)) := by
    funext i
    rcases i with rest | (privateP | privateQ)
    · rcases rest with
        (((((gValue | rowValue) | vValue) | gammaValue) | gammaBarValue) |
          wValue) | psiValue <;> rfl
    · rcases privateP with (deltaIndex | omegaOne) | omegaTwo <;> rfl
    · rcases privateQ with (deltaIndex | omegaOne) | omegaTwo <;> rfl
  unfold MainTheorem.Eq30.staticBatchCharacter
  rw [hCharacter_comp_equiv B split.symm]
  rw [hvalues, hCharacter_sumElim, hCharacter_sumElim,
    hCharacter_sumElim, hCharacter_sumElim]
  simp [MainTheorem.Eq30.staticPDeltaFrequency, hCharacter, walsh,
    split, cleanKStaticRestPQIndexEquiv, cleanKStaticDeltaTailPIndex]

/-- The character of a static assignment supported on the `Q`-`Delta` batch is the character of
the restricted `Q`-`Delta` frequency at that batch. -/
theorem MainTheorem.Eq30.staticBatchCharacter_qDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (frequency : data.source.simultaneousStaticIndex A → V)
    (delta : MainTheorem.Eq30.StaticDelta data V) :
    MainTheorem.Eq30.staticBatchCharacter data B frequency
        (((((0, 0), 0), 0), delta)) =
      hCharacter B (MainTheorem.Eq30.staticQDeltaFrequency data frequency)
        delta := by
  classical
  let split := cleanKStaticRestPQIndexEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
  let qAssignment :
      CleanKStaticPrivatePQIndex data.source.deltaTailCount
        data.source.omega1Count data.source.omega2Count → V :=
    Sum.elim (Sum.elim delta 0) 0
  have hvalues :
      (fun i => MainTheorem.Eq30.staticAssignmentOfBatches data V 0 0 0 0 delta
        (split.symm i)) =
        Sum.elim
          (0 : CleanKStaticRestIndex
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
            (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
            (NormalForm.BlockCounts.coreIntersectionCount A)
            (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
            (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
            (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount → V)
          (Sum.elim
            (0 : CleanKStaticPrivatePQIndex data.source.deltaTailCount
              data.source.omega1Count data.source.omega2Count → V)
            qAssignment) := by
    funext i
    rcases i with rest | (privateP | privateQ)
    · rcases rest with
        (((((gValue | rowValue) | vValue) | gammaValue) | gammaBarValue) |
          wValue) | psiValue <;> rfl
    · rcases privateP with (deltaIndex | omegaOne) | omegaTwo <;> rfl
    · rcases privateQ with (deltaIndex | omegaOne) | omegaTwo <;> rfl
  unfold MainTheorem.Eq30.staticBatchCharacter
  rw [hCharacter_comp_equiv B split.symm]
  rw [hvalues, hCharacter_sumElim, hCharacter_sumElim,
    hCharacter_sumElim, hCharacter_sumElim]
  simp [MainTheorem.Eq30.staticQDeltaFrequency, hCharacter, walsh,
    split, cleanKStaticRestPQIndexEquiv, cleanKStaticDeltaTailQIndex]

/-- Orthogonality on the `P`-`Delta` batch: the average of the product of the characters of `first`
and `second` is `1` if their `P`-`Delta` restrictions agree and `0` otherwise. -/
theorem MainTheorem.Eq30.avg_staticBatchCharacter_pDelta_mul_eq_if_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (first second : data.source.simultaneousStaticIndex A → V) :
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.staticBatchCharacter data B first
          (((((0, 0), 0), delta), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((0, 0), 0), delta), 0))) =
      if MainTheorem.Eq30.staticPDeltaFrequency data first =
          MainTheorem.Eq30.staticPDeltaFrequency data second then 1 else 0 := by
  simp_rw [MainTheorem.Eq30.staticBatchCharacter_pDelta]
  exact avg_hCharacter_mul_eq_if_eq B hB _ _

/-- Orthogonality on the `Q`-`Delta` batch: the average of the product of the characters of `first`
and `second` is `1` if their `Q`-`Delta` restrictions agree and `0` otherwise. -/
theorem MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (first second : data.source.simultaneousStaticIndex A → V) :
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.staticBatchCharacter data B first
          (((((0, 0), 0), 0), delta)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((0, 0), 0), 0), delta))) =
      if MainTheorem.Eq30.staticQDeltaFrequency data first =
          MainTheorem.Eq30.staticQDeltaFrequency data second then 1 else 0 := by
  simp_rw [MainTheorem.Eq30.staticBatchCharacter_qDelta]
  exact avg_hCharacter_mul_eq_if_eq B hB _ _

/-- Averaging `c · χ_first · χ_second · d` over the `P`-`Delta` batch, with `Psi` and `Q`-`Delta`
set to zero and `χ` the product of the non-`GammaBar` batch characters, gives `c · d` times the
two outer-batch characters times the indicator that the `P`-`Delta` restrictions of `first` and
`second` agree. In equation (30) this is applied to the first row. -/
theorem MainTheorem.Eq30.avg_withoutGamma_pDelta_pair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (c d : ℝ) (first second : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.StaticOuter data V) :
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      c * MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B first outer 0 delta 0 *
        MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B second outer 0 delta 0 * d) =
      c * MainTheorem.Eq30.staticBatchCharacter data B first
          (((((outer, 0), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((outer, 0), 0), 0), 0)) *
        (if MainTheorem.Eq30.staticPDeltaFrequency data first =
            MainTheorem.Eq30.staticPDeltaFrequency data second then 1 else 0) *
        d := by
  unfold MainTheorem.Eq30.staticBatchCharacterWithoutGamma
  calc
    _ = c * MainTheorem.Eq30.staticBatchCharacter data B first
          (((((outer, 0), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((outer, 0), 0), 0), 0)) *
        d *
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.staticBatchCharacter data B first
              (((((0, 0), 0), delta), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B second
              (((((0, 0), 0), delta), 0))) := by
      rw [← Probability.avg_mul_left]
      apply Probability.avg_eq_of_const
      intro delta
      have hfirstZero :=
        MainTheorem.Eq30.staticBatchCharacter_zero data B first
      have hsecondZero :=
        MainTheorem.Eq30.staticBatchCharacter_zero data B second
      change MainTheorem.Eq30.staticBatchCharacter data B first
        (((((0, 0), 0), 0), 0)) = 1 at hfirstZero
      change MainTheorem.Eq30.staticBatchCharacter data B second
        (((((0, 0), 0), 0), 0)) = 1 at hsecondZero
      rw [hfirstZero, hsecondZero]
      ring
    _ = _ := by
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_pDelta_mul_eq_if_eq
        data B hB first second]
      ring

/-- Averaging `c · χ_first · χ_second · d` over the `Q`-`Delta` batch, with `Psi` and `P`-`Delta`
set to zero and `χ` the product of the non-`GammaBar` batch characters, gives `c · d` times the
two outer-batch characters times the indicator that the `Q`-`Delta` restrictions of `first` and
`second` agree. In equation (30) this is applied to the third row. -/
theorem MainTheorem.Eq30.avg_withoutGamma_qDelta_pair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V) (hB : PairingOrthogonal B)
    (c d : ℝ) (first second : data.source.simultaneousStaticIndex A → V)
    (outer : MainTheorem.Eq30.StaticOuter data V) :
    Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
      c * MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B first outer 0 0 delta *
        MainTheorem.Eq30.staticBatchCharacterWithoutGamma
          data B second outer 0 0 delta * d) =
      c * MainTheorem.Eq30.staticBatchCharacter data B first
          (((((outer, 0), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((outer, 0), 0), 0), 0)) *
        (if MainTheorem.Eq30.staticQDeltaFrequency data first =
            MainTheorem.Eq30.staticQDeltaFrequency data second then 1 else 0) *
        d := by
  unfold MainTheorem.Eq30.staticBatchCharacterWithoutGamma
  calc
    _ = c * MainTheorem.Eq30.staticBatchCharacter data B first
          (((((outer, 0), 0), 0), 0)) *
        MainTheorem.Eq30.staticBatchCharacter data B second
          (((((outer, 0), 0), 0), 0)) *
        d *
        Probability.avg (fun delta : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.staticBatchCharacter data B first
              (((((0, 0), 0), 0), delta)) *
            MainTheorem.Eq30.staticBatchCharacter data B second
              (((((0, 0), 0), 0), delta))) := by
      rw [← Probability.avg_mul_left]
      apply Probability.avg_eq_of_const
      intro delta
      have hfirstZero :=
        MainTheorem.Eq30.staticBatchCharacter_zero data B first
      have hsecondZero :=
        MainTheorem.Eq30.staticBatchCharacter_zero data B second
      change MainTheorem.Eq30.staticBatchCharacter data B first
        (((((0, 0), 0), 0), 0)) = 1 at hfirstZero
      change MainTheorem.Eq30.staticBatchCharacter data B second
        (((((0, 0), 0), 0), 0)) = 1 at hsecondZero
      rw [hfirstZero, hsecondZero]
      ring
    _ = _ := by
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq
        data B hB first second]
      ring

end Grassmann.Pseudorandom
