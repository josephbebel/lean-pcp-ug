import Grassmann.Pseudorandom.Eq30.FourthSource.GammaBarReadout
import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaSquare
import Grassmann.Pseudorandom.Eq30.StaticBatch.Character

/-!
# M4 GammaBar signs after the Psi7b square

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). On a fixed complete fourth-source fiber, the
`GammaBar` character is constant. This file factors that character out of the M4 fiber sum and
cancels it after squaring. For an ordered pair of fibers, averaging over `GammaBar` leaves the
indicator that the sum of the two `GammaBar` frequencies vanishes
(`avg_gammaBar_avg_fourthRowFiber_pair_eq_guard`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For a fixed complete fourth-source target, changing the `GammaBar`
assignment multiplies every M4 source amplitude by one common character. -/
theorem MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V)
    (htarget : MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency = target) :
    hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 frequency)
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup target)
          gammaBarValues *
        hCharacter B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency)
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0
            psiValues deltaP deltaQ) := by
  classical
  let pq := cleanKStaticRestPQIndexEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
  let batch := cleanKStaticRestBatchIndexEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
  rw [hCharacter_comp_equiv B pq.symm]
  rw [hCharacter_comp_equiv B pq.symm]
  let relFrequency := fun i =>
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 frequency (pq.symm i)
  let original := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ (pq.symm i)
  let cleared := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0
      psiValues deltaP deltaQ (pq.symm i)
  change hCharacter B relFrequency original =
    hCharacter B
        (data.source.fourthGammaBarFrequency A hnormal data.hUsup target)
        gammaBarValues *
      hCharacter B relFrequency cleared
  let restFrequency := fun r => relFrequency (Sum.inl r)
  let privateFrequency := fun p => relFrequency (Sum.inr p)
  let originalRest := fun r => original (Sum.inl r)
  let clearedRest := fun r => cleared (Sum.inl r)
  let privateValues := fun p => original (Sum.inr p)
  have horiginal : original = Sum.elim originalRest privateValues := by
    funext i
    rcases i with r | p <;> rfl
  have hcleared : cleared = Sum.elim clearedRest privateValues := by
    funext i
    rcases i with r | p
    · rfl
    · rcases p with p | q
      · rcases p with (delta | omega1) | omega2 <;> rfl
      · rcases q with (delta | omega1) | omega2 <;> rfl
  rw [horiginal, hcleared]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  rw [hCharacter_comp_equiv B batch.symm]
  rw [hCharacter_comp_equiv B batch.symm]
  let batchedFrequency := fun i => restFrequency (batch.symm i)
  let batchedOriginal := fun i => originalRest (batch.symm i)
  let batchedCleared := fun i => clearedRest (batch.symm i)
  change
    hCharacter B batchedFrequency batchedOriginal *
        hCharacter B privateFrequency privateValues =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup target)
          gammaBarValues *
        (hCharacter B batchedFrequency batchedCleared *
          hCharacter B privateFrequency privateValues)
  let coreFrequency := fun c => batchedFrequency (Sum.inl (Sum.inl c))
  let gammaFrequency := fun gammaBar =>
    batchedFrequency (Sum.inl (Sum.inr gammaBar))
  let psiFrequency := fun psi => batchedFrequency (Sum.inr psi)
  let coreValues := fun c => batchedOriginal (Sum.inl (Sum.inl c))
  let gammaValues := fun gammaBar => batchedOriginal (Sum.inl (Sum.inr gammaBar))
  let psiBatchValues := fun psi => batchedOriginal (Sum.inr psi)
  have horiginalBatch : batchedOriginal =
      Sum.elim (Sum.elim coreValues gammaValues) psiBatchValues := by
    funext i
    rcases i with (core | gammaBar) | psi <;> rfl
  have hclearedBatch : batchedCleared =
      Sum.elim (Sum.elim coreValues 0) psiBatchValues := by
    funext i
    rcases i with (core | gammaBar) | psi
    · rcases core with (((gValue | rowValue) | vValue) | gammaValue) | wValue <;>
        rfl
    · rfl
    · rfl
  have hgammaFrequency : gammaFrequency =
      data.source.fourthGammaBarFrequency A hnormal data.hUsup target := by
    funext gammaBar
    change MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency
        (data.source.gammaBarStaticIndex A gammaBar) = _
    rw [data.fourthSourceStaticFrequency_gammaBar hnormal frequency gammaBar]
    rw [htarget]
  rw [horiginalBatch, hclearedBatch]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  change
    (hCharacter B coreFrequency coreValues *
        hCharacter B gammaFrequency gammaBarValues) *
        hCharacter B psiFrequency psiBatchValues *
        hCharacter B privateFrequency privateValues =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup target)
          gammaBarValues *
        ((hCharacter B coreFrequency coreValues *
            hCharacter B gammaFrequency 0) *
          hCharacter B psiFrequency psiBatchValues *
          hCharacter B privateFrequency privateValues)
  rw [hgammaFrequency]
  simp [hCharacter, walsh]
  ring

/-- On a complete M4 source fiber, the `GammaBar` assignment contributes one
common Walsh character. -/
theorem MainTheorem.Eq30.fourthRowFiber_gammaBar_factor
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
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup target)
          gammaBarValues *
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0
              psiValues deltaP deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target := by
  classical
  unfold deltaFiberValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases htarget :
      MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency = target
  · simp only [htarget, ite_true]
    unfold MainTheorem.Eq30.paperRowSourceAmplitude
    rw [MainTheorem.Eq30.fourthRowCharacter_gammaBar_factor
      data hnormal B outer gammaBarValues psiValues deltaP deltaQ
      frequency target htarget]
    ring
  · simp only [htarget, ite_false, mul_zero]

/-- The square of a complete M4 source fiber is independent of the exposed
`GammaBar` assignment. -/
theorem MainTheorem.Eq30.fourthRowFiber_sq_gammaBar_independent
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
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    (deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target) ^ 2 =
      (deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer 0
            psiValues deltaP deltaQ))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target) ^ 2 := by
  rw [MainTheorem.Eq30.fourthRowFiber_gammaBar_factor
    data hnormal B F outer gammaBarValues psiValues deltaP deltaQ target]
  rw [mul_pow, hCharacter_sq, one_mul]

/-- After the M4 square is expanded into an ordered pair of complete source
fibers, all `GammaBar` dependence is the single character at the sum of the
two source frequencies.  The equation-(30) role reindexing starts from this signed pair
identity; the square of a single partial coefficient is in general not independent of
`GammaBar`. -/
theorem MainTheorem.Eq30.avg_fourthRowFiber_pair_gammaBar_factor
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
    (first second :
      MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues 0 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) second) =
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
            data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
          gammaBarValues *
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
            deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
              second) := by
  simp_rw [MainTheorem.Eq30.fourthRowFiber_gammaBar_factor
    data hnormal B F outer gammaBarValues]
  have hchar :
      hCharacter B
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
            data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
          gammaBarValues =
        hCharacter B
            (data.source.fourthGammaBarFrequency A hnormal data.hUsup first)
            gammaBarValues *
          hCharacter B
            (data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
            gammaBarValues := by
    exact hCharacter_add B _ _ gammaBarValues
  rw [hchar]
  unfold Probability.avg
  rw [← mul_div_assoc]
  apply congrArg (fun value : ℝ => value / _)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro deltaQ _
  ring

/-- The GammaBar frequency of an ordered M4 source pair is the GammaBar
projection of the sum of the two corresponding semantic static frequencies.
This identifies the indicator produced by orthogonality with the static difference exposed
by the equation-(30) frequency-pair shear. -/
theorem MainTheorem.Eq30.fourthGammaBarFrequency_pair_eq_staticGammaBarFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V) :
    data.source.fourthGammaBarFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal first) +
        data.source.fourthGammaBarFrequency A hnormal data.hUsup
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal second) =
      MainTheorem.Eq30.staticGammaBarFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first +
          MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second) := by
  funext gammaBar
  unfold MainTheorem.Eq30.staticGammaBarFrequency
  rw [Pi.add_apply]
  rw [← data.fourthSourceStaticFrequency_gammaBar hnormal first gammaBar]
  rw [← data.fourthSourceStaticFrequency_gammaBar hnormal second gammaBar]
  rfl

/-- After the M4 square is expanded, averaging over `GammaBar` multiplies the private-`Q`
average of the fiber pair product by the indicator that the two complete-source GammaBar
frequencies sum to zero, and sets `GammaBar` to zero in the remaining amplitudes.  The Term 2
roles of equation (30) reindex this indicator. -/
theorem MainTheorem.Eq30.avg_gammaBar_avg_fourthRowFiber_pair_eq_guard
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (first second : MainTheorem.Eq30.Canonical.CompleteFourthFrequency
      data V) :
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
          deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal) second)) =
      (if ∀ i,
          (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
            data.source.fourthGammaBarFrequency A hnormal data.hUsup second) i =
              0
        then 1 else 0) *
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
            deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
              second) := by
  calc
    _ = Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.StaticGammaBar data V =>
        hCharacter B
            (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
              data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
            gammaBarValues *
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            deltaFiberValue
                (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                  (data.paperRows hnormal) 3
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    0 0 0 deltaQ))
                (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
              deltaFiberValue
                (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                  (data.paperRows hnormal) 3
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    0 0 0 deltaQ))
                (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
                second)) := by
      apply congrArg Probability.avg
      funext gammaBarValues
      exact MainTheorem.Eq30.avg_fourthRowFiber_pair_gammaBar_factor
        data hnormal B F outer gammaBarValues first second
    _ = _ := by
      let c :=
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal) first *
            deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  0 0 0 deltaQ))
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal) second)
      change Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.StaticGammaBar data V =>
        hCharacter B
            (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
              data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
            gammaBarValues * c) = _ * c
      rw [show Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.StaticGammaBar data V =>
          hCharacter B
              (data.source.fourthGammaBarFrequency A hnormal data.hUsup first +
                data.source.fourthGammaBarFrequency A hnormal data.hUsup second)
              gammaBarValues * c) =
            Probability.avg (fun gammaBarValues :
              MainTheorem.Eq30.StaticGammaBar data V =>
                hCharacter B
                  (data.source.fourthGammaBarFrequency A hnormal data.hUsup
                      first +
                    data.source.fourthGammaBarFrequency A hnormal data.hUsup
                      second)
                  gammaBarValues) * c by
        unfold Probability.avg
        rw [← Finset.sum_mul]
        ring]
      rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
      split_ifs <;> rfl

end Grassmann.Pseudorandom
