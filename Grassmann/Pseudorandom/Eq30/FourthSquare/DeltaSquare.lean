import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencyReadout
import Grassmann.Pseudorandom.Eq30.Psi.Cauchy

/-!
# M4 private-Delta signs after the Psi7b square

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). Inside a fixed complete fourth-source fiber, the
P-private Delta character is constant.  It therefore factors out of the M4 fiber sum and
disappears after squaring (`fourthRowFiber_sq_pDelta_independent`); this is the removal of an
outer shift that the paper's M4 square permits.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For a fixed complete fourth-source target, changing the P-private Delta
assignment multiplies every M4 source amplitude by one common character. -/
theorem MainTheorem.Eq30.fourthRowCharacter_pDelta_factor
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
          (fun delta => data.source.fourthPrivateDeltaFrequency
            A hnormal data.hUsup target (Sum.inl delta)) deltaP *
        hCharacter B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency)
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues 0 deltaQ) := by
  classical
  let e := cleanKStaticRestPQIndexEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
  rw [hCharacter_comp_equiv B e.symm]
  rw [hCharacter_comp_equiv B e.symm]
  let relFrequency := fun i =>
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
      (data.paperRows hnormal) 3 frequency (e.symm i)
  let original := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ (e.symm i)
  let cleared := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues 0 deltaQ (e.symm i)
  change hCharacter B relFrequency original =
    hCharacter B
        (fun delta => data.source.fourthPrivateDeltaFrequency
          A hnormal data.hUsup target (Sum.inl delta)) deltaP *
      hCharacter B relFrequency cleared
  let rest := fun r => original (Sum.inl r)
  let pDelta := fun delta =>
    original (Sum.inr (Sum.inl (Sum.inl (Sum.inl delta))))
  let pMiddle := fun omega =>
    original (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))))
  let pLast := fun omega => original (Sum.inr (Sum.inl (Sum.inr omega)))
  let qDelta := fun delta =>
    original (Sum.inr (Sum.inr (Sum.inl (Sum.inl delta))))
  let qMiddle := fun omega =>
    original (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega))))
  let qLast := fun omega => original (Sum.inr (Sum.inr (Sum.inr omega)))
  have horiginal : original =
      Sum.elim rest (Sum.elim
        (Sum.elim (Sum.elim pDelta pMiddle) pLast)
        (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
    funext i
    rcases i with r | p | q
    · rfl
    · rcases p with (delta | middle) | last <;> rfl
    · rcases q with (delta | middle) | last <;> rfl
  have hcleared : cleared =
      Sum.elim rest (Sum.elim
        (Sum.elim (Sum.elim 0 pMiddle) pLast)
        (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
    funext i
    rcases i with r | p | q
    · rcases r with ((((((gValue | rowValue) | vValue) | gammaValue) |
          gammaBarValue) | wValue) | psiValue) <;> rfl
    · rcases p with (delta | middle) | last <;> rfl
    · rcases q with (delta | middle) | last <;> rfl
  rw [horiginal, hcleared]
  let pFrequency := fun p => relFrequency (Sum.inr (Sum.inl p))
  have hpFrequency (delta : Fin data.source.deltaTailCount) :
      pFrequency (Sum.inl (Sum.inl delta)) =
        data.source.fourthPrivateDeltaFrequency
          A hnormal data.hUsup target (Sum.inl delta) := by
    change MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency
        (data.source.privateDeltaStaticIndex A (Sum.inl delta)) = _
    rw [data.fourthSourceStaticFrequency_privateDelta
      hnormal frequency (Sum.inl delta), htarget]
  have hpDelta : pDelta = deltaP := by
    funext delta
    rfl
  have hpCharacter :
      hCharacter B pFrequency (Sum.elim (Sum.elim pDelta pMiddle) pLast) =
        hCharacter B
            (fun delta => data.source.fourthPrivateDeltaFrequency
              A hnormal data.hUsup target (Sum.inl delta)) deltaP *
          hCharacter B pFrequency
            (Sum.elim (Sum.elim 0 pMiddle) pLast) := by
    rw [hCharacter_sumElim, hCharacter_sumElim]
    rw [hCharacter_sumElim, hCharacter_sumElim]
    rw [show (fun delta => pFrequency (Sum.inl (Sum.inl delta))) =
        fun delta => data.source.fourthPrivateDeltaFrequency
          A hnormal data.hUsup target (Sum.inl delta) by
      funext delta
      exact hpFrequency delta]
    rw [hpDelta]
    simp [hCharacter, walsh]
    ring
  have hclearedCharacter :
      hCharacter B relFrequency
          (Sum.elim rest (Sum.elim
            (Sum.elim (Sum.elim 0 pMiddle) pLast)
            (Sum.elim (Sum.elim qDelta qMiddle) qLast))) =
        hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
          (hCharacter B pFrequency
              (Sum.elim (Sum.elim 0 pMiddle) pLast) *
            hCharacter B (fun q => relFrequency (Sum.inr (Sum.inr q)))
              (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
    rw [hCharacter_sumElim, hCharacter_sumElim]
  calc
    _ = hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
        (hCharacter B pFrequency
            (Sum.elim (Sum.elim pDelta pMiddle) pLast) *
          hCharacter B (fun q => relFrequency (Sum.inr (Sum.inr q)))
            (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
      rw [hCharacter_sumElim, hCharacter_sumElim]
    _ = hCharacter B
          (fun delta => data.source.fourthPrivateDeltaFrequency
            A hnormal data.hUsup target (Sum.inl delta)) deltaP *
        (hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
          (hCharacter B pFrequency
              (Sum.elim (Sum.elim 0 pMiddle) pLast) *
            hCharacter B (fun q => relFrequency (Sum.inr (Sum.inr q)))
              (Sum.elim (Sum.elim qDelta qMiddle) qLast))) := by
      rw [hpCharacter]
      ring
    _ = _ := by
      rw [hclearedCharacter]

/-- On a complete M4 source fiber, the P-private Delta assignment contributes
one common Walsh character. -/
theorem MainTheorem.Eq30.fourthRowFiber_pDelta_factor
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
          (fun delta => data.source.fourthPrivateDeltaFrequency
            A hnormal data.hUsup target (Sum.inl delta)) deltaP *
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues 0 deltaQ))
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
    rw [MainTheorem.Eq30.fourthRowCharacter_pDelta_factor
      data hnormal B outer gammaBarValues psiValues deltaP deltaQ
      frequency target htarget]
    ring
  · simp only [htarget, ite_false, mul_zero]

/-- The square of a complete M4 source fiber is independent of the P-private
Delta assignment.  This is the permissible outer-shift cancellation in the
M4 square of equation (30). -/
theorem MainTheorem.Eq30.fourthRowFiber_sq_pDelta_independent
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
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues 0 deltaQ))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target) ^ 2 := by
  rw [MainTheorem.Eq30.fourthRowFiber_pDelta_factor
    data hnormal B F outer gammaBarValues psiValues deltaP deltaQ target]
  rw [mul_pow, hCharacter_sq, one_mul]

end Grassmann.Pseudorandom
