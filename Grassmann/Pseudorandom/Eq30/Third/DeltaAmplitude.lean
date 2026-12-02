import Grassmann.Pseudorandom.Eq30.Psi.Cauchy
import Grassmann.Pseudorandom.Eq30.Third.DeltaFrequency

/-!
# M3 dependence on the private-Delta sum

In equation (30) of the proof of Lemma 7.2 of Khot–Minzer–Safra (ECCC TR18-006), the static
frequency of the third row `M3` takes equal values on the `P` and `Q` copies of the private
`Delta` coordinates. Hence the two character factors on these copies combine into one character
evaluated at the pointwise sum of the two assignments. This file proves that the `M3` static
character (`MainTheorem.Eq30.thirdRowCharacter_delta_sum`) and every `M3` source fiber value
(`MainTheorem.Eq30.thirdRowFiber_delta_sum`) are unchanged when `(deltaP, deltaQ)` is replaced by
`(0, deltaP + deltaQ)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

/-- Two characters with the same frequency combine through the pointwise sum
of their assignments. -/
theorem hCharacter_matched_pair_eq_zero_sum
    {I : Type u} {V : Type v} [Fintype I]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (pFrequency qFrequency : I → V)
    (p q : I → V) (hmatch : pFrequency = qFrequency) :
    hCharacter B pFrequency p * hCharacter B qFrequency q =
      hCharacter B pFrequency 0 *
        hCharacter B qFrequency (fun i => p i + q i) := by
  subst pFrequency
  rw [← hCharacter_add_right]
  simp [hCharacter, walsh]

/-- If two characters have matching frequencies on the first summand `I`, their product is
unchanged when the two assignments on `I` are replaced by `0` and by their pointwise sum; the
assignments on the other two summands are unchanged. -/
theorem hCharacter_pair_left_left_sum
    {I J K : Type u} {V : Type v}
    [Fintype I] [Fintype J] [Fintype K]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (pFrequency qFrequency : (I ⊕ J) ⊕ K → V)
    (pDelta qDelta : I → V) (pMiddle qMiddle : J → V)
    (pLast qLast : K → V)
    (hmatch : ∀ i, pFrequency (Sum.inl (Sum.inl i)) =
      qFrequency (Sum.inl (Sum.inl i))) :
    hCharacter B pFrequency (Sum.elim (Sum.elim pDelta pMiddle) pLast) *
        hCharacter B qFrequency
          (Sum.elim (Sum.elim qDelta qMiddle) qLast) =
      hCharacter B pFrequency (Sum.elim (Sum.elim 0 pMiddle) pLast) *
        hCharacter B qFrequency
          (Sum.elim (Sum.elim (fun i => pDelta i + qDelta i) qMiddle)
            qLast) := by
  rw [hCharacter_sumElim, hCharacter_sumElim]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  rw [hCharacter_sumElim, hCharacter_sumElim]
  have hdelta := hCharacter_matched_pair_eq_zero_sum B
    (fun i => pFrequency (Sum.inl (Sum.inl i)))
    (fun i => qFrequency (Sum.inl (Sum.inl i))) pDelta qDelta (funext hmatch)
  calc
    _ = (hCharacter B (fun i => pFrequency (Sum.inl (Sum.inl i))) pDelta *
          hCharacter B (fun i => qFrequency (Sum.inl (Sum.inl i))) qDelta) *
        (hCharacter B (fun i => pFrequency (Sum.inl (Sum.inr i))) pMiddle *
          hCharacter B (fun i => pFrequency (Sum.inr i)) pLast *
          hCharacter B (fun i => qFrequency (Sum.inl (Sum.inr i))) qMiddle *
          hCharacter B (fun i => qFrequency (Sum.inr i)) qLast) := by
      ring
    _ = (hCharacter B (fun i => pFrequency (Sum.inl (Sum.inl i))) 0 *
          hCharacter B (fun i => qFrequency (Sum.inl (Sum.inl i)))
            (fun i => pDelta i + qDelta i)) *
        (hCharacter B (fun i => pFrequency (Sum.inl (Sum.inr i))) pMiddle *
          hCharacter B (fun i => pFrequency (Sum.inr i)) pLast *
          hCharacter B (fun i => qFrequency (Sum.inl (Sum.inr i))) qMiddle *
          hCharacter B (fun i => qFrequency (Sum.inr i)) qLast) := by
      rw [hdelta]
    _ = _ := by
      ring

/-- The `M3` static character is unchanged when the private-Delta assignments `(deltaP, deltaQ)`
are replaced by `(0, deltaP + deltaQ)`; it depends on them only through their pointwise sum. -/
theorem MainTheorem.Eq30.thirdRowCharacter_delta_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency)
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) =
      hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency)
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues 0 (fun delta => deltaP delta + deltaQ delta)) := by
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
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency
      (e.symm i)
  let original := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ (e.symm i)
  let combined := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues 0 (fun delta => deltaP delta + deltaQ delta) (e.symm i)
  change hCharacter B relFrequency original =
    hCharacter B relFrequency combined
  let rest := fun r => original (Sum.inl r)
  let pDelta := fun delta =>
    original (Sum.inr (Sum.inl (Sum.inl (Sum.inl delta))))
  let pMiddle := fun omega =>
    original (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))))
  let pLast := fun omega =>
    original (Sum.inr (Sum.inl (Sum.inr omega)))
  let qDelta := fun delta =>
    original (Sum.inr (Sum.inr (Sum.inl (Sum.inl delta))))
  let qMiddle := fun omega =>
    original (Sum.inr (Sum.inr (Sum.inl (Sum.inr omega))))
  let qLast := fun omega =>
    original (Sum.inr (Sum.inr (Sum.inr omega)))
  have horiginal : original =
      Sum.elim rest (Sum.elim
        (Sum.elim (Sum.elim pDelta pMiddle) pLast)
        (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
    funext i
    rcases i with r | p | q
    · rfl
    · rcases p with (delta | middle) | last <;> rfl
    · rcases q with (delta | middle) | last <;> rfl
  have hcombined : combined =
      Sum.elim rest (Sum.elim
        (Sum.elim (Sum.elim 0 pMiddle) pLast)
        (Sum.elim
          (Sum.elim (fun delta => pDelta delta + qDelta delta) qMiddle)
          qLast)) := by
    funext i
    rcases i with r | p | q
    · rcases r with ((((((gValue | rowValue) | vValue) | gammaValue) |
          gammaBarValue) | wValue) | psiValue) <;> rfl
    · rcases p with (delta | middle) | last
      · rfl
      · rfl
      · rfl
    · rcases q with (delta | middle) | last
      · rfl
      · rfl
      · rfl
  rw [horiginal, hcombined]
  calc
    _ = hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
        (hCharacter B (fun p => relFrequency (Sum.inr (Sum.inl p)))
            (Sum.elim (Sum.elim pDelta pMiddle) pLast) *
          hCharacter B (fun q => relFrequency (Sum.inr (Sum.inr q)))
            (Sum.elim (Sum.elim qDelta qMiddle) qLast)) := by
      rw [hCharacter_sumElim, hCharacter_sumElim]
    _ = hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
        (hCharacter B (fun p => relFrequency (Sum.inr (Sum.inl p)))
            (Sum.elim (Sum.elim 0 pMiddle) pLast) *
          hCharacter B (fun q => relFrequency (Sum.inr (Sum.inr q)))
            (Sum.elim (Sum.elim (fun i => pDelta i + qDelta i) qMiddle)
              qLast)) := by
      rw [hCharacter_pair_left_left_sum B
        (fun p => relFrequency (Sum.inr (Sum.inl p)))
        (fun q => relFrequency (Sum.inr (Sum.inr q)))
        pDelta qDelta pMiddle qMiddle pLast qLast]
      intro delta
      exact MainTheorem.Eq30.thirdRowSourceStaticFrequency_pDelta_eq_qDelta
        data hnormal rows hrows frequency delta
    _ = _ := by
      symm
      calc
        _ = hCharacter B (fun r => relFrequency (Sum.inl r)) rest *
            hCharacter B (fun pq => relFrequency (Sum.inr pq))
              (Sum.elim
                (Sum.elim (Sum.elim 0 pMiddle) pLast)
                (Sum.elim
                  (Sum.elim (fun i => pDelta i + qDelta i) qMiddle)
                  qLast)) := by
            exact hCharacter_sumElim B relFrequency rest _
        _ = _ := by
          rw [hCharacter_sumElim]

/-- Every `M3` source fiber value is unchanged when the private-Delta assignments
`(deltaP, deltaQ)` are replaced by `(0, deltaP + deltaQ)`. -/
theorem MainTheorem.Eq30.thirdRowFiber_delta_sum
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
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ)) sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues 0 (fun delta => deltaP delta + deltaQ delta)))
        sourceFrequency target := by
  classical
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.thirdRowCharacter_delta_sum
    data hnormal B rows hrows outer gammaBarValues psiValues]

end Grassmann.Pseudorandom
