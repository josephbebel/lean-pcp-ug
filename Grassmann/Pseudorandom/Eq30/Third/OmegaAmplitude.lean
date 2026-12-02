import Grassmann.Pseudorandom.Eq30.Third.DeltaAmplitude
import Grassmann.Pseudorandom.Eq30.Third.PrivateStaticFrequency

/-!
# M3 dependence on the private `P`/`Q` sum, at all three duplicated blocks

`Eq30.Third.DeltaAmplitude` shows that the `M₃` static character in equation (30) of the proof of
Lemma 7.2 of Khot–Minzer–Safra (ECCC TR18-006) depends on the two private `Δ_[2:m]` assignments
only through their pointwise sum. Using `thirdRowSourceStaticFrequency_privateP_eq_privateQ`, which
holds at every private slot of basis (26), this file proves the same for the whole private `P`/`Q`
pair: the `Δ_[2:m]`, `Ω₁` and `Ω₂` blocks together.

The `Ω` part is what Lemma 7.2 uses: the `P` copy of `Ω` lies in the `M1`-private outer block
`TermOneFirstPrivateIndex` and the `Q` copy in the `M3`-private block `TermOneThirdPrivateIndex`,
so this identity turns a fixed `M1`-private `Ω` assignment into a translation of the `M3`-private
one.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

/-- If a frequency on `I ⊕ (J ⊕ J)` takes equal values on the two copies of `J`, its character is
unchanged when the assignments `p, q` on the two copies are replaced by `0` and `p + q`. -/
theorem hCharacter_pair_block_sum
    {I J : Type u} {V : Type v} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency : I ⊕ (J ⊕ J) → V)
    (rest : I → V) (p q : J → V)
    (hmatch : ∀ j, frequency (Sum.inr (Sum.inl j)) =
      frequency (Sum.inr (Sum.inr j))) :
    hCharacter B frequency (Sum.elim rest (Sum.elim p q)) =
      hCharacter B frequency
        (Sum.elim rest (Sum.elim 0 (fun j => p j + q j))) := by
  rw [hCharacter_sumElim, hCharacter_sumElim, hCharacter_sumElim,
    hCharacter_sumElim]
  rw [hCharacter_matched_pair_eq_zero_sum B
    (fun j => frequency (Sum.inr (Sum.inl j)))
    (fun j => frequency (Sum.inr (Sum.inr j))) p q (funext hmatch)]

/-- The `M₃` static character is unchanged when the private `P`/`Q` pair is replaced by
`(0, P + Q)` at all three duplicated static blocks at once: `Δ_[2:m]` (the two `Delta` batches) and
`Ω₁`, `Ω₂` (the two `Omega` halves of the outer assignment). -/
theorem MainTheorem.Eq30.thirdRowCharacter_privatePQ_sum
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
    (core : CleanKStaticCoreAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A))
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency)
        (MainTheorem.Eq30.staticAssignmentOfBatches data V ((core, pOmega), qOmega)
          gammaBarValues psiValues deltaP deltaQ) =
      hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 2 frequency)
        (MainTheorem.Eq30.staticAssignmentOfBatches data V
          ((core, 0), fun i => pOmega i + qOmega i)
          gammaBarValues psiValues 0
          (fun delta => deltaP delta + deltaQ delta)) := by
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
    MainTheorem.Eq30.staticAssignmentOfBatches data V ((core, pOmega), qOmega)
      gammaBarValues psiValues deltaP deltaQ (e.symm i)
  let combined := fun i =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V
      ((core, 0), fun i => pOmega i + qOmega i)
      gammaBarValues psiValues 0
      (fun delta => deltaP delta + deltaQ delta) (e.symm i)
  change hCharacter B relFrequency original =
    hCharacter B relFrequency combined
  let rest := fun r => original (Sum.inl r)
  let p := fun x => original (Sum.inr (Sum.inl x))
  let q := fun x => original (Sum.inr (Sum.inr x))
  have horiginal : original = Sum.elim rest (Sum.elim p q) := by
    funext i
    rcases i with r | x | x
    · rfl
    · rcases x with (delta | middle) | last <;> rfl
    · rcases x with (delta | middle) | last <;> rfl
  have hcombined : combined =
      Sum.elim rest (Sum.elim 0 (fun x => p x + q x)) := by
    funext i
    rcases i with r | x | x
    · rcases r with ((((((gValue | rowValue) | vValue) | gammaValue) |
          gammaBarValue) | wValue) | psiValue) <;> rfl
    · rcases x with (delta | middle) | last <;> rfl
    · rcases x with (delta | middle) | last <;> rfl
  rw [horiginal, hcombined]
  refine hCharacter_pair_block_sum B relFrequency rest p q ?_
  intro slot
  have h := MainTheorem.Eq30.thirdRowSourceStaticFrequency_privateP_eq_privateQ
    data hnormal rows hrows frequency slot
  rcases slot with (delta | omega1) | omega2 <;> exact h

/-- Every `M₃` source fiber value is unchanged when the private `P`/`Q` pair is replaced by
`(0, P + Q)` at all three duplicated static blocks. -/
theorem MainTheorem.Eq30.thirdRowFiber_privatePQ_sum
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
    (core : CleanKStaticCoreAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A))
    (pOmega qOmega : CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core, pOmega), qOmega) gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core, 0), fun i => pOmega i + qOmega i) gammaBarValues psiValues 0
            (fun delta => deltaP delta + deltaQ delta)))
        sourceFrequency target := by
  classical
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.thirdRowCharacter_privatePQ_sum
    data hnormal B rows hrows core pOmega qOmega gammaBarValues psiValues
    deltaP deltaQ]

end Grassmann.Pseudorandom
