import Grassmann.Pseudorandom.Basis26.FirstRowSupport.WSupport
import Grassmann.Pseudorandom.Eq30.Third.VInvariance

/-!
# The `M₁` square does not depend on the M3-private outer block

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the paper uses that "λ₁ does not depend on
`q_{Ω₁∪Ω₂}` and `w`". Its two geometric inputs are

* `Basis26.Source.firstRow_w_eq_zero`: the first row has zero coordinates on the pure-right
  `w` block;
* `Basis26.Source.firstRow_privateQ_eq_zero`: the first row has zero coordinates on the private
  `Q` static slots.

This file transfers them in turn to the paper coordinates, the dual source frequency, the row
amplitude and its `δ`-fibers, ending with
`MainTheorem.Eq30.firstRowFiber_thirdPrivate_invariant` in the semantic batch coordinates
(those before the Step 3 change of basis of §5.5). The same argument for the `M₃` amplitude and
the `v` block is in `Grassmann.Pseudorandom.Eq30.Third.VInvariance`. The `w` block and the `Ω`
blocks are treated together because the paper's M3-private outer block is
`Fin w ⊕ (Fin ω₁ ⊕ Fin ω₂)`, and its `Ω` part is the `Q` copy of the duplicated private blocks
(`MainTheorem.Eq30.termOneStaticOuterEquiv_symm_omegaQ`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v w

/-- Changing the outer core only on its pure-right `w` slot, and the `Q` copy of the `Ω` batch
arbitrarily, leaves every static coordinate outside those two blocks unchanged. This is the
`w`/`Q`-`Ω` analogue of `cleanKStaticBatchAssignmentEquiv_symm_nonV`. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonWQOmega
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (core core' : CleanKStaticCoreAssignment V g rRows vDim gamma w)
    (hcore : ∀ c : CleanKStaticCoreIndex g rRows vDim gamma w,
      (∀ j : Fin w, c ≠ Sum.inr j) → core c = core' c)
    (omegaP omegaQ omegaQ' : CleanKStaticOmegaAssignment V omega1 omega2)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstaticW : ∀ j : Fin w,
      static ≠ (Sum.inl (Sum.inr j) :
        CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b))
    (hstaticQ1 : ∀ o : Fin omega1,
      static ≠ cleanKStaticOmega1QIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b o)
    (hstaticQ2 : ∀ o : Fin omega2,
      static ≠ cleanKStaticOmega2QIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b o) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((((core, omegaP), omegaQ), gammaBarValues), psiValues), deltaP),
            deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((((core', omegaP), omegaQ'), gammaBarValues), psiValues),
              deltaP), deltaQ)) static := by
  rcases static with rest | psiValue
  · rcases rest with rest | wValue
    · rcases rest with rest | gammaBarValue
      · rcases rest with rest | gammaValue
        · rcases rest with rest | omega2Value
          · rcases rest with rest | omega1Value
            · rcases rest with rest | deltaValue
              · rcases rest with rest | vValue
                · rcases rest with gValue | rowValue
                  · exact hcore _ (by intro j; simp)
                  · exact hcore _ (by intro j; simp)
                · exact hcore _ (by intro j; simp)
              · rcases deltaValue with deltaPValue | deltaQValue <;> rfl
            · rcases omega1Value with omegaPValue | omegaQValue
              · rfl
              · exact False.elim (hstaticQ1 omegaQValue rfl)
          · rcases omega2Value with omegaPValue | omegaQValue
            · rfl
            · exact False.elim (hstaticQ2 omegaQValue rfl)
        · exact hcore _ (by intro j; simp)
      · rfl
    · exact False.elim (hstaticW wValue rfl)
  · rfl

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## The two paper-coordinate vanishing statements -/

/-- Every vector in the image of an `M₁` representative with the same row space has zero
coordinate on the pure-right `w` block of the paper coordinates. -/
theorem MainTheorem.Eq30.firstRow_w_coordinate_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 0).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.wStaticIndex A j))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 0).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact (data.paperCoordinateEquiv_apply_static hnormal z
      (data.source.wStaticIndex A j)).trans
    (data.source.firstRow_w_eq_zero A hnormal data.hUsup
      ⟨z, data.HN.normalForm.rowSpace_eq 0 ▸ hz⟩ j)

/-- Every vector in the image of an `M₁` representative with the same row space has zero
coordinate on every private `Q` static slot of the paper coordinates. -/
theorem MainTheorem.Eq30.firstRow_privateQ_coordinate_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 0).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2)
    (slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.privateQStaticIndex A slot))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 0).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact (data.paperCoordinateEquiv_apply_static hnormal z
      (data.source.privateQStaticIndex A slot)).trans
    (data.source.firstRow_privateQ_eq_zero A hnormal data.hUsup
      ⟨z, data.HN.normalForm.rowSpace_eq 0 ▸ hz⟩ slot)

/-! ## The dual source frequency -/

/-- The first row's dual source frequency is zero on every static `w`
coordinate. -/
theorem MainTheorem.Eq30.firstRowSourceStaticFrequency_w_eq_zero
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V)
    (j : Fin (NormalForm.BlockCounts.pureRightCount A)) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows 0 frequency (data.source.wStaticIndex A j) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.firstRow_w_coordinate_eq_zero
    data hnormal (rows 0) (hrows 0) (Pi.single k 1) j]
  simp

/-- The first row's dual source frequency is zero on every private `Q` static
coordinate. -/
theorem MainTheorem.Eq30.firstRowSourceStaticFrequency_privateQ_eq_zero
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V)
    (slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency
        data rows 0 frequency
        (data.source.privateQStaticIndex A slot) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.firstRow_privateQ_coordinate_eq_zero
    data hnormal (rows 0) (hrows 0) (Pi.single k 1) slot]
  simp

/-! ## Amplitude and fiber invariance -/

/-- The `M₁` row amplitude is unchanged by any static assignment change
confined to the `w` block and the private `Q` blocks. -/
theorem MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_thirdPrivate
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hdiff : ∀ i, static i = static' i ∨
      (∃ j : Fin (NormalForm.BlockCounts.pureRightCount A),
        i = data.source.wStaticIndex A j) ∨
      (∃ slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
          data.source.omega1Count data.source.omega2Count,
        i = data.source.privateQStaticIndex A slot))
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows 0 static frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude
        data B F rows 0 static' frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  refine congrArg (fun character =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character) ?_
  refine hCharacter_eq_of_frequency_zero_on_diff B _ static static' ?_
  intro i
  rcases hdiff i with h | ⟨j, hj⟩ | ⟨slot, hslot⟩
  · exact Or.inl h
  · refine Or.inr ?_
    subst hj
    exact MainTheorem.Eq30.firstRowSourceStaticFrequency_w_eq_zero
      data hnormal rows hrows frequency j
  · refine Or.inr ?_
    subst hslot
    exact MainTheorem.Eq30.firstRowSourceStaticFrequency_privateQ_eq_zero
      data hnormal rows hrows frequency slot

/-- Every `δ`-fiber of the `M₁` amplitudes is unchanged by a static assignment
change confined to the `w` block and the private `Q` blocks. -/
theorem MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_thirdPrivate
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (static static' : HVertex (data.source.simultaneousStaticIndex A) V)
    (hdiff : ∀ i, static i = static' i ∨
      (∃ j : Fin (NormalForm.BlockCounts.pureRightCount A),
        i = data.source.wStaticIndex A j) ∨
      (∃ slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
          data.source.omega1Count data.source.omega2Count,
        i = data.source.privateQStaticIndex A slot))
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static)
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static')
        sourceFrequency target := by
  classical
  unfold deltaFiberValue
  refine Finset.sum_congr rfl (fun frequency _ => ?_)
  rw [MainTheorem.Eq30.paperRowSourceAmplitude_eq_of_thirdPrivate
    data hnormal B F rows hrows static static' hdiff frequency]

/-- **The `M₁` fiber does not depend on the M3-private outer block.** Two batch assignments
that agree on the core outside the pure-right `w` slot, and may differ in the `Q` copy of
`Ω`, give the same `δ`-fiber value of the `M₁` amplitude. This is the paper's statement
"λ₁ does not depend on `q_{Ω₁∪Ω₂}` and `w`" in the semantic batch coordinates. -/
theorem MainTheorem.Eq30.firstRowFiber_thirdPrivate_invariant
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (core core' : CleanKStaticCoreAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A))
    (hcore : ∀ c,
      (∀ j : Fin (NormalForm.BlockCounts.pureRightCount A), c ≠ Sum.inr j) →
        core c = core' c)
    (pOmega qOmega qOmega' : CleanKStaticOmegaAssignment V
      data.source.omega1Count data.source.omega2Count)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core, pOmega), qOmega) gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V
            ((core', pOmega), qOmega') gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  refine MainTheorem.Eq30.deltaFiberValue_paperRowSourceAmplitude_eq_of_thirdPrivate
    data hnormal B F rows hrows _ _ ?_ sourceFrequency target
  intro i
  by_cases hw : ∃ j : Fin (NormalForm.BlockCounts.pureRightCount A),
      i = data.source.wStaticIndex A j
  · exact Or.inr (Or.inl hw)
  by_cases hq : ∃ slot : CleanKStaticPrivatePQIndex data.source.deltaTailCount
      data.source.omega1Count data.source.omega2Count,
      i = data.source.privateQStaticIndex A slot
  · exact Or.inr (Or.inr hq)
  refine Or.inl ?_
  unfold MainTheorem.Eq30.staticAssignmentOfBatches
  exact cleanKStaticBatchAssignmentEquiv_symm_nonWQOmega
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count
    data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
    core core' hcore pOmega qOmega qOmega' gammaBarValues psiValues deltaP
    deltaQ i
    (fun j hj => hw ⟨j, hj⟩)
    (fun o hj => hq ⟨Sum.inl (Sum.inr o), hj⟩)
    (fun o hj => hq ⟨Sum.inr o, hj⟩)

end Grassmann.Pseudorandom
