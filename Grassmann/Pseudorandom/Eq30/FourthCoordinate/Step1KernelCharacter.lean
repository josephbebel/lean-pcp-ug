import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1KernelRefinedPaperAggregate

/-! The Step 1 fourth-row kernel character and its exact fourwise frequency sum. -/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Drop a zero-frequency block and read the two surviving blocks in reverse order. -/
theorem hCharacter_swap_live_of_left_zero
    {Old First Four V : Type*} [Fintype Old] [Fintype First] [Fintype Four]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T x : (Old ⊕ First) ⊕ Four → V)
    (hzero : ∀ j : Old, T (Sum.inl (Sum.inl j)) = 0) :
    hCharacter B T x =
      hCharacter B
        (Sum.elim (fun j : Four => T (Sum.inr j))
          (fun j : First => T (Sum.inl (Sum.inr j))))
        (Sum.elim (fun j : Four => x (Sum.inr j))
          (fun j : First => x (Sum.inl (Sum.inr j)))) := by
  let e : Old ⊕ (Four ⊕ First) ≃ (Old ⊕ First) ⊕ Four :=
    (Equiv.sumCongr (Equiv.refl Old) (Equiv.sumComm Four First)).trans
      (Equiv.sumAssoc Old First Four).symm
  calc
    _ = hCharacter B (T ∘ e) (x ∘ e) := hCharacter_comp_equiv B e T x
    _ = hCharacter B (fun j => T (e (Sum.inr j))) (fun j => x (e (Sum.inr j))) :=
      hCharacter_sum_live_of_static_zero B (T ∘ e) (x ∘ e) hzero
    _ = _ := by
      apply congrArg₂ (hCharacter B)
      all_goals
        funext j
        rcases j with j | j <;> rfl

/-- The retained M4 kernel character is exactly a character of the two outer
intersection backgrounds.  All other static batches disappear before any
absolute value is taken. -/
theorem hCharacter_fourthKernel_staticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (source : Fin idx.1 → V)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    hCharacter B
        (fun staticCoordinate =>
          dualFrequencyAction
            (fourthKernelSemanticSourceMap data hnormal) source
            (Sum.inl staticCoordinate))
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues psiValues deltaP deltaQ) =
      hCharacter B
        (dualFrequencyAction
          (fourthKernelBackgroundSourceMap data hnormal) source)
        (step1KernelOuterEquiv data outer).1 := by
  classical
  let Old := data.source.sharedA2.fullA7SimultaneousCoefficientIndex data.source.finePartition
  let First := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let Four := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  let e : (Old ⊕ First) ⊕ Four ≃ data.source.simultaneousSplitIndex A :=
    data.source.simultaneousStaticLiveEquiv A
  letI : Fintype Old := Fintype.ofInjective
    (fun j : Old => e (Sum.inl (Sum.inl j)))
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  let staticAssignment :=
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer
      gammaBarValues psiValues deltaP deltaQ
  let x : HVertex (data.source.simultaneousSplitIndex A) V :=
    Sum.elim staticAssignment 0
  let T : data.source.simultaneousSplitIndex A → V :=
    dualFrequencyAction (fourthKernelSemanticSourceMap data hnormal) source
  have hlive (live : data.source.simultaneousLiveIndex) : T (Sum.inr live) = 0 := by
    unfold T dualFrequencyAction
    apply Finset.sum_eq_zero
    intro sourceCoordinate _
    rw [fourthKernelSemanticSourceMap_live_eq_zero]
    simp
  have hstatic :
      hCharacter B T x =
        hCharacter B (fun j => T (Sum.inl j)) staticAssignment :=
    hCharacter_sum_static_of_live_zero B T x hlive
  have hzero (j : Old) : T (e (Sum.inl (Sum.inl j))) = 0 :=
    dualFrequencyAction_fourthKernelSemanticSourceMap_apply_staticLiveEquiv
      data hnormal source (Sum.inl (Sum.inl j))
  calc
    _ = hCharacter B T x := hstatic.symm
    _ = hCharacter B (T ∘ e) (x ∘ e) := hCharacter_comp_equiv B e T x
    _ = _ := by
      refine (hCharacter_swap_live_of_left_zero B (T ∘ e) (x ∘ e) hzero).trans ?_
      apply congrArg₂ (hCharacter B)
      · funext j
        rcases j with j | j
        · exact dualFrequencyAction_fourthKernelSemanticSourceMap_apply_staticLiveEquiv
            data hnormal source (Sum.inr j)
        · exact dualFrequencyAction_fourthKernelSemanticSourceMap_apply_staticLiveEquiv
            data hnormal source (Sum.inl (Sum.inr j))
      · funext j
        rcases j with j | j <;> rfl

/-- At a genuine Step-1 static assignment, the complete M4 quotient fiber is
exactly a sum over the free common-fourwise frequency.  The first-three
kernel background is retained as the graph over the quotient-plus-fourwise
carrier, so no kernel character or signed cancellation is discarded. -/
theorem step1KernelRefinedFourthCoefficient_staticAssignment_eq_fourwiseSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    step1KernelRefinedFourthCoefficient data hnormal B F
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues psiValues deltaP deltaQ)
        target =
      ∑ fourwiseFrequency :
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm
              (Sum.elim target fourwiseFrequency)) *
          hCharacter B
            (dualFrequencyAction
              (fourthKernelBackgroundCarrierMap data hnormal)
              (Sum.elim target fourwiseFrequency))
            (step1KernelOuterEquiv data outer).1 := by
  classical
  let Coefficient := Basis26.FourthRow.CoefficientSplitIndex
    data.source.sharedA2 data.source.finePartition
  let Fourwise := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  let frequencyEquiv :
      (Fin idx.1 → V) ≃
        (fourthQuotientFourwiseIndex data → V) :=
    fourthQuotientFourwiseFrequencyEquiv data hnormal
  let splitCarrier := Equiv.sumArrowEquivProdArrow Coefficient Fourwise V
  let sourceSplit := frequencyEquiv.trans splitCarrier
  have hsourceSplit
      (coefficientFrequency : Coefficient → V)
      (fourwiseFrequency : Fourwise → V) :
      sourceSplit.symm (coefficientFrequency, fourwiseFrequency) =
        frequencyEquiv.symm
          (Sum.elim coefficientFrequency fourwiseFrequency) := by
    rfl
  have hcoefficient
      (coefficientFrequency : Coefficient → V)
      (fourwiseFrequency : Fourwise → V) :
      dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
          (sourceSplit.symm (coefficientFrequency, fourwiseFrequency)) =
        coefficientFrequency := by
    rw [hsourceSplit]
    rw [dualFrequencyAction_fourthCoefficient_frequencyEquiv_symm]
    rfl
  have hkernel
      (coefficientFrequency : Coefficient → V)
      (fourwiseFrequency : Fourwise → V) :
      dualFrequencyAction
          (fourthKernelBackgroundSourceMap data hnormal)
          (sourceSplit.symm (coefficientFrequency, fourwiseFrequency)) =
        dualFrequencyAction
          (fourthKernelBackgroundCarrierMap data hnormal)
          (Sum.elim coefficientFrequency fourwiseFrequency) := by
    rw [hsourceSplit]
    rw [dualFrequencyAction_fourthKernelBackground_eq_carrier]
    rw [frequencyEquiv.apply_symm_apply]
  unfold step1KernelRefinedFourthCoefficient
    step1FourthKernelSourceAmplitude
  simp_rw [hCharacter_fourthKernel_staticAssignmentOfBatches
    data hnormal B]
  let summand := fun source : Fin idx.1 → V =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) source *
        hCharacter B
          (dualFrequencyAction
            (fourthKernelBackgroundSourceMap data hnormal) source)
          (step1KernelOuterEquiv data outer).1 *
      if dualFrequencyAction (data.fourthCoefficientSourceMap hnormal) source =
          target then 1 else 0
  change (∑ source, summand source) = _
  calc
    (∑ source, summand source) =
        ∑ pair : (Coefficient → V) × (Fourwise → V),
          summand (sourceSplit.symm pair) := by
      exact (Equiv.sum_comp sourceSplit.symm summand).symm
    _ = ∑ coefficientFrequency : Coefficient → V,
          ∑ fourwiseFrequency : Fourwise → V,
            summand
              (sourceSplit.symm
                (coefficientFrequency, fourwiseFrequency)) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [Finset.sum_eq_single target]
      · apply Finset.sum_congr rfl
        intro fourwiseFrequency _
        unfold summand
        rw [hcoefficient target fourwiseFrequency]
        rw [hkernel target fourwiseFrequency]
        rw [hsourceSplit target fourwiseFrequency]
        simp [frequencyEquiv]
      · intro coefficientFrequency _ hne
        apply Finset.sum_eq_zero
        intro fourwiseFrequency _
        unfold summand
        rw [hcoefficient coefficientFrequency fourwiseFrequency]
        simp [hne]
      · simp

end MainTheorem.Eq30

end Grassmann.Pseudorandom
