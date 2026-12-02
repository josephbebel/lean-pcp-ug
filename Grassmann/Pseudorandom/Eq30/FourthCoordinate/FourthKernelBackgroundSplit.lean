import Grassmann.Pseudorandom.Eq30.SourceMass.JointRPartialFourier

/-!
# The M4 kernel background split

The retained Step-1 M4 kernel graph is expressed on the direct sum of the
common-fourwise background and the common first-three `R` background.  This
file proves that the apparent fourwise-to-R cross-map is zero, identifies the
remaining R frequency with the concrete fourth residual map, and separates
the quotient-static and kernel characters before any absolute value.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- The first-three component of the M4 graph frequency.  This is the
remaining `rRows` frequency after the free fourwise component is exposed. -/
noncomputable def fourthKernelRRowsFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (carrier : fourthQuotientFourwiseIndex data → V) :
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) → V :=
  fun firstThree =>
    dualFrequencyAction
      (fourthKernelBackgroundCarrierMap data hnormal) carrier
      (Sum.inr firstThree)

/-- The dual M4 graph has the free fourwise frequency as its left
background restriction. -/
theorem dualFrequencyAction_fourthKernelBackgroundCarrierMap_inl
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (carrier : fourthQuotientFourwiseIndex data → V)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    dualFrequencyAction
        (fourthKernelBackgroundCarrierMap data hnormal) carrier
        (Sum.inl fourwise) =
      carrier (Sum.inr fourwise) := by
  classical
  unfold dualFrequencyAction
  calc
    (∑ source,
        (fourthKernelBackgroundCarrierMap data hnormal
          (Pi.single source 1)) (Sum.inl fourwise) • carrier source) =
        ∑ source,
          (Pi.single source 1) (Sum.inr fourwise) • carrier source := by
      apply Finset.sum_congr rfl
      intro source _
      rw [fourthKernelBackgroundCarrierMap_inl]
      rfl
    _ = carrier (Sum.inr fourwise) := by
      rw [Finset.sum_eq_single (Sum.inr fourwise)]
      · rw [Pi.single_eq_same]
        exact one_smul F2 (carrier (Sum.inr fourwise))
      · intro source _ hsource
        rw [Pi.single_eq_of_ne (Ne.symm hsource), zero_smul]
      · intro h
        exact (h (Finset.mem_univ _)).elim

/-- Exact `g ⊕ rRows` split of the dual M4 graph frequency. -/
theorem dualFrequencyAction_fourthKernelBackgroundCarrierMap_eq_sumElim
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (carrier : fourthQuotientFourwiseIndex data → V) :
    dualFrequencyAction
        (fourthKernelBackgroundCarrierMap data hnormal) carrier =
      Sum.elim (fun fourwise => carrier (Sum.inr fourwise))
        (fourthKernelRRowsFrequency data hnormal carrier) := by
  funext background
  rcases background with fourwise | firstThree
  · exact dualFrequencyAction_fourthKernelBackgroundCarrierMap_inl
      data hnormal carrier fourwise
  · rfl

/-- The coefficient-space map whose transpose records how the free fourwise
carrier frequency contributes to the first-three background frequency. -/
noncomputable def fourthKernelFourwiseToRRowsMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → F2) →ₗ[F2]
      (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) → F2) :=
  (LinearMap.funLeft F2 F2 (fun firstThree =>
      (Sum.inr firstThree : step1KernelBackgroundIndex data))).comp
    ((fourthKernelBackgroundCarrierMap data hnormal).comp
      (sumInrCoordinateMap
        (Basis26.FourthRow.CoefficientSplitIndex
          data.source.sharedA2 data.source.finePartition)
        (Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))))

/-- A pure common-fourwise carrier has no first-three kernel coordinate.
This is the direct-sum geometry hidden by the abstract inverse used to define
`fourthQuotientFourwiseSourceEquiv`. -/
theorem fourthKernelBackgroundCarrierMap_freeFourwise_rRows_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → F2)
    (firstThree : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    fourthKernelBackgroundCarrierMap data hnormal
        (Sum.elim (fun _ => 0) fourwise) (Sum.inr firstThree) = 0 := by
  classical
  let carrier : fourthQuotientFourwiseIndex data → F2 :=
    Sum.elim (fun _ => 0) fourwise
  let source :=
    (fourthQuotientFourwiseSourceEquiv data hnormal).symm carrier
  have hcarrier :
      fourthQuotientFourwiseSourceEquiv data hnormal source = carrier := by
    exact (fourthQuotientFourwiseSourceEquiv data hnormal).apply_symm_apply
      carrier
  have hcoefficient :
      data.fourthCoefficientSourceMap hnormal source = 0 := by
    funext coefficient
    have hcoordinate := congrFun hcarrier (Sum.inl coefficient)
    rw [fourthQuotientFourwiseSourceEquiv_apply] at hcoordinate
    exact hcoordinate
  let physical := data.fourthSourceToPhysical source
  have hphysicalCoefficient :
      Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
          data.hUsup physical = 0 := by
    apply (Basis26.FourthRow.liveStaticCoefficientBasis
      data.source.sharedA2 data.source.finePartition).equivFun.injective
    simpa [Basis26.NormalForm.fourthCoefficientSourceMap, physical,
      LinearMap.comp_apply] using hcoefficient
  have htriple : Basis26.toTripleQuotient A 3 physical = 0 := by
    apply (Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal data.hPairDis data.hUsup).injective
    simpa [Basis26.FourthRow.physicalToCoefficient,
      LinearMap.comp_apply] using hphysicalCoefficient
  let fourwiseQuotient :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 :=
    ⟨(NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        physical.1,
      ⟨physical.1, physical.property, rfl⟩⟩
  have hfirstThreeQuotient :
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          fourwiseQuotient.1 = 0 := by
    have hvalues := congrArg Subtype.val htriple
    change
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
            physical.1) = 0 at hvalues
    change
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
            physical.1) = 0
    exact hvalues
  have hfourwiseQuotient : fourwiseQuotient = 0 := by
    apply (NormalForm.Assembly.firstThreeQuotient_coreTail A).2
    simpa using hfirstThreeQuotient
  have hquotient :
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          (data.HN.coeffMap 3 source) = 0 := by
    have hvalues := congrArg Subtype.val hfourwiseQuotient
    simpa [fourwiseQuotient, physical,
      Basis26.NormalForm.fourthSourceToPhysical] using hvalues
  have hpaper :
      paperFourthRawSourceMap data hnormal source
          (Sum.inl (Sum.inr firstThree)) = 0 := by
    unfold paperFourthRawSourceMap
    simp only [LinearMap.comp_apply]
    calc
      _ = (NormalForm.fourwiseBasis A hnormal data.hPairDis data.hUsup).repr
          ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
            (data.HN.coeffMap 3 source)) (Sum.inr firstThree) :=
        NormalForm.ambientBasis_repr_inl A hnormal data.hPairDis data.hUsup
          (data.HN.coeffMap 3 source) (Sum.inr firstThree)
      _ = 0 := by rw [hquotient]; simp
  change fourthKernelRawSourceMap data hnormal source
      (Sum.inl (Sum.inr firstThree)) = 0
  unfold fourthKernelRawSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [Finsupp.add_apply, hpaper, zero_add]
  unfold Basis26.NormalForm.fourthRawForm18SourceMap
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨coordinate, hcoordinate⟩
  cases hcoordinate

/-- Consequently the apparent free-fourwise-to-first-three graph cross-map
is the zero map. -/
theorem fourthKernelFourwiseToRRowsMap_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    fourthKernelFourwiseToRRowsMap data hnormal = 0 := by
  apply LinearMap.ext
  intro fourwise
  funext firstThree
  change fourthKernelBackgroundCarrierMap data hnormal
      (Sum.elim (fun _ => 0) fourwise) (Sum.inr firstThree) = 0
  exact
    fourthKernelBackgroundCarrierMap_freeFourwise_rRows_eq_zero
      data hnormal fourwise firstThree

/-- The part of the first-three M4 graph frequency contributed by the fixed
complete fourth quotient frequency. -/
noncomputable def fourthKernelFixedRRowsFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) → V :=
  fun firstThree =>
    dualFrequencyAction
      (fourthKernelBackgroundCarrierMap data hnormal)
      (Sum.elim target (fun _ => 0)) (Sum.inr firstThree)

/-- The first-three graph frequency is affine in the free fourwise frequency:
its linear part is the transpose of `fourthKernelFourwiseToRRowsMap`. -/
theorem fourthKernelRRowsFrequency_sumElim
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V) :
    fourthKernelRRowsFrequency data hnormal
        (Sum.elim target fourwise) =
      fun firstThree =>
        fourthKernelFixedRRowsFrequency data hnormal target firstThree +
          dualFrequencyAction
            (fourthKernelFourwiseToRRowsMap data hnormal)
            fourwise firstThree := by
  classical
  funext firstThree
  unfold fourthKernelRRowsFrequency
    fourthKernelFixedRRowsFrequency
  have hcarrier :
      Sum.elim target fourwise =
        fun coordinate =>
          Sum.elim target (fun _ => 0) coordinate +
            Sum.elim (fun _ => 0) fourwise coordinate := by
    funext coordinate
    rcases coordinate with coefficient | g <;> simp
  rw [hcarrier]
  have hsplit := congrFun
    (dualFrequencyAction_add
      (fourthKernelBackgroundCarrierMap data hnormal)
      (Sum.elim target (fun _ => 0))
      (Sum.elim (fun _ => 0) fourwise))
    (Sum.inr firstThree)
  have hsum :
      (fun coordinate =>
        Sum.elim target (fun _ => 0) coordinate +
          Sum.elim (fun _ => 0) fourwise coordinate) =
        Sum.elim target (fun _ => 0) +
          Sum.elim (fun _ => 0) fourwise := rfl
  rw [hsum, hsplit]
  simp only [Pi.add_apply]
  congr 1
  calc
    dualFrequencyAction
          (fourthKernelBackgroundCarrierMap data hnormal)
          (Sum.elim (fun _ => 0) fourwise) (Sum.inr firstThree) =
        dualFrequencyAction
          (fourthKernelBackgroundCarrierMap data hnormal)
          (dualFrequencyAction
            (sumInrCoordinateMap
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition)
              (Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))
            fourwise) (Sum.inr firstThree) := by
      rw [dualFrequencyAction_sumInrCoordinateMap]
    _ = dualFrequencyAction
          ((fourthKernelBackgroundCarrierMap data hnormal).comp
            (sumInrCoordinateMap
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition)
              (Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))))
          fourwise (Sum.inr firstThree) := by
      rw [dualFrequencyAction_comp]
    _ = dualFrequencyAction
          (LinearMap.funLeft F2 F2 (fun firstThree =>
            (Sum.inr firstThree : step1KernelBackgroundIndex data)))
          (dualFrequencyAction
            ((fourthKernelBackgroundCarrierMap data hnormal).comp
              (sumInrCoordinateMap
                (Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition)
                (Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))))
            fourwise) firstThree := by
      rw [dualFrequencyAction_funLeft_apply]
    _ = dualFrequencyAction
          (fourthKernelFourwiseToRRowsMap data hnormal)
          fourwise firstThree := by
      rw [dualFrequencyAction_comp]
      rfl

/-- The fixed common-R graph frequency is the dual of its concrete source
map. -/
theorem fourthKernelFixedRRowsFrequency_eq_dual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    fourthKernelFixedRRowsFrequency data hnormal target =
      dualFrequencyAction (fourthKernelFixedRRowsSourceMap data hnormal)
        target := by
  funext firstThree
  unfold fourthKernelFixedRRowsFrequency
    fourthKernelFixedRRowsSourceMap
  rw [← dualFrequencyAction_comp, ← dualFrequencyAction_comp]
  rw [dualFrequencyAction_sumInlCoordinateMap]
  rw [dualFrequencyAction_funLeft_apply]

/-- Exact dual split after the free-fourwise-to-R cross-map vanishes. -/
theorem dualFrequencyAction_fourthKernelBackgroundCarrierMap_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V) :
    dualFrequencyAction
        (fourthKernelBackgroundCarrierMap data hnormal)
        (Sum.elim target fourwise) =
      Sum.elim fourwise
        (dualFrequencyAction
          (fourthKernelFixedRRowsSourceMap data hnormal) target) := by
  funext coordinate
  rcases coordinate with g | r
  · exact dualFrequencyAction_fourthKernelBackgroundCarrierMap_inl
      data hnormal (Sum.elim target fourwise) g
  · change fourthKernelRRowsFrequency data hnormal
        (Sum.elim target fourwise) r = _
    rw [fourthKernelRRowsFrequency_sumElim]
    rw [fourthKernelFourwiseToRRowsMap_eq_zero]
    rw [dualFrequencyAction_zeroMap]
    rw [fourthKernelFixedRRowsFrequency_eq_dual]
    simp

/-- With the cross-map truth gate, the retained M4 background character is
exactly the free fourwise character times the fixed common-R character. -/
theorem hCharacter_fourthKernelBackgroundCarrierMap_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (g : HVertex
      (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) V)
    (rRows : HVertex
      (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) V) :
    hCharacter B
        (dualFrequencyAction
          (fourthKernelBackgroundCarrierMap data hnormal)
          (Sum.elim target fourwise))
        (Sum.elim g rRows) =
      hCharacter B
          (dualFrequencyAction
            (fourthKernelFixedRRowsSourceMap data hnormal) target)
          rRows *
        hCharacter B fourwise g := by
  rw [dualFrequencyAction_fourthKernelBackgroundCarrierMap_split]
  rw [hCharacter_sumElim]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- Restrict the Step-1 fourth quotient source map to the literal common-R
static rows. -/
noncomputable def step1FourthQuotientRRowsSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2) →ₗ[F2]
      (data.RRowsIndex → F2) :=
  ((LinearMap.funLeft F2 F2 data.rRowsStaticIndex).comp
    (LinearMap.funLeft F2 F2 Sum.inl)).comp
      data.step1FourthSemanticSourceMap

/-- The Step-1 quotient source has zero common-R restriction. -/
theorem step1FourthQuotientRRowsSourceMap_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    step1FourthQuotientRRowsSourceMap data = 0 := by
  apply LinearMap.ext
  intro source
  funext j
  change data.step1FourthSemanticSourceMap source
      (Sum.inl (data.rRowsStaticIndex j)) = 0
  exact step1FourthSemanticSourceMap_rRows_eq_zero data source j

/-- The quotient-static character is independent of the exposed common-R
assignment; only the retained kernel character carries that phase. -/
theorem hCharacter_step1FourthQuotient_static_split_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (B : Pairing V)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (g : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V)
    (r : data.RRowsIndex → V)
    (rest : step1KernelOuterRest data V)
    (gammaBarValues : StaticGammaBar data V)
    (psiValues : StaticPsi data V)
    (deltaP deltaQ : StaticDelta data V) :
    hCharacter B
        (fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate))
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm (Sum.elim g r, rest))
          gammaBarValues psiValues deltaP deltaQ) =
      hCharacter B
        (fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate))
        (staticAssignmentOfBatches data V
          ((step1KernelOuterEquiv data).symm
            (Sum.elim g (0 : data.RRowsIndex → V), rest))
          gammaBarValues psiValues deltaP deltaQ) := by
  rw [step1KernelStatic_split_rRows]
  let zeroStatic := staticAssignmentOfBatches data V
    ((step1KernelOuterEquiv data).symm
      (Sum.elim g (0 : data.RRowsIndex → V), rest))
    gammaBarValues psiValues deltaP deltaQ
  let rStatic := step1RStaticAssignment data r
  change hCharacter B _ (zeroStatic + rStatic) = hCharacter B _ zeroStatic
  change hCharacter B _ (fun i => zeroStatic i + rStatic i) = _
  rw [hCharacter_add_right]
  dsimp only [rStatic]
  rw [step1RStaticAssignment_eq_funLeft]
  rw [hCharacter_tupleLinearMapAction]
  have hfrequency :
      dualFrequencyAction
          (LinearMap.funLeft F2 F2 data.rRowsStaticIndex)
          (fun staticCoordinate =>
            dualFrequencyAction data.step1FourthSemanticSourceMap target
              (Sum.inl staticCoordinate)) =
        dualFrequencyAction
          (step1FourthQuotientRRowsSourceMap data) target := by
    have hstatic :
        (fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate)) =
          dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
            (dualFrequencyAction data.step1FourthSemanticSourceMap target) := by
      funext staticCoordinate
      rw [dualFrequencyAction_funLeft_apply]
    rw [hstatic]
    unfold step1FourthQuotientRRowsSourceMap
    rw [dualFrequencyAction_comp, dualFrequencyAction_comp]
  rw [hfrequency]
  rw [step1FourthQuotientRRowsSourceMap_eq_zero]
  rw [dualFrequencyAction_zeroMap]
  rw [hCharacter_zero]
  ring

end MainTheorem.Eq30

end Grassmann.Pseudorandom
