import Grassmann.Pseudorandom.Eq30.SignedBatchBound.PreCauchyEquation29Summand

/-!
# The complete fourth common-live pullback and the signed four-coefficient aggregate

For equations (18), (29) and (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The *live* coordinates are the variables of the §7
inputs `K₁, …, K₄` with the `σ(·)` terms removed; a *common-live pullback* evaluates the four row
factors along their live maps at one common live assignment and averages over it. The *five
batches* are the outer static coordinates and the four static batches of the Cauchy–Schwarz
steps of (30) (`GammaBar` = `u_{Γ̄}`, `Psi7b` = `z_{Ψ₇b}`, and the private `Δ_{[2:m]}` batches
`deltaP`, `deltaQ`). Before any Cauchy–Schwarz step, the form-(18) diagonal is rewritten in
several equal signed forms:

* the complete fourth common-live pullback equals the translated role sum
  (`MainTheorem.Eq30.fullFourthRolePullback_eq_translatedRoleCoefficientSum`);
* at a fixed static assignment, the live average equals the translated role sum after the
  equation-(29) reindexing (`MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_translatedRoleSum`);
* the form-(18) diagonal equals the five-batch average `MainTheorem.Eq30.cleanCoefficientAggregate`,
  also in the final coordinates after the basis change of Step 3 of §5.5, and equals the signed
  role diagonal `MainTheorem.Eq30.signedBatchRoleDiagonal`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- If the live maps of the first three rows are the cleared maps K1, K2, K3 composed with their
source maps, then at every static assignment the complete fourth common-live pullback
`fullFourthRolePullback` equals the translated role sum `translatedRoleCoefficientSum`. -/
theorem MainTheorem.Eq30.fullFourthRolePullback_eq_translatedRoleCoefficientSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal)) :
    MainTheorem.Eq30.fullFourthRolePullback
        data hnormal F rows static =
      MainTheorem.Eq30.translatedRoleCoefficientSum
        data hnormal B F rows static := by
  rw [MainTheorem.Eq30.fullFourthRolePullback_eq_fullSourceConstraint
    data hnormal B hB F rows static hfirst hsecond hthird]
  exact (MainTheorem.Eq30.translatedRoleCoefficientSum_eq_fullSourceConstraint
    data hnormal B hB F rows static).symm

/-- At a complete translated source, the product of the four restricted Fourier coefficients
`restrictedSourceProduct` equals the product of the four source fibers
`physicalSourceWeight`. -/
theorem MainTheorem.Eq30.restrictedSourceProduct_eq_physicalSourceWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : MainTheorem.Eq30.PaperSource data V) :
    MainTheorem.Eq30.restrictedSourceProduct
        data hnormal B F rows static source =
      MainTheorem.Eq30.physicalSourceWeight
        data hnormal B F rows static source := by
  unfold MainTheorem.Eq30.restrictedSourceProduct
    MainTheorem.Eq30.normalizedCoefficientProduct
    MainTheorem.Eq30.physicalSourceWeight
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 3 (data.fourthCoefficientSourceMap hnormal) static]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 2 (Basis26.ThirdRow.sourceMap data hnormal) static]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 1 (Basis26.SecondRow.sourceMap data hnormal) static]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 0 (Basis26.FirstRow.sourceMap data) static]
  unfold MainTheorem.Eq30.Canonical.fourthSource
    MainTheorem.Eq30.Canonical.thirdSource
    MainTheorem.Eq30.Canonical.secondSource
    MainTheorem.Eq30.Canonical.firstSource
  ring

/-- The equation-(29) reindexing at a fixed static assignment: if the live maps of the four rows
are the equation-(29) maps, the live average `paperFixedStaticLiveAverage` equals the translated
role sum `translatedRoleCoefficientSum`, a sum over the eleven paper roles in which the
fourth-static frequency and the induced translations are still summed with their signs. -/
theorem MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_translatedRoleSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hfourth : data.paperLiveMap (rows 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal)) :
    MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static =
      MainTheorem.Eq30.translatedRoleCoefficientSum
        data hnormal B F rows static := by
  rw [MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_signedPaperSum
    data hnormal B hB F rows static hfirst hsecond hthird hfourth]
  unfold MainTheorem.Eq30.signedPaperFrequencyAmplitude
    MainTheorem.Eq30.paperCoefficientProduct
    MainTheorem.Eq30.translatedRoleCoefficientSum
    MainTheorem.Eq30.translatedRoleCoefficientProduct
  rw [Finset.sum_comm]

/-- The average over the five static batches (outer, `GammaBar`, `Psi`, `deltaP`, `deltaQ`) of
the clean four-coefficient diagonal `cleanFixedStaticCoefficientDiagonal` at the assembled static
assignment. -/
noncomputable def MainTheorem.Eq30.cleanCoefficientAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ) :
    ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
              data hnormal B F
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues psiValues deltaP deltaQ))))))

/-- The analogue of `MainTheorem.Eq30.cleanCoefficientAggregate` in the final batch coordinates
after the basis change of Step 3; the enlarged final `Gamma` block is part of `outer`. -/
noncomputable def MainTheorem.Eq30.finalCleanCoefficientAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
    Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.FinalStaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
            MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
              data hnormal B F
                (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
                  gammaBarValues psiValues deltaP deltaQ))))))

/-- The basis change of Step 3 does not change the signed four-coefficient aggregate:
`cleanCoefficientAggregate = finalCleanCoefficientAggregate`. On both sides each `GammaBar`
batch occurs once. -/
theorem MainTheorem.Eq30.cleanCoefficientAggregate_eq_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.cleanCoefficientAggregate data hnormal B F =
      MainTheorem.Eq30.finalCleanCoefficientAggregate data hnormal B F := by
  let weight : HVertex (data.source.simultaneousStaticIndex A) V → ℝ :=
    fun static => MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
      data hnormal B F static
  unfold MainTheorem.Eq30.cleanCoefficientAggregate
    MainTheorem.Eq30.finalCleanCoefficientAggregate
  calc
    _ = Probability.avg weight := by
      exact (avg_cleanKStatic_eq_batch_averages
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count
        data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
        weight).symm
    _ = _ := by
      simpa [weight] using
        (MainTheorem.Eq30.avg_semanticStatic_eq_finalBatchAverages data weight)

/-- The form-(18) diagonal `form18ThreeStaticFrequencyDiagonal` equals the five-batch aggregate
`cleanCoefficientAggregate`. The proof identifies the diagonal with the common-ambient
correlation in the simultaneous paper split, and then writes its static average in the five
batch coordinates. -/
theorem MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal_eq_cleanCoefficientAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal data hnormal B F =
      MainTheorem.Eq30.cleanCoefficientAggregate data hnormal B F := by
  classical
  have hform18 :
      MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal
          data hnormal B F =
        MainTheorem.Eq30.paperStaticLiveCorrelation
          data F (data.paperRows hnormal) := by
    calc
      MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal data hnormal B F =
          MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal
            data hnormal B F :=
        (MainTheorem.Eq30.cleanThreeStaticFrequencyDiagonal_eq_form18
          data hnormal B F).symm
      _ = MainTheorem.Eq30.cleanStaticFrequencyDiagonal data hnormal B F :=
        (MainTheorem.Eq30.cleanStaticFrequencyDiagonal_eq_threeStatic
          data hnormal B F).symm
      _ = MainTheorem.Eq30.basis26Correlation data hnormal F :=
        (MainTheorem.Eq30.basis26Correlation_eq_cleanStaticFrequencyDiagonal
          data hnormal B hB F).symm
      _ = MainTheorem.Boundary.commonAmbientCorrelation
          F idx (data.paperRows hnormal) := rfl
      _ = MainTheorem.Eq30.paperStaticLiveCorrelation
          data F (data.paperRows hnormal) :=
        MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_paperSplit
          data F (data.paperRows hnormal)
  rw [hform18]
  unfold MainTheorem.Eq30.paperStaticLiveCorrelation
    MainTheorem.Eq30.cleanCoefficientAggregate
  have hstatic :
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F (data.paperRows hnormal) static) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static) := by
    apply congrArg Probability.avg
    funext static
    exact MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
      data hnormal B hB F static
  change
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.paperFixedStaticLiveAverage
        data F (data.paperRows hnormal) static) = _
  rw [hstatic]
  exact avg_cleanKStatic_eq_batch_averages
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
    (fun static =>
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
        data hnormal B F static)

/-- The form-(18) diagonal equals the aggregate `finalCleanCoefficientAggregate` in the final
static coordinates of Step 3. -/
theorem MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal_eq_finalCleanCoefficientAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal data hnormal B F =
      MainTheorem.Eq30.finalCleanCoefficientAggregate data hnormal B F := by
  rw [MainTheorem.Eq30.form18ThreeStaticFrequencyDiagonal_eq_cleanCoefficientAggregate
    data hnormal B hB F]
  exact MainTheorem.Eq30.cleanCoefficientAggregate_eq_final
    data hnormal B F

/-- If `F` is basis-invariant, the rows have the paper rowspaces, and their live maps are the
equation-(29) maps, then the clean four-coefficient aggregate equals the signed eleven-role
diagonal `signedBatchRoleDiagonal`, the form to which the first triangle inequality is applied.
The fourth-static sum is still inside each role term. -/
theorem MainTheorem.Eq30.cleanCoefficientAggregate_eq_signedBatchRoleDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hfourth : data.paperLiveMap (rows 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal)) :
    MainTheorem.Eq30.cleanCoefficientAggregate data hnormal B F =
      MainTheorem.Eq30.signedBatchRoleDiagonal data hnormal B F rows := by
  classical
  have hfixed (static :
      HVertex (data.source.simultaneousStaticIndex A) V) :
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static := by
    calc
      MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static =
        MainTheorem.Eq30.paperFixedStaticLiveAverage
          data F (data.paperRows hnormal) static :=
        (MainTheorem.Eq30.fixedStaticLiveAvg_eq_cleanCoefficientDiagonal
          data hnormal B hB F static).symm
      _ = MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static := by
        unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
        apply congrArg Probability.avg
        funext live
        apply Finset.prod_congr rfl
        intro s _
        unfold MainTheorem.Eq30.paperSplitRowFactor
        exact MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq
          hBasis idx (data.paperRows hnormal) rows s (hrows s)
          (fun coordinate =>
            Sum.elim static live (data.paperSplit coordinate))
  calc
    MainTheorem.Eq30.cleanCoefficientAggregate data hnormal B F =
        Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
            data hnormal B F static) := by
      unfold MainTheorem.Eq30.cleanCoefficientAggregate
      exact (avg_cleanKStatic_eq_batch_averages
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count
        data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
        (fun static =>
          MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
            data hnormal B F static)).symm
    _ = Probability.avg (fun static :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static) := by
      apply congrArg Probability.avg
      funext static
      exact hfixed static
    _ = MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows := by
      change MainTheorem.Eq30.paperStaticLiveCorrelation data F rows = _
      exact MainTheorem.Eq30.paperStaticLiveCorrelation_eq_signedBatchDiagonal
        data hnormal B hB F rows hfirst hsecond hthird hfourth
    _ = MainTheorem.Eq30.signedBatchRoleDiagonal data hnormal B F rows :=
      MainTheorem.Eq30.signedBatchDiagonal_eq_signedBatchRoleDiagonal
        data hnormal B F rows


end Grassmann.Pseudorandom
