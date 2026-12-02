import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport
import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic

/-!
# Semantic-to-final static coordinate transport

In §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), the `u` (pure-left) variables split as `Γ ∪ Γ̄`: `Γ` indexes the `u` pivots of
the family `A₁₂` and `Γ̄` (GammaBar) the remaining `u` variables. Step 3 moves a subset
`Γ̄₀ ⊆ Γ̄` into `Γ` by a change of basis on the `u` variables, merging part of `A₁₁` into `A₁₂`.
So the pre-Step-3 ("semantic") Gamma/GammaBar split and the final equation-(26) Gamma/GammaBar
split are not blockwise equal: Step 3 enlarges Gamma and shrinks GammaBar. For the static batches
of equation (30), this file performs the joint pure-left basis change on the pair and leaves every
other static batch unchanged. Only after that linear change is the final geometric index set
reindexed, count by count, to the numeric form-(18) index set.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- With one shared Gamma and two independent GammaBar copies, the pre-Step-3 count exceeds the
corresponding final count by the number of absorbed coordinates `|Γ̄₀|` (the `A₁₁` rows that Step 3
merges into `A₁₂`). Hence the Step-3 basis change has to be applied before GammaBar is duplicated
by Cauchy–Schwarz. -/
theorem Basis26.NormalForm.semanticSharedGammaTwoGammaBar_count
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    FinePartition.FourthRowRank.fourthGamma A data.hPairDis +
          FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis +
        FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis =
      FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition +
          FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition +
        FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition +
      FinePartition.A11.ResidualGraph.absorbedCount
        A data.source.finePartition := by
  have hold :=
    FinePartition.FourthRowRank.fourthGamma_add_fourthGammaBar
      A data.hPairDis
  have hfinal :=
    FinePartition.A11.FinalPureLeftBasis.finalGamma_add_finalGammaBar
      A data.source.finePartition
  unfold FinePartition.A11.FinalPureLeftBasis.finalGammaCount at hfinal ⊢
  omega

/-- Coefficient change from the final numeric Gamma/GammaBar coordinates to the pre-Step-3
semantic Gamma/GammaBar coordinates.  The semantic split is a relabeling of the original pure-left
axes; the final split uses the final pure-left basis. -/
noncomputable def Basis26.NormalForm.finalToSemanticPureLeftCoordinateEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    ((Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)) → F2) ≃ₗ[F2]
      ((Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2 _).symm.trans
    ((FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
      A data.source.finePartition).symm.trans
      ((Finsupp.domLCongr
        (FinePartition.FourthRowRank.fourthGammaSplitEquiv
          A data.hPairDis)).trans
        (Finsupp.linearEquivFunOnFinite F2 F2 _)))

/-- Assignment action of the joint pure-left basis change. -/
noncomputable def Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    ((Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → V) ≃
      ((Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)) → V) :=
  tupleLinEquivActionEquiv data.finalToSemanticPureLeftCoordinateEquiv

/-- The same joint assignment change, with the two blocks exposed as a
product on both sides. -/
noncomputable def Basis26.NormalForm.semanticPureLeftPairEquivFinal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    ((Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) → V) ×
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V)) ≃
      ((Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition) → V) ×
        (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition) → V)) :=
  (Equiv.sumArrowEquivProdArrow _ _ V).symm.trans
    ((data.semanticPureLeftAssignmentEquivFinal V).trans
      (Equiv.sumArrowEquivProdArrow _ _ V))

/-- A static outer assignment with its Gamma block removed: the base and `w` values together with
the two `Omega` assignments. -/
abbrev CleanKStaticNonGammaOuterAssignment
    (V : Type v) (g rRows vDim omega1 omega2 w : ℕ) :=
  Prod
    (Prod
      (Prod (((Fin g ⊕ Fin rRows) ⊕ Fin vDim) → V) (Fin w → V))
      (CleanKStaticOmegaAssignment V omega1 omega2))
    (CleanKStaticOmegaAssignment V omega1 omega2)
/-- Separate the Gamma assignment from the other coordinates of a static outer assignment, and
pair it with the `GammaBar` assignment.  This is a coordinate permutation only. -/

def cleanKStaticOuterGammaBarSeparateEquiv
    (g rRows vDim omega1 omega2 gamma gammaBar w : ℕ) (V : Type v) :
    (CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w ×
        (Fin gammaBar → V)) ≃
      CleanKStaticNonGammaOuterAssignment V g rRows vDim omega1 omega2 w ×
        ((Fin gamma → V) × (Fin gammaBar → V)) := by
  let Base := (Fin g ⊕ Fin rRows) ⊕ Fin vDim
  let core : CleanKStaticCoreAssignment V g rRows vDim gamma w ≃
      (((Base → V) × (Fin gamma → V)) × (Fin w → V)) :=
    (Equiv.sumArrowEquivProdArrow (Base ⊕ Fin gamma) (Fin w) V).trans
      (Equiv.prodCongr
        (Equiv.sumArrowEquivProdArrow Base (Fin gamma) V) (Equiv.refl _))
  exact {
    toFun := fun values =>
      (((((core values.1.1.1).1.1, (core values.1.1.1).2),
          values.1.1.2), values.1.2),
        ((core values.1.1.1).1.2, values.2))
    invFun := fun values =>
      (((core.symm ((values.1.1.1.1, values.2.1), values.1.1.1.2),
          values.1.1.2), values.1.2), values.2.2)
    left_inv := by
      rintro ⟨⟨⟨staticCore, omegaP⟩, omegaQ⟩, gammaBarValues⟩
      simp
    right_inv := by
      rintro ⟨⟨⟨⟨base, wValues⟩, omegaP⟩, omegaQ⟩,
        gammaValues, gammaBarValues⟩
      simp }

/-- Joint transport of `(outer, GammaBar)` from the pre-Step-3 semantic split to the final split.
All non-pure-left outer coordinates are definitionally fixed. -/
noncomputable def Basis26.NormalForm.semanticOuterGammaBarEquivFinal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    (MainTheorem.Eq30.StaticOuter data V ×
        MainTheorem.Eq30.StaticGammaBar data V) ≃
      (MainTheorem.Eq30.FinalStaticOuter data V ×
        MainTheorem.Eq30.FinalStaticGammaBar data V) :=
  (cleanKStaticOuterGammaBarSeparateEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) V).trans
    ((Equiv.prodCongr (Equiv.refl _)
      (data.semanticPureLeftPairEquivFinal V)).trans
        (cleanKStaticOuterGammaBarSeparateEquiv
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.omega1Count data.source.omega2Count
          (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition)
          (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)
          (NormalForm.BlockCounts.pureRightCount A) V).symm)

/-- The complete semantic batch, in paper order, is equivalent to the complete post-Step-3 batch.
Gamma and GammaBar move jointly; Psi and both Delta batches are kept unchanged. -/
noncomputable def Basis26.NormalForm.semanticStaticBatchEquivFinal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    CleanKStaticBatchAssignment V
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount ≃
      CleanKStaticBatchAssignment V
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition)
        (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount :=
  Equiv.prodCongr
    (Equiv.prodCongr
      (Equiv.prodCongr (data.semanticOuterGammaBarEquivFinal V) (Equiv.refl _))
      (Equiv.refl _))
    (Equiv.refl _)

/-- Assignment equivalence from the pre-Step-3 semantic static coordinates to the final geometric
static coordinates. -/
noncomputable def Basis26.NormalForm.semanticStaticAssignmentEquivFinal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    HVertex (data.source.simultaneousStaticIndex A) V ≃
      HVertex (MainTheorem.Eq30.FinalStaticIndex data) V :=
  (cleanKStaticBatchAssignmentEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V).trans
    ((data.semanticStaticBatchEquivFinal V).trans
      (cleanKStaticBatchAssignmentEquiv
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition)
        (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)
        (NormalForm.BlockCounts.pureRightCount A)
        data.source.a7KernelCount V).symm)

/-- Interpret one complete final-coordinate batch as the corresponding
semantic static assignment.  The inverse acts jointly on Gamma and GammaBar;
it is not a blockwise cast. -/
noncomputable def MainTheorem.Eq30.semanticStaticOfFinalBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  (data.semanticStaticAssignmentEquivFinal V).symm
    (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V outer
      gammaBarValues psiValues deltaP deltaQ)

/-- Step-3 transport of one complete semantic static average to the final batches of the paper.
The joint Gamma/GammaBar basis change is applied before any batch is duplicated by
Cauchy–Schwarz. -/
theorem MainTheorem.Eq30.avg_semanticStatic_eq_finalBatchAverages
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (weight : HVertex (data.source.simultaneousStaticIndex A) V → ℝ) :
    Probability.avg weight =
      Probability.avg (fun outer : MainTheorem.Eq30.FinalStaticOuter data V =>
        Probability.avg (fun gammaBarValues :
            MainTheorem.Eq30.FinalStaticGammaBar data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.FinalStaticDelta data V =>
              Probability.avg (fun deltaQ :
                  MainTheorem.Eq30.FinalStaticDelta data V =>
                weight (MainTheorem.Eq30.semanticStaticOfFinalBatches data V
                  outer gammaBarValues psiValues deltaP deltaQ)))))) := by
  let finalWeight : HVertex (MainTheorem.Eq30.FinalStaticIndex data) V → ℝ :=
    fun final => weight ((data.semanticStaticAssignmentEquivFinal V).symm final)
  calc
    Probability.avg weight = Probability.avg finalWeight := by
      simpa [finalWeight] using
        avg_comp_equiv (data.semanticStaticAssignmentEquivFinal V) finalWeight
    _ = _ := by
      simpa [finalWeight, MainTheorem.Eq30.semanticStaticOfFinalBatches,
        MainTheorem.Eq30.finalStaticAssignmentOfBatches] using
        (avg_cleanKStatic_eq_batch_averages
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition)
          (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)
          (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
          finalWeight)

/-- The final geometric static index set equals the numeric form-(18) index set at the
normal-form counts. -/
theorem Basis26.NormalForm.finalStaticIndex_eq_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    MainTheorem.Eq30.FinalStaticIndex data = termOneD1StaticIndex data := by
  unfold MainTheorem.Eq30.FinalStaticIndex termOneD1StaticIndex
  rw [← data.countsMatch.g_eq, ← data.countsMatch.rRows_eq,
    ← data.countsMatch.v_eq, ← data.countsMatch.deltaTail_eq,
    ← data.countsMatch.omega1_eq, ← data.countsMatch.omega2_eq,
    ← data.countsMatch.gamma_eq, ← data.countsMatch.gammaBar_eq,
    ← data.countsMatch.w_eq, ← data.countsMatch.psi7b_eq]

/-- Blockwise reindexing of the final geometric static index set to the form-(18) index set, used
after the final basis change. -/
def Basis26.NormalForm.finalStaticIndexEquivForm18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    MainTheorem.Eq30.FinalStaticIndex data ≃ termOneD1StaticIndex data := by
  let twiceEquiv (sourceCount normalCount : ℕ)
      (h : sourceCount = normalCount) :
      TwiceIndex sourceCount ≃ TwiceIndex normalCount :=
    Equiv.sumCongr (finCongr h) (finCongr h)
  let eGR :=
    Equiv.sumCongr
      (finCongr data.countsMatch.g_eq.symm)
      (finCongr data.countsMatch.rRows_eq.symm)
  let eV :=
    Equiv.sumCongr eGR (finCongr data.countsMatch.v_eq.symm)
  let eDelta :=
    Equiv.sumCongr eV
      (twiceEquiv _ _ data.countsMatch.deltaTail_eq.symm)
  let eOmega1 :=
    Equiv.sumCongr eDelta
      (twiceEquiv _ _ data.countsMatch.omega1_eq.symm)
  let eOmega2 :=
    Equiv.sumCongr eOmega1
      (twiceEquiv _ _ data.countsMatch.omega2_eq.symm)
  let eGamma :=
    Equiv.sumCongr eOmega2
      (finCongr data.countsMatch.gamma_eq.symm)
  let eGammaBar :=
    Equiv.sumCongr eGamma
      (finCongr data.countsMatch.gammaBar_eq.symm)
  let eW :=
    Equiv.sumCongr eGammaBar
      (finCongr data.countsMatch.w_eq.symm)
  exact Equiv.sumCongr eW
    (finCongr data.countsMatch.psi7b_eq.symm)

/-- Complete semantic-to-form-(18) assignment transport: first perform the
joint final Gamma/GammaBar basis change, then relabel the unchanged counts. -/
noncomputable def Basis26.NormalForm.semanticStaticAssignmentEquivForm18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V] :
    HVertex (data.source.simultaneousStaticIndex A) V ≃
      HVertex (termOneD1StaticIndex data) V :=
  (data.semanticStaticAssignmentEquivFinal V).trans
    (Equiv.arrowCongr data.finalStaticIndexEquivForm18 (Equiv.refl V))

end Grassmann.Pseudorandom
