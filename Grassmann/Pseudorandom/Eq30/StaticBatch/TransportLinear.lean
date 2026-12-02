import Grassmann.Pseudorandom.Eq30.StaticBatch.IndexTransport
import Grassmann.Pseudorandom.Eq30.StaticBatch.Linear

/-!
# Additivity of the static coordinate transport

The transport `semanticStaticAssignmentEquivFinal` from the static coordinates before Step 3 of
§5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), to the final static coordinates, and the batch join
`finalStaticAssignmentOfBatches`, are defined as plain `Equiv`s. Each of their layers is
`F₂`-linear: apart from regroupings of products and sums, the only layer is the joint pure-left
basis change (the Step-3 change of basis on the `u` variables, acting on the `Gamma` and
`GammaBar` blocks `u_Γ`, `u_{Γ̄}` together), which is the tuple action of an `F₂`-linear
coordinate equivalence.

This file proves that these transports are additive, as needed for the linearity of
`m1FinalPrivateSelectedReadoutLinear`. It also provides `linearMapOfAddF2`, which turns an
additive map between `F₂`-modules into a linear map.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- An additive map between `F₂`-modules, as an `F₂`-linear map. Since `F2 = ZMod 2` has only the
scalars `0` and `1`, homogeneity follows from additivity. -/
def linearMapOfAddF2 {M N : Type*} [AddCommGroup M] [Module F2 M]
    [AddCommGroup N] [Module F2 N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) : M →ₗ[F2] N where
  toFun := f
  map_add' := hadd
  map_smul' c x := by
    have hzero : f 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      have h3 : (0 : N) + f 0 = f 0 + f 0 := by rw [zero_add]; exact h
      exact (add_right_cancel h3).symm
    fin_cases c
    · show f ((0 : F2) • x) = (0 : F2) • f x
      rw [zero_smul, zero_smul, hzero]
    · show f ((1 : F2) • x) = (1 : F2) • f x
      rw [one_smul, one_smul]

@[simp] theorem linearMapOfAddF2_apply {M N : Type*} [AddCommGroup M]
    [Module F2 M] [AddCommGroup N] [Module F2 N]
    (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) (x : M) :
    linearMapOfAddF2 f hadd x = f x := rfl

/-- The joint pure-left assignment change is the tuple action of the `F₂`-linear coordinate
equivalence `finalToSemanticPureLeftCoordinateEquiv`. -/
theorem Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal_apply_eq_linear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x : (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
      Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → V) :
    data.semanticPureLeftAssignmentEquivFinal V x =
      tupleLinearMapActionLinear
        data.finalToSemanticPureLeftCoordinateEquiv.toLinearMap x :=
  rfl

/-- The joint pure-left assignment change is additive. -/
theorem Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
      Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → V) :
    data.semanticPureLeftAssignmentEquivFinal V (x + y) =
      data.semanticPureLeftAssignmentEquivFinal V x +
        data.semanticPureLeftAssignmentEquivFinal V y := by
  rw [data.semanticPureLeftAssignmentEquivFinal_apply_eq_linear V,
    data.semanticPureLeftAssignmentEquivFinal_apply_eq_linear V,
    data.semanticPureLeftAssignmentEquivFinal_apply_eq_linear V,
    map_add]

/-- The joint pure-left assignment change is `F₂`-homogeneous. -/
theorem Basis26.NormalForm.semanticPureLeftAssignmentEquivFinal_smul
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V] (c : F2)
    (x : (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
      Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) → V) :
    data.semanticPureLeftAssignmentEquivFinal V (c • x) =
      c • data.semanticPureLeftAssignmentEquivFinal V x := by
  rw [data.semanticPureLeftAssignmentEquivFinal_apply_eq_linear V,
    data.semanticPureLeftAssignmentEquivFinal_apply_eq_linear V,
    map_smul]

/-- Splitting a `Sum`-indexed assignment into its two blocks is additive. -/
theorem sumArrowEquivProdArrow_add {α β : Type*} {V : Type v} [AddCommGroup V]
    (x y : (α ⊕ β) → V) :
    Equiv.sumArrowEquivProdArrow α β V (x + y) =
      Equiv.sumArrowEquivProdArrow α β V x +
        Equiv.sumArrowEquivProdArrow α β V y :=
  rfl

/-- Joining two blocks into a `Sum`-indexed assignment is additive. -/
theorem sumArrowEquivProdArrow_symm_add {α β : Type*} {V : Type v}
    [AddCommGroup V] (x y : (α → V) × (β → V)) :
    (Equiv.sumArrowEquivProdArrow α β V).symm (x + y) =
      (Equiv.sumArrowEquivProdArrow α β V).symm x +
        (Equiv.sumArrowEquivProdArrow α β V).symm y := by
  funext i
  rcases i with i | i <;> rfl

/-- The joint pure-left change, in its form on pairs of `Gamma` and `GammaBar` assignments, is
additive. -/
theorem Basis26.NormalForm.semanticPureLeftPairEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) → V) ×
      (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) → V)) :
    data.semanticPureLeftPairEquivFinal V (x + y) =
      data.semanticPureLeftPairEquivFinal V x +
        data.semanticPureLeftPairEquivFinal V y := by
  unfold Basis26.NormalForm.semanticPureLeftPairEquivFinal
  simp only [Equiv.trans_apply]
  rw [sumArrowEquivProdArrow_symm_add,
    data.semanticPureLeftAssignmentEquivFinal_add V,
    sumArrowEquivProdArrow_add]

/-- The Gamma/GammaBar separation regrouping is additive. -/
theorem cleanKStaticOuterGammaBarSeparateEquiv_add
    (g rRows vDim omega1 omega2 gamma gammaBar w : ℕ) {V : Type v}
    [AddCommGroup V]
    (x y : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w ×
      (Fin gammaBar → V)) :
    cleanKStaticOuterGammaBarSeparateEquiv
        g rRows vDim omega1 omega2 gamma gammaBar w V (x + y) =
      cleanKStaticOuterGammaBarSeparateEquiv
          g rRows vDim omega1 omega2 gamma gammaBar w V x +
        cleanKStaticOuterGammaBarSeparateEquiv
          g rRows vDim omega1 omega2 gamma gammaBar w V y :=
  rfl

/-- The inverse of the Gamma/GammaBar separation regrouping is additive. -/
theorem cleanKStaticOuterGammaBarSeparateEquiv_symm_add
    (g rRows vDim omega1 omega2 gamma gammaBar w : ℕ) {V : Type v}
    [AddCommGroup V]
    (x y : CleanKStaticNonGammaOuterAssignment V g rRows vDim omega1 omega2 w ×
      ((Fin gamma → V) × (Fin gammaBar → V))) :
    (cleanKStaticOuterGammaBarSeparateEquiv
        g rRows vDim omega1 omega2 gamma gammaBar w V).symm (x + y) =
      (cleanKStaticOuterGammaBarSeparateEquiv
          g rRows vDim omega1 omega2 gamma gammaBar w V).symm x +
        (cleanKStaticOuterGammaBarSeparateEquiv
          g rRows vDim omega1 omega2 gamma gammaBar w V).symm y := by
  obtain ⟨⟨⟨⟨xbase, xw⟩, xoP⟩, xoQ⟩, xgamma, xgammaBar⟩ := x
  obtain ⟨⟨⟨⟨ybase, yw⟩, yoP⟩, yoQ⟩, ygamma, ygammaBar⟩ := y
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  funext i
  rcases i with (i | i) | i <;> rfl

/-- The pure-left change applied to the second component only is additive. -/
theorem Basis26.NormalForm.prodMap_id_semanticPureLeftPairEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    {W : Type*} [AddCommGroup W]
    (a b : W ×
      ((Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) → V) ×
        (Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis) →
          V))) :
    Prod.map id (⇑(data.semanticPureLeftPairEquivFinal V)) (a + b) =
      Prod.map id (⇑(data.semanticPureLeftPairEquivFinal V)) a +
        Prod.map id (⇑(data.semanticPureLeftPairEquivFinal V)) b := by
  refine Prod.ext rfl ?_
  exact data.semanticPureLeftPairEquivFinal_add V a.2 b.2

/-- The joint outer/GammaBar transport `semanticOuterGammaBarEquivFinal` is additive: each of its
layers is a `Prod`/`Sum` regrouping or the pure-left basis change. -/
theorem Basis26.NormalForm.semanticOuterGammaBarEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : MainTheorem.Eq30.StaticOuter data V ×
      MainTheorem.Eq30.StaticGammaBar data V) :
    data.semanticOuterGammaBarEquivFinal V (x + y) =
      data.semanticOuterGammaBarEquivFinal V x +
        data.semanticOuterGammaBarEquivFinal V y := by
  unfold Basis26.NormalForm.semanticOuterGammaBarEquivFinal
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [cleanKStaticOuterGammaBarSeparateEquiv_add,
    data.prodMap_id_semanticPureLeftPairEquivFinal_add V]
  exact cleanKStaticOuterGammaBarSeparateEquiv_symm_add _ _ _ _ _ _ _ _ _ _

/-- The batch-assignment regrouping is additive, via the linear equivalence
`cleanKStaticBatchLinearEquiv`, which has the same underlying map. -/
theorem cleanKStaticBatchAssignmentEquiv_add
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x y : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) :
    cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V (x + y) =
      cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V x +
        cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V y := by
  rw [← cleanKStaticBatchLinearEquiv_apply, ← cleanKStaticBatchLinearEquiv_apply,
    ← cleanKStaticBatchLinearEquiv_apply, map_add]

/-- The batch transport `semanticStaticBatchEquivFinal` is additive: it acts on the joint
outer/GammaBar batch and is the identity on the other three batches. -/
theorem Basis26.NormalForm.semanticStaticBatchEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : CleanKStaticBatchAssignment V
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount) :
    data.semanticStaticBatchEquivFinal V (x + y) =
      data.semanticStaticBatchEquivFinal V x +
        data.semanticStaticBatchEquivFinal V y := by
  unfold Basis26.NormalForm.semanticStaticBatchEquivFinal
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  exact data.semanticOuterGammaBarEquivFinal_add V x.1.1.1 y.1.1.1

/-- The static assignment transport `semanticStaticAssignmentEquivFinal` is additive. -/
theorem Basis26.NormalForm.semanticStaticAssignmentEquivFinal_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : HVertex (data.source.simultaneousStaticIndex A) V) :
    data.semanticStaticAssignmentEquivFinal V (x + y) =
      data.semanticStaticAssignmentEquivFinal V x +
        data.semanticStaticAssignmentEquivFinal V y := by
  unfold Basis26.NormalForm.semanticStaticAssignmentEquivFinal
  simp only [Equiv.trans_apply]
  rw [cleanKStaticBatchAssignmentEquiv_add,
    data.semanticStaticBatchEquivFinal_add V,
    cleanKStaticBatchAssignmentEquiv_symm_add]

/-- The inverse of `semanticStaticAssignmentEquivFinal` is additive, as the inverse of an additive
bijection. -/
theorem Basis26.NormalForm.semanticStaticAssignmentEquivFinal_symm_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (x y : HVertex (MainTheorem.Eq30.FinalStaticIndex data) V) :
    (data.semanticStaticAssignmentEquivFinal V).symm (x + y) =
      (data.semanticStaticAssignmentEquivFinal V).symm x +
        (data.semanticStaticAssignmentEquivFinal V).symm y := by
  apply (data.semanticStaticAssignmentEquivFinal V).injective
  rw [Equiv.apply_symm_apply, data.semanticStaticAssignmentEquivFinal_add V,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The final batch join is additive in all five batches. -/
theorem MainTheorem.Eq30.finalStaticAssignmentOfBatches_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues psiValues' : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaP' deltaQ deltaQ' : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outer + outer')
        (gammaBarValues + gammaBarValues') (psiValues + psiValues')
        (deltaP + deltaP') (deltaQ + deltaQ') =
      MainTheorem.Eq30.finalStaticAssignmentOfBatches data V outer
          gammaBarValues psiValues deltaP deltaQ +
        MainTheorem.Eq30.finalStaticAssignmentOfBatches data V outer'
          gammaBarValues' psiValues' deltaP' deltaQ' := by
  unfold MainTheorem.Eq30.finalStaticAssignmentOfBatches
  exact cleanKStaticBatchAssignmentEquiv_symm_add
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
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
    ((((outer, gammaBarValues), psiValues), deltaP), deltaQ)
    ((((outer', gammaBarValues'), psiValues'), deltaP'), deltaQ')

/-- `semanticStaticOfFinalBatches`, which reads a final-coordinate batch as a static assignment
in the coordinates before Step 3, is additive in all five batches. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_add
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommGroup V] [Module F2 V]
    (outer outer' : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues psiValues' : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaP' deltaQ deltaQ' : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V (outer + outer')
        (gammaBarValues + gammaBarValues') (psiValues + psiValues')
        (deltaP + deltaP') (deltaQ + deltaQ') =
      MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
          gammaBarValues psiValues deltaP deltaQ +
        MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer'
          gammaBarValues' psiValues' deltaP' deltaQ' := by
  unfold MainTheorem.Eq30.semanticStaticOfFinalBatches
  rw [MainTheorem.Eq30.finalStaticAssignmentOfBatches_add,
    data.semanticStaticAssignmentEquivFinal_symm_add V]

end Grassmann.Pseudorandom
