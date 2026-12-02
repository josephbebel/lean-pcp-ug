import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedCoefficientConstraint
import Grassmann.Pseudorandom.Eq30.FourthSource.HeadRecovery
import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# Equation-(29) residual translation

This file defines the physical source shear induced by the complete fourth frequency
(`translatedSource`, `paperRoleTranslatedSource`) and its K1/K2/K3 components, and shows that the
K4 part of the fourth-row residual creates no K3 translation, so the third coefficient in
equation (29) stays clean. It does not use the Psi, Delta, GammaBar or square-mass arguments.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The dual coordinate action is additive in its frequency assignment. -/
theorem MainTheorem.Eq30.dualFrequencyAction_add
    {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (map : (κ → F2) →ₗ[F2] (ι → F2))
    (first second : κ → V) :
    dualFrequencyAction map (first + second) =
      dualFrequencyAction map first + dualFrequencyAction map second := by
  funext i
  unfold dualFrequencyAction
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The physical four-source frequency represented by one retained fourth
static frequency and one eleven-block paper frequency. -/
def MainTheorem.Eq30.translatedSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : MainTheorem.Eq30.PaperSource data V :=
  Eq29.fullFourthResidualTranslation
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
    (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)
    (Eq29.PaperFrequency.kSourceFourOfProduct paper, static)

/-- Evaluation of the translated physical source as the complete
equation-(29) residual translation. -/
theorem MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.translatedSource data hnormal static paper =
      Eq29.fullFourthResidualTranslation
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count
        (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)
        (Eq29.PaperFrequency.kSourceFourOfProduct paper, static) := by
  rfl

/-- The fourth-row residual restricted to K4: the residual map applied to a K4 coefficient vector
extended by zero on the static coordinates of the fourth source. -/
noncomputable def MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Eq29.ClearedK4Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.delta1Count → F2) →ₗ[F2]
      (CleanKVariableIndex data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count → F2) :=
  (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup).comp
    (Sum.elimZeroRight :
      (Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
          data.source.finePartition → F2))

/-- Restricting the globally sheared fourth-row map to its K4 source gives the clean K4 action
plus the equation-(29) residual. -/
theorem MainTheorem.Eq30.fourthMapAfterThirdShear_comp_k4
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (data.source.fourthMapAfterThirdShear
        A hnormal data.hUsup).comp
        (Sum.elimZeroRight :
          (Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) →ₗ[F2]
            (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
              data.source.finePartition → F2)) =
      data.source.clearedFourthMap A +
        (data.source.fourthResidualAfterThirdShear
          A hnormal data.hUsup).comp
          (Sum.elimZeroRight :
            (Basis26.FourthRow.K4Index data.source.sharedA2
                data.source.finePartition → F2) →ₗ[F2]
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition → F2)) := by
  rw [data.source.fourthMapAfterThirdShear_eq_eq29Map
    A hnormal data.hUsup]
  apply LinearMap.ext
  intro fourth
  unfold Basis26.Source.fourthEq29Map
    Basis26.Source.fourthCleanSourceMap
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  congr 1

/-- Dual-frequency form of the restricted fourth-row equation-(29) map. -/
theorem MainTheorem.Eq30.dualFrequencyAction_fourthMapAfterThirdShear_comp_k4
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) :
    dualFrequencyAction
        ((data.source.fourthMapAfterThirdShear
            A hnormal data.hUsup).comp
          (Sum.elimZeroRight :
            (Basis26.FourthRow.K4Index data.source.sharedA2
                data.source.finePartition → F2) →ₗ[F2]
              (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
                data.source.finePartition → F2)))
        fourth =
      dualFrequencyAction (data.source.clearedFourthMap A) fourth +
        dualFrequencyAction
          ((data.source.fourthResidualAfterThirdShear
            A hnormal data.hUsup).comp
            (Sum.elimZeroRight :
              (Basis26.FourthRow.K4Index data.source.sharedA2
                  data.source.finePartition → F2) →ₗ[F2]
                (Basis26.FourthRow.CoefficientSplitIndex
                  data.source.sharedA2 data.source.finePartition → F2)))
          fourth := by
  rw [MainTheorem.Eq30.fourthMapAfterThirdShear_comp_k4 data hnormal]
  exact dualFrequencyAction_addMap _ _ fourth

/-- The equation-(29) source shear induced by the K4 fourth-row residual. -/
noncomputable def MainTheorem.Eq30.paperRoleTranslatedSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Eq29.ClearedSourceFour V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count :=
  Eq29.residualTranslation
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
    (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal)
    (Eq29.PaperFrequency.kSourceFourOfProduct paper)

/-- The K1 component of the shear absorbing the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.firstResidualSourceShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :=
  (LinearMap.fst F2 _ _).comp
    ((Eq29.firstThreeSection data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count).comp
        (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup))

/-- The K2 component of the shear absorbing the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.secondResidualSourceShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :=
  (LinearMap.fst F2 _ _).comp
    ((LinearMap.snd F2 _ _).comp
      ((Eq29.firstThreeSection data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count).comp
          (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)))

/-- The K3 component of the shear absorbing the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.thirdResidualSourceShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :=
  (LinearMap.snd F2 _ _).comp
    ((LinearMap.snd F2 _ _).comp
      ((Eq29.firstThreeSection data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count).comp
          (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)))

/-- The A4-to-Y correction vanishes away from its four Y-target blocks. -/
theorem MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : data.source.simultaneousLiveIndex → F2)
    (target : data.source.simultaneousLiveIndex) :
    data.source.a4YCorrection A hnormal data.hUsup x target = 0 := by
  unfold Basis26.Source.a4YCorrection
  simp only [LinearMap.comp_apply]
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro fourth _
  apply mul_eq_zero_of_right
  rfl

/-- A pure K4 frequency has no fourth-row sigma at any clean head pivot.
This is the clean K4 readout identity used in equation (29). -/
theorem MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (head : Basis26.FourthRow.HeadIndex data.source.sharedA2) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim fourth 0) (data.source.fourthHeadLivePivot head) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  change
    data.source.fourthSourceLiveMap A hnormal data.hUsup
          (Sum.elim fourth 0) (data.source.fourthHeadLivePivot head) -
        data.source.fourthCleanSourceMap A
          (Sum.elim fourth 0) (data.source.fourthHeadLivePivot head) = 0
  rw [data.source.fourthSourceLiveMap_apply_headLivePivot
    A hnormal data.hUsup]
  change fourth (Sum.inl head) -
    data.source.clearedFourthMap A fourth
      (data.source.fourthHeadLivePivot head) = 0
  rw [data.source.clearedFourthMap_eq_k4]
  rw [← dualFrequencyAction_eq_linearMap_apply]
  rw [dualFrequencyAction_eq29ClearedK4Map]
  rcases head with (((((a1 | a2) | a3) | a4) | y5) | y6) <;>
    simp [Basis26.Source.fourthHeadLivePivot,
      Basis26.FourthRow.headCleanPivot, eq29ClearedT4,
      eq29ClearedK4_W1, eq29ClearedK4_Y2, eq29ClearedK4_Z3,
      eq29ClearedK4_B4, eq29ClearedK4_P5, eq29ClearedK4_T6,
      cleanKVariableAssignmentEquiv, cleanKAYZAssignmentEquiv,
      cleanKAYZ_A1Index, cleanKAYZ_A2Index, cleanKAYZ_A3Index,
      cleanKAYZ_A4Index, cleanKAYZ_Y5Index, cleanKAYZ_Z5Index,
      cleanKAYZ_Y6Index]

/-- The K4 component creates no K3 residual after the third-row A4-to-Y shear, so the third
coefficient in equation (29) stays clean. -/
theorem MainTheorem.Eq30.thirdResidualSourceShift_k4_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2) :
    MainTheorem.Eq30.thirdResidualSourceShift data hnormal
        (Sum.elim fourth 0) = 0 := by
  funext source
  rcases source with (((a1 | a2) | a3) | a4) | tail
  · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a1))))
    change
      (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A1Index a1)) +
          (data.source.a4YCorrection A hnormal data.hUsup)
            ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (Sum.elim fourth 0))
            (Sum.inl (cleanKAYZ_A1Index a1)) = 0
    have hsigma :
        (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A1Index a1)) = 0 := by
      exact MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero
        data hnormal fourth head
    rw [hsigma, zero_add]
    apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range
  · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a2))))
    change
      (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A2Index a2)) +
          (data.source.a4YCorrection A hnormal data.hUsup)
            ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (Sum.elim fourth 0))
            (Sum.inl (cleanKAYZ_A2Index a2)) = 0
    have hsigma :
        (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A2Index a2)) = 0 := by
      simpa [head, Basis26.Source.fourthHeadLivePivot,
        Basis26.FourthRow.headCleanPivot] using
        MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero
          data hnormal fourth head
    rw [hsigma, zero_add]
    apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range
  · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inr a3)))
    change
      (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A3Index a3)) +
          (data.source.a4YCorrection A hnormal data.hUsup)
            ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (Sum.elim fourth 0))
            (Sum.inl (cleanKAYZ_A3Index a3)) = 0
    have hsigma :
        (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A3Index a3)) = 0 := by
      simpa [head, Basis26.Source.fourthHeadLivePivot,
        Basis26.FourthRow.headCleanPivot] using
        MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero
          data hnormal fourth head
    rw [hsigma, zero_add]
    apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range
  · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
      Sum.inl (Sum.inl (Sum.inr a4))
    change
      (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A4Index a4)) +
          (data.source.a4YCorrection A hnormal data.hUsup)
            ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (Sum.elim fourth 0))
            (Sum.inl (cleanKAYZ_A4Index a4)) = 0
    have hsigma :
        (data.source.fourthSigmaMap A hnormal data.hUsup)
            (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_A4Index a4)) = 0 := by
      simpa [head, Basis26.Source.fourthHeadLivePivot,
        Basis26.FourthRow.headCleanPivot] using
        MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero
          data hnormal fourth head
    rw [hsigma, zero_add]
    apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range
  · simp [MainTheorem.Eq30.thirdResidualSourceShift,
      Eq29.firstThreeSection,
      Basis26.Source.fourthResidualAfterThirdShear]

/-- The K3-component residual shear used by `paperRoleTranslatedSource` is
`thirdResidualSourceShift` restricted to the K4 source (zero static), so it vanishes as a linear
map.  This is the coefficient-level fact behind `paperRoleTranslatedSource_third_eq`. -/
theorem MainTheorem.Eq30.residualShift3_fourthK4ResidualAfterThirdShear_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Eq29.residualShift3 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal) = 0 := by
  apply LinearMap.ext
  intro fourth
  have hthird := MainTheorem.Eq30.thirdResidualSourceShift_k4_eq_zero
    data hnormal fourth
  unfold MainTheorem.Eq30.thirdResidualSourceShift at hthird
  unfold Eq29.residualShift3 Eq29.residualShiftTriple
    MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
  simp only [LinearMap.comp_apply]
  exact hthird

/-- The residual translation used by `paperRoleTranslatedSource` leaves the
K3 source unchanged: the K4 fourth-row residual carries no K3
content, so the sigma-clearing shear that translates K1 and K2 is trivial on
K3. -/
theorem MainTheorem.Eq30.paperRoleTranslatedSource_third_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper).2.2.1 =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 := by
  have heq := Eq29.residualTranslation_apply
    data.source.sharedA2.n1 data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
    (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal)
    (Eq29.PaperFrequency.kSourceFourOfProduct paper)
  unfold MainTheorem.Eq30.paperRoleTranslatedSource
  rw [heq, MainTheorem.Eq30.residualShift3_fourthK4ResidualAfterThirdShear_eq_zero]
  have hzero :
      dualFrequencyAction
          (0 : (Eq29.ClearedK4Index data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.delta1Count → F2) →ₗ[F2]
              (Eq29.ClearedK3Index data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count → F2))
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2 = 0 := by
    funext i
    simp [dualFrequencyAction]
  rw [hzero, add_zero]


/-- The K1 frequency shift induced by the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.firstResidualFrequencyShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V :=
  dualFrequencyAction
    (MainTheorem.Eq30.firstResidualSourceShift data hnormal)
    (Eq29.fullFourthFrequency
      (Eq29.PaperFrequency.kSourceFourOfProduct paper, static))

/-- The K2 frequency shift induced by the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.secondResidualFrequencyShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V :=
  dualFrequencyAction
    (MainTheorem.Eq30.secondResidualSourceShift data hnormal)
    (Eq29.fullFourthFrequency
      (Eq29.PaperFrequency.kSourceFourOfProduct paper, static))

/-- The K3 frequency shift induced by the complete fourth residual. -/
noncomputable def MainTheorem.Eq30.thirdResidualFrequencyShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V :=
  dualFrequencyAction
    (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
    (Eq29.fullFourthFrequency
      (Eq29.PaperFrequency.kSourceFourOfProduct paper, static))

/-- With zero retained static frequency, the K4 frequency does not translate the clean third
coefficient in equation (29). -/
theorem MainTheorem.Eq30.thirdResidualFrequencyShift_zero_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.thirdResidualFrequencyShift data hnormal 0 paper = 0 := by
  classical
  funext target
  unfold MainTheorem.Eq30.thirdResidualFrequencyShift dualFrequencyAction
  rw [Fintype.sum_sum_type]
  simp only [Eq29.fullFourthFrequency, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_eq_zero
  intro fourth _
  have hzero := congrFun
    (MainTheorem.Eq30.thirdResidualSourceShift_k4_eq_zero
      data hnormal (Pi.single fourth 1)) target
  rw [show
      Pi.single (Sum.inl fourth) (1 : F2) =
        Sum.elim (Pi.single fourth 1) 0 by
      funext source
      rcases source with source | source
      · by_cases h : source = fourth
        · subst source
          simp
        · simp [Pi.single, h]
      · simp [Pi.single]]
  rw [hzero]
  exact zero_smul _ _

/-- At fixed retained static frequency, the K3 residual translation is
independent of all eleven equation-(29) roles.  Its apparent dependence on
the paper block factors through K4, whose K3 residual is zero. -/
theorem MainTheorem.Eq30.thirdResidualFrequencyShift_paper_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper paper' : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.thirdResidualFrequencyShift
        data hnormal static paper =
      MainTheorem.Eq30.thirdResidualFrequencyShift
        data hnormal static paper' := by
  classical
  funext target
  unfold MainTheorem.Eq30.thirdResidualFrequencyShift dualFrequencyAction
  rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type]
  have hcoefficient
      (fourth : Basis26.FourthRow.K4Index
        data.source.sharedA2 data.source.finePartition) :
      (MainTheorem.Eq30.thirdResidualSourceShift data hnormal)
          (Pi.single (Sum.inl fourth) 1) target = 0 := by
    have hzero := congrFun
      (MainTheorem.Eq30.thirdResidualSourceShift_k4_eq_zero
        data hnormal (Pi.single fourth 1)) target
    rw [show
        Pi.single (Sum.inl fourth) (1 : F2) =
          Sum.elim (Pi.single fourth 1) 0 by
        funext source
        rcases source with source | source
        · by_cases h : source = fourth
          · subst source
            simp
          · simp [Pi.single, h]
        · simp [Pi.single]]
    exact hzero
  simp_rw [hcoefficient, zero_smul, Finset.sum_const_zero, zero_add]
  simp [Eq29.fullFourthFrequency]

/-- The complete fourth frequency is the sum of its K4 and retained-static
parts before either residual projection is applied. -/
theorem MainTheorem.Eq30.fullFourthFrequency_eq_k4_add_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    Eq29.fullFourthFrequency
        (Eq29.PaperFrequency.kSourceFourOfProduct paper, static) =
      Sum.elim (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2
          (0 : Basis26.FourthRow.StaticIndex
            data.source.sharedA2 data.source.finePartition → V) +
        Sum.elim
          (0 : Eq29.ClearedK4Index data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.delta1Count → V)
          static := by
  classical
  funext source
  cases source <;> simp [Eq29.fullFourthFrequency]

/-- The complete fourth frequency is unchanged by the residual translation. -/
theorem MainTheorem.Eq30.translatedSource_completeFourthFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    data.source.completeFourthFrequency
        (MainTheorem.Eq30.translatedSource data hnormal static paper) =
      Eq29.fullFourthFrequency
        (Eq29.PaperFrequency.kSourceFourOfProduct paper, static) := by
  classical
  rfl

/-- The translated K1 source is its clean source plus the complete fourth
residual projection. -/
theorem MainTheorem.Eq30.translatedSource_first
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal static paper).1.1 =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 +
        MainTheorem.Eq30.firstResidualFrequencyShift
          data hnormal static paper := by
  rw [MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation]
  rw [Eq29.fullFourthResidualTranslation_apply]
  rfl

/-- The translated K2 source is its clean source plus the complete fourth
residual projection. -/
theorem MainTheorem.Eq30.translatedSource_second
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal static paper).1.2.1 =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.1 +
        MainTheorem.Eq30.secondResidualFrequencyShift
          data hnormal static paper := by
  rw [MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation]
  rw [Eq29.fullFourthResidualTranslation_apply]
  rfl

/-- The translated K3 source is its clean source plus the complete fourth
residual projection. -/
theorem MainTheorem.Eq30.translatedSource_third
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.translatedSource data hnormal static paper).1.2.2.1 =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 +
        MainTheorem.Eq30.thirdResidualFrequencyShift
          data hnormal static paper := by
  rw [MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation]
  rw [Eq29.fullFourthResidualTranslation_apply]
  rfl

end Grassmann.Pseudorandom
