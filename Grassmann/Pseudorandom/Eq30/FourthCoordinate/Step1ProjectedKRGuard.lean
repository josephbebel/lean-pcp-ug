import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1JointRDiagonalAggregate

/-!
# The complete Step-1 projected K/R frequency gate

This leaf identifies the common-R guard produced by the Step-1 partial-Fourier
diagonal with equality of the complete transformed `Live ⊕ R` row frequency
and the genuine fourth-row frequency.  The equality is proved while all paper
roles and fourth-static frequencies remain available to the aggregate caller.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

local instance step1ProjectedKRGuardDecidableEq
    {K R : Type*} [DecidableEq K] [DecidableEq R] :
    DecidableEq (K ⊕ R) :=
  instDecidableEqSum

/-- The dual of a joint `K ⊕ R` projection splits into its mapped K
frequency and its unchanged R frequency. -/
theorem dual_jointProjectedMap_sumElim
    {K L R V : Type*}
    [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    [Fintype L] [DecidableEq L]
    [AddCommGroup V] [Module F2 V]
    (map : (K → F2) →ₗ[F2] (L → F2))
    (k : K → V) (r : R → V) :
    dualFrequencyAction
        ((sumInlCoordinateMap L R).comp
              (map.comp (LinearMap.funLeft F2 F2 Sum.inl)) +
          (sumInrCoordinateMap L R).comp
            (LinearMap.funLeft F2 F2 Sum.inr))
        (Sum.elim k r) =
      Sum.elim (dualFrequencyAction map k) r := by
  classical
  rw [dualFrequencyAction_addMap]
  rw [← dualFrequencyAction_comp, ← dualFrequencyAction_comp]
  have hleft :
      dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
          (Sum.elim k r) = k := by
    funext i
    rw [dualFrequencyAction_funLeft_apply]
    rfl
  have hright :
      dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inr)
          (Sum.elim k r) = r := by
    funext i
    rw [dualFrequencyAction_funLeft_apply]
    rfl
  rw [hleft]
  rw [← dualFrequencyAction_comp]
  rw [hright]
  rw [dualFrequencyAction_sumInlCoordinateMap,
    dualFrequencyAction_sumInrCoordinateMap]
  funext coordinate
  rcases coordinate with live | row <;> simp

/-- The dual of two maps placed in disjoint output summands is the
corresponding `Sum.elim` frequency. -/
theorem dual_splitProjectedMap
    {K L R V : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [AddCommGroup V] [Module F2 V]
    (left : (K → F2) →ₗ[F2] (L → F2))
    (right : (K → F2) →ₗ[F2] (R → F2))
    (target : K → V) :
    dualFrequencyAction
        ((sumInlCoordinateMap L R).comp left +
          (sumInrCoordinateMap L R).comp right) target =
      Sum.elim (dualFrequencyAction left target)
        (dualFrequencyAction right target) := by
  classical
  rw [dualFrequencyAction_addMap]
  rw [← dualFrequencyAction_comp, ← dualFrequencyAction_comp]
  rw [dualFrequencyAction_sumInlCoordinateMap,
    dualFrequencyAction_sumInrCoordinateMap]
  funext coordinate
  rcases coordinate with live | row <;> simp

/-- The transformed complete fourth frequency on the simultaneous live block
and the retained common-R block. -/
noncomputable def fourthLiveRProjectedMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → F2) →ₗ[F2]
      (data.source.simultaneousLiveIndex ⊕ data.RRowsIndex → F2) :=
  (sumInlCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (data.source.fourthMapAfterThirdShear A hnormal data.hUsup) +
    (sumInrCoordinateMap data.source.simultaneousLiveIndex data.RRowsIndex).comp
      (fourthKernelFixedRRowsSourceMap data hnormal)

/-- The dual action of the sum of three composites, followed by one common linear map. -/
theorem dualFrequencyAction_comp_three
    {J I I₁ I₂ I₃ K V : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype I₃] [DecidableEq I₃] [AddCommMonoid V] [Module F2 V]
    (s : (I → F2) →ₗ[F2] (K → F2))
    (f₁ : (I₁ → F2) →ₗ[F2] (I → F2)) (g₁ : (J → F2) →ₗ[F2] (I₁ → F2))
    (f₂ : (I₂ → F2) →ₗ[F2] (I → F2)) (g₂ : (J → F2) →ₗ[F2] (I₂ → F2))
    (f₃ : (I₃ → F2) →ₗ[F2] (I → F2)) (g₃ : (J → F2) →ₗ[F2] (I₃ → F2))
    (t : J → V) :
    dualFrequencyAction s
        (dualFrequencyAction f₁ (dualFrequencyAction g₁ t) +
          dualFrequencyAction f₂ (dualFrequencyAction g₂ t) +
          dualFrequencyAction f₃ (dualFrequencyAction g₃ t)) =
      dualFrequencyAction
        ((s.comp f₁).comp g₁ + (s.comp f₂).comp g₂ + (s.comp f₃).comp g₃) t := by
  rw [dualFrequencyAction_comp f₁ g₁, dualFrequencyAction_comp f₂ g₂,
    dualFrequencyAction_comp f₃ g₃, ← dualFrequencyAction_addMap,
    ← dualFrequencyAction_addMap, dualFrequencyAction_comp,
    LinearMap.comp_add, LinearMap.comp_add]
  rfl

/-- After the A4-to-Y shear, the three translated-source residual frequencies
combine to the complete fourth residual frequency. -/
theorem dual_sheared_firstThree_residual_eq_fourthResidual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    dualFrequencyAction
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap
        (dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (dualFrequencyAction (firstResidualSourceShift data hnormal)
                target) +
            dualFrequencyAction (Basis26.SecondRow.k2Map data)
              (dualFrequencyAction (secondResidualSourceShift data hnormal)
                target) +
          dualFrequencyAction (Basis26.ThirdRow.k3Map data)
            (dualFrequencyAction (thirdResidualSourceShift data hnormal)
              target)) =
      dualFrequencyAction
        (data.source.fourthResidualAfterThirdShear
          A hnormal data.hUsup) target := by
  refine (dualFrequencyAction_comp_three (data.source.a4YShear A hnormal data.hUsup).toLinearMap
    (Basis26.FirstRow.k1Map data) (firstResidualSourceShift data hnormal)
    (Basis26.SecondRow.k2Map data) (secondResidualSourceShift data hnormal)
    (Basis26.ThirdRow.k3Map data) (thirdResidualSourceShift data hnormal) target).trans ?_
  exact congrArg (fun f => dualFrequencyAction f target)
    (sheared_firstThree_factor_fourthResidual data hnormal)

/-- The transformed live frequencies of the three genuine translated paper
sources sum to the transformed complete fourth frequency. -/
theorem sheared_translatedFirstThreeFrequency_eq_fourth
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    let source := translatedSource data hnormal fourthStatic paper
    let target := data.source.completeFourthFrequency source
    dualFrequencyAction
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap
        (dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1 +
            dualFrequencyAction (Basis26.SecondRow.k2Map data) source.1.2.1 +
          dualFrequencyAction (Basis26.ThirdRow.k3Map data)
            source.1.2.2.1) =
      dualFrequencyAction
        (data.source.fourthMapAfterThirdShear A hnormal data.hUsup) target := by
  classical
  obtain rfl := Subsingleton.elim
    (instDecidableEqSum : DecidableEq
      (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition))
    ‹DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)›
  dsimp only
  let clean := Eq29.PaperFrequency.kSourceFourOfProduct paper
  let source := translatedSource data hnormal fourthStatic paper
  let target := Eq29.fullFourthFrequency
    (Eq29.PaperFrequency.kSourceFourOfProduct paper, fourthStatic)
  have htarget : data.source.completeFourthFrequency source = target := by
    exact translatedSource_completeFourthFrequency
      data hnormal fourthStatic paper
  rw [htarget]
  have hinside :
      dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1 +
          dualFrequencyAction (Basis26.SecondRow.k2Map data) source.1.2.1 +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data) source.1.2.2.1 =
      (dualFrequencyAction (Basis26.FirstRow.k1Map data) clean.1 +
          dualFrequencyAction (Basis26.SecondRow.k2Map data) clean.2.1 +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data) clean.2.2.1) +
      (dualFrequencyAction (Basis26.FirstRow.k1Map data)
            (firstResidualFrequencyShift
              data hnormal fourthStatic paper) +
          dualFrequencyAction (Basis26.SecondRow.k2Map data)
            (secondResidualFrequencyShift
              data hnormal fourthStatic paper) +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data)
          (thirdResidualFrequencyShift
            data hnormal fourthStatic paper)) := by
    rw [translatedSource_first, translatedSource_second,
      translatedSource_third]
    rw [dualFrequencyAction_add, dualFrequencyAction_add,
      dualFrequencyAction_add]
    dsimp only [clean]
    funext live
    simp only [Pi.add_apply]
    abel
  rw [hinside, dualFrequencyAction_add]
  have hclean :
      dualFrequencyAction
          (data.source.a4YShear A hnormal data.hUsup).toLinearMap
          (dualFrequencyAction (Basis26.FirstRow.k1Map data) clean.1 +
              dualFrequencyAction (Basis26.SecondRow.k2Map data) clean.2.1 +
            dualFrequencyAction (Basis26.ThirdRow.k3Map data) clean.2.2.1) =
        dualFrequencyAction (data.source.clearedFourthMap A)
          clean.2.2.2 := by
    rw [dualFrequencyAction_add, dualFrequencyAction_add]
    rw [dualFrequencyAction_comp, dualFrequencyAction_comp,
      dualFrequencyAction_comp]
    have hmap₁ :
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
            (Basis26.FirstRow.k1Map data) =
          Basis26.FirstRow.k1Map data := by
      simpa [Basis26.FirstRow.k1Map] using
        data.source.a4YShear_comp_k1 A hnormal data.hUsup
    have hmap₂ :
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
            (Basis26.SecondRow.k2Map data) =
          Basis26.SecondRow.k2Map data := by
      simpa [Basis26.SecondRow.k2Map] using
        data.source.a4YShear_comp_k2 A hnormal data.hUsup
    have hmap₃ :
        (data.source.a4YShear A hnormal data.hUsup).toLinearMap.comp
            (Basis26.ThirdRow.k3Map data) =
          eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count := by
      simpa [Basis26.ThirdRow.k3Map] using
        data.source.a4YShear_clears_thirdRow A hnormal data.hUsup
    rw [hmap₁, hmap₂, hmap₃]
    have hfourthMap : data.source.clearedFourthMap A =
        eq29ClearedK4Map data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count := by
      apply LinearMap.ext
      exact data.source.clearedFourthMap_eq_k4 A
    rw [hfourthMap]
    funext live
    simp only [Pi.add_apply]
    have hzero :
        dualFrequencyAction (Basis26.FirstRow.k1Map data) clean.1 live +
            dualFrequencyAction (Basis26.SecondRow.k2Map data)
              clean.2.1 live +
          dualFrequencyAction
            (eq29ClearedK3Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count)
            clean.2.2.1 live +
          dualFrequencyAction
            (eq29ClearedK4Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count)
            clean.2.2.2 live = 0 := by
      simpa [Basis26.FirstRow.k1Map, Basis26.SecondRow.k2Map, clean] using
        (Eq29.PaperFrequency.kSourceFourOfProduct_sum_eq_zero
          B hB paper live)
    let firstFrequency := dualFrequencyAction
      (Basis26.FirstRow.k1Map data) clean.1 live
    let secondFrequency := dualFrequencyAction
      (Basis26.SecondRow.k2Map data) clean.2.1 live
    let thirdFrequency := dualFrequencyAction
      (eq29ClearedK3Map data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count)
      clean.2.2.1 live
    let fourthFrequency := dualFrequencyAction
      (eq29ClearedK4Map data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count)
      clean.2.2.2 live
    change firstFrequency + secondFrequency + thirdFrequency = fourthFrequency
    have hzero' :
        firstFrequency + secondFrequency + thirdFrequency +
          fourthFrequency = 0 := by
      exact hzero
    have hself : fourthFrequency + fourthFrequency = 0 :=
      add_self_eq_zero_of_f2 fourthFrequency
    calc
      firstFrequency + secondFrequency + thirdFrequency =
          (firstFrequency + secondFrequency + thirdFrequency) +
            (fourthFrequency + fourthFrequency) := by
        rw [hself, add_zero]
      _ = (firstFrequency + secondFrequency + thirdFrequency +
            fourthFrequency) + fourthFrequency := by
        abel
      _ = 0 + fourthFrequency := by
        rw [hzero']
      _ = fourthFrequency := zero_add _
  rw [hclean]
  have hresidual :
      dualFrequencyAction
          (data.source.a4YShear A hnormal data.hUsup).toLinearMap
          (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                (firstResidualFrequencyShift
                  data hnormal fourthStatic paper) +
              dualFrequencyAction (Basis26.SecondRow.k2Map data)
                (secondResidualFrequencyShift
                  data hnormal fourthStatic paper) +
            dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              (thirdResidualFrequencyShift
                data hnormal fourthStatic paper)) =
        dualFrequencyAction
          (data.source.fourthResidualAfterThirdShear
            A hnormal data.hUsup) target := by
    unfold firstResidualFrequencyShift secondResidualFrequencyShift
      thirdResidualFrequencyShift
    dsimp only [target]
    exact dual_sheared_firstThree_residual_eq_fourthResidual
      data hnormal
      (Eq29.fullFourthFrequency
        (Eq29.PaperFrequency.kSourceFourOfProduct paper, fourthStatic))
  rw [hresidual]
  have hfourth :
      dualFrequencyAction
          (data.source.fourthMapAfterThirdShear A hnormal data.hUsup) target =
        dualFrequencyAction (data.source.clearedFourthMap A) clean.2.2.2 +
          dualFrequencyAction
            (data.source.fourthResidualAfterThirdShear
              A hnormal data.hUsup) target := by
    rw [data.source.fourthMapAfterThirdShear_eq_eq29Map
      A hnormal data.hUsup]
    unfold Basis26.Source.fourthEq29Map
    rw [dualFrequencyAction_addMap]
    unfold Basis26.Source.fourthCleanSourceMap
    rw [← dualFrequencyAction_comp]
    have hprojection :
        dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl) target =
          clean.2.2.2 := by
      funext fourth
      rw [dualFrequencyAction_funLeft_apply]
      rfl
    rw [hprojection]
  exact hfourth.symm

set_option maxRecDepth 2000 in
/-- The common-R guard in the Step-1 diagonal is exactly the complete
projected `Live ⊕ R` frequency match for the genuine equation-(29) sources. -/
theorem step1JointRGuard_iff_transformedFrequency_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (r₁ r₂ r₃ : data.RRowsIndex → V) :
    let source := translatedSource data hnormal fourthStatic paper
    let target := data.source.completeFourthFrequency source
    (∀ i,
        r₁ i + r₂ i + r₃ i +
          dualFrequencyAction
            (fourthKernelFixedRRowsSourceMap data hnormal) target i = 0) ↔
      dualFrequencyAction (projectedA4YShear data hnormal)
          (dualFrequencyAction (firstLiveRProjectedMap data)
                (Sum.elim source.1.1 r₁) +
              dualFrequencyAction (secondJointLiveRProjectedMap data)
                (Sum.elim source.1.2.1 r₂) +
            dualFrequencyAction (thirdJointLiveRProjectedMap data)
              (Sum.elim source.1.2.2.1 r₃)) =
        dualFrequencyAction
          (fourthLiveRProjectedMap data hnormal) target := by
  classical
  obtain rfl := Subsingleton.elim
    (instDecidableEqSum : DecidableEq
      (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition))
    ‹DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)›
  dsimp only
  let source := translatedSource data hnormal fourthStatic paper
  let target := data.source.completeFourthFrequency source
  let fourthR := dualFrequencyAction
    (fourthKernelFixedRRowsSourceMap data hnormal) target
  let fourthLive := dualFrequencyAction
    (data.source.fourthMapAfterThirdShear A hnormal data.hUsup) target
  have hjoint :
      dualFrequencyAction (projectedA4YShear data hnormal)
          (dualFrequencyAction (firstLiveRProjectedMap data)
                (Sum.elim source.1.1 r₁) +
              dualFrequencyAction (secondJointLiveRProjectedMap data)
                (Sum.elim source.1.2.1 r₂) +
            dualFrequencyAction (thirdJointLiveRProjectedMap data)
              (Sum.elim source.1.2.2.1 r₃)) =
        Sum.elim fourthLive (r₁ + r₂ + r₃) := by
    unfold firstLiveRProjectedMap secondJointLiveRProjectedMap
      thirdJointLiveRProjectedMap
    rw [dual_jointProjectedMap_sumElim,
      dual_jointProjectedMap_sumElim,
      dual_jointProjectedMap_sumElim]
    have hsum :
        Sum.elim
              (dualFrequencyAction (Basis26.FirstRow.k1Map data)
                source.1.1) r₁ +
            Sum.elim
              (dualFrequencyAction (Basis26.SecondRow.k2Map data)
                source.1.2.1) r₂ +
          Sum.elim
            (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              source.1.2.2.1) r₃ =
        Sum.elim
          (dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1 +
              dualFrequencyAction (Basis26.SecondRow.k2Map data)
                source.1.2.1 +
            dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              source.1.2.2.1)
          (r₁ + r₂ + r₃) := by
      funext coordinate
      rcases coordinate with live | row <;> simp [Pi.add_apply]
    rw [hsum]
    unfold projectedA4YShear
    rw [dual_jointProjectedMap_sumElim]
    rw [sheared_translatedFirstThreeFrequency_eq_fourth
      data hnormal B hB paper fourthStatic]
  have hfourth :
      dualFrequencyAction
          (fourthLiveRProjectedMap data hnormal) target =
        Sum.elim fourthLive fourthR := by
    unfold fourthLiveRProjectedMap
    exact dual_splitProjectedMap
      (data.source.fourthMapAfterThirdShear
        A hnormal data.hUsup)
      (fourthKernelFixedRRowsSourceMap data hnormal) target
  rw [hjoint, hfourth]
  constructor
  · intro hguard
    have hr : r₁ + r₂ + r₃ = fourthR := by
      funext row
      have hself : fourthR row + fourthR row = 0 :=
        add_self_eq_zero_of_f2 (fourthR row)
      calc
        (r₁ + r₂ + r₃) row = r₁ row + r₂ row + r₃ row := by
          simp only [Pi.add_apply]
        _ = (r₁ row + r₂ row + r₃ row) +
              (fourthR row + fourthR row) := by
          rw [hself, add_zero]
        _ = (r₁ row + r₂ row + r₃ row + fourthR row) +
              fourthR row := by
          abel
        _ = 0 + fourthR row := by
          rw [hguard row]
        _ = fourthR row := zero_add _
    rw [hr]
  · intro heq
    have hr : r₁ + r₂ + r₃ = fourthR := by
      funext row
      have hrow := congrFun heq (Sum.inr row)
      simpa only [Sum.elim_inr] using hrow
    intro row
    have hrow : r₁ row + r₂ row + r₃ row = fourthR row := by
      simpa only [Pi.add_apply] using congrFun hr row
    rw [hrow]
    exact add_self_eq_zero_of_f2 (fourthR row)

end MainTheorem.Eq30

end Grassmann.Pseudorandom
