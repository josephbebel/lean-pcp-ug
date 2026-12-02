import Probability.Average.Basic
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FrequencyPairShear
import Grassmann.Pseudorandom.Lemma72.Frequency.JointFrequencyKernel

/-!
# Lemma 7.2 sheared frequency kernel

The two frequencies in each fixed semantic-live fiber are changed to an
anchor and their semantic static difference.  The private P/Q and GammaBar
orthogonality guards consequently become zero restrictions on the two
differences.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- With one frequency in a semantic-live fiber fixed, the second frequency
is equivalently their semantic static difference. -/
noncomputable def MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal live) :
    MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live ≃
      (data.source.simultaneousStaticIndex A → V) := by
  let fiberEquiv :=
    MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv data hnormal live
  exact
    { toFun := fun second => fiberEquiv.symm anchor + fiberEquiv.symm second
      invFun := fun difference =>
        fiberEquiv (fiberEquiv.symm anchor + difference)
      left_inv := by
        intro second
        apply fiberEquiv.symm.injective
        rw [fiberEquiv.symm_apply_apply]
        funext coordinate
        rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
      right_inv := by
        intro difference
        change fiberEquiv.symm anchor +
            fiberEquiv.symm
              (fiberEquiv (fiberEquiv.symm anchor + difference)) =
          difference
        rw [fiberEquiv.symm_apply_apply]
        funext coordinate
        rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }

@[simp] theorem MainTheorem.Eq30.semanticFrequencyDifferenceEquiv_symm_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor : MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal live)
    (difference : data.source.simultaneousStaticIndex A → V) :
    (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal live).symm
        ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
          data hnormal live anchor).symm difference) =
      (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal live).symm anchor + difference := by
  unfold MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
  simp

/-- The guarded four-frequency kernel after the two characteristic-two
pair shears.  Its two exposed static frequencies are the differences that
will be reindexed to the paper's common-prefix coordinates. -/
noncomputable def MainTheorem.Eq30.shearedSemanticFrequencyKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) : ℝ :=
  ∑ firstAnchor :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal firstLive,
    ∑ firstDifference : data.source.simultaneousStaticIndex A → V,
      ∑ thirdAnchor :
          MainTheorem.Eq30.SemanticStaticFrequencyFiber data hnormal thirdLive,
        ∑ thirdDifference : data.source.simultaneousStaticIndex A → V,
      let firstSecond :=
        (MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
          data hnormal firstLive firstAnchor).symm firstDifference
      let thirdSecond :=
        (MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
          data hnormal thirdLive thirdAnchor).symm thirdDifference
      let firstFrequency₁ :=
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm firstAnchor).1
      let firstFrequency₂ :=
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm firstSecond).1
      let thirdFrequency₁ :=
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm thirdAnchor).1
      let thirdFrequency₂ :=
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm thirdSecond).1
      let firstCoefficient₁ :=
        fourierCoeff B
          (CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) 0)
          (MainTheorem.Eq30.rawSplitFrequency data
            firstAnchor.1.1 firstAnchor.1.2)
      let firstCoefficient₂ :=
        fourierCoeff B
          (CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) 0)
          (MainTheorem.Eq30.rawSplitFrequency data
            firstSecond.1.1 firstSecond.1.2)
      let thirdCoefficient₁ :=
        fourierCoeff B
          (CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) 2)
          (MainTheorem.Eq30.rawSplitFrequency data
            thirdAnchor.1.1 thirdAnchor.1.2)
      let thirdCoefficient₂ :=
        fourierCoeff B
          (CommonAmbient.Factor.commonAmbientFactor F idx
            (termOneCreprFin data) 2)
          (MainTheorem.Eq30.rawSplitFrequency data
            thirdSecond.1.1 thirdSecond.1.2)
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        (firstCoefficient₁ * firstCoefficient₂ *
              MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₁
                (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B firstFrequency₂
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticPDeltaFrequency data firstDifference = 0
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data firstDifference = 0
            then 1 else 0)) *
        (thirdCoefficient₁ * thirdCoefficient₂ *
              MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₁
                (((((outer, 0), 0), 0), 0)) *
            MainTheorem.Eq30.staticBatchCharacter data B thirdFrequency₂
              (((((outer, 0), 0), 0), 0)) *
          (if MainTheorem.Eq30.staticQDeltaFrequency data thirdDifference = 0
            then 1 else 0) *
          (if MainTheorem.Eq30.staticGammaBarFrequency data thirdDifference = 0
            then 1 else 0)))

/-- Exact finite change of variables from four fixed-live frequencies to two
anchors and two semantic static differences. -/
theorem MainTheorem.Eq30.guardedSemanticFrequencyKernel_eq_sheared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.guardedSemanticFrequencyKernel
        data hnormal B F firstLive thirdLive =
      MainTheorem.Eq30.shearedSemanticFrequencyKernel
        data hnormal B F firstLive thirdLive := by
  classical
  unfold MainTheorem.Eq30.guardedSemanticFrequencyKernel
    MainTheorem.Eq30.shearedSemanticFrequencyKernel
  apply Finset.sum_congr rfl
  intro firstAnchor _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
      data hnormal firstLive firstAnchor).symm]
  apply Finset.sum_congr rfl
  intro firstDifference _
  apply Finset.sum_congr rfl
  intro thirdAnchor _
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
      data hnormal thirdLive thirdAnchor).symm]
  apply Finset.sum_congr rfl
  intro thirdDifference _
  have firstPGuard :
      MainTheorem.Eq30.staticPDeltaFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm firstAnchor).1 =
          MainTheorem.Eq30.staticPDeltaFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm
                ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
                  data hnormal firstLive firstAnchor).symm
                    firstDifference).1).1 ↔
        MainTheorem.Eq30.staticPDeltaFrequency data firstDifference = 0 := by
    rw [show
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm
          ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
            data hnormal firstLive firstAnchor).symm firstDifference).1).1 =
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm firstAnchor).1 + firstDifference from
      MainTheorem.Eq30.semanticFrequencyDifferenceEquiv_symm_static
        data hnormal firstLive firstAnchor firstDifference]
    rw [MainTheorem.Eq30.staticPDeltaFrequency_add]
    rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
    simp [← add_assoc, add_self_eq_zero_of_f2]
  have firstGammaGuard :
      MainTheorem.Eq30.staticGammaBarFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm firstAnchor).1 =
          MainTheorem.Eq30.staticGammaBarFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm
                ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
                  data hnormal firstLive firstAnchor).symm
                    firstDifference).1).1 ↔
        MainTheorem.Eq30.staticGammaBarFrequency data firstDifference = 0 := by
    rw [show
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm
          ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
            data hnormal firstLive firstAnchor).symm firstDifference).1).1 =
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm firstAnchor).1 + firstDifference from
      MainTheorem.Eq30.semanticFrequencyDifferenceEquiv_symm_static
        data hnormal firstLive firstAnchor firstDifference]
    rw [MainTheorem.Eq30.staticGammaBarFrequency_add]
    rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
    simp [← add_assoc, add_self_eq_zero_of_f2]
  have thirdQGuard :
      MainTheorem.Eq30.staticQDeltaFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm thirdAnchor).1 =
          MainTheorem.Eq30.staticQDeltaFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm
                ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
                  data hnormal thirdLive thirdAnchor).symm
                    thirdDifference).1).1 ↔
        MainTheorem.Eq30.staticQDeltaFrequency data thirdDifference = 0 := by
    rw [show
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm
          ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
            data hnormal thirdLive thirdAnchor).symm thirdDifference).1).1 =
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm thirdAnchor).1 + thirdDifference from
      MainTheorem.Eq30.semanticFrequencyDifferenceEquiv_symm_static
        data hnormal thirdLive thirdAnchor thirdDifference]
    rw [MainTheorem.Eq30.staticQDeltaFrequency_add]
    rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
    simp [← add_assoc, add_self_eq_zero_of_f2]
  have thirdGammaGuard :
      MainTheorem.Eq30.staticGammaBarFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm thirdAnchor).1 =
          MainTheorem.Eq30.staticGammaBarFrequency data
            ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
              data hnormal).symm
                ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
                  data hnormal thirdLive thirdAnchor).symm
                    thirdDifference).1).1 ↔
        MainTheorem.Eq30.staticGammaBarFrequency data thirdDifference = 0 := by
    rw [show
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm
          ((MainTheorem.Eq30.semanticFrequencyDifferenceEquiv
            data hnormal thirdLive thirdAnchor).symm thirdDifference).1).1 =
        ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
          data hnormal).symm thirdAnchor).1 + thirdDifference from
      MainTheorem.Eq30.semanticFrequencyDifferenceEquiv_symm_static
        data hnormal thirdLive thirdAnchor thirdDifference]
    rw [MainTheorem.Eq30.staticGammaBarFrequency_add]
    rw [MainTheorem.Eq30.eq_iff_add_eq_zero_of_f2]
    simp [← add_assoc, add_self_eq_zero_of_f2]
  simp only [firstPGuard, firstGammaGuard, thirdQGuard, thirdGammaGuard]

end Grassmann.Pseudorandom
