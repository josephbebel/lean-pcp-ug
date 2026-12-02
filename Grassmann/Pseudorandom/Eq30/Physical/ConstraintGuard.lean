import Grassmann.Pseudorandom.Eq30.Physical.CleanFrequencySum
import Grassmann.Pseudorandom.Eq30.Physical.SourceDiagonal

/-!
# Physical live-target guard as the equation-(29) source constraint

For clean K1/K2/K3 frequencies, the genuine fourth-row live target equals
their sum exactly when the corresponding four-source physical frequency
vanishes.  This converts the post-square M4 live guard into the existing
eleven-role constraint reindex without replacing the sigma-corrected fourth
source by a clean K4 surrogate.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- A clean K1/K2/K3 sum with the genuine fourth live-target guard is exactly
the weighted physical four-source zero-constraint sum. -/
theorem MainTheorem.Eq30.sum_clean_fourthLiveGuard_eq_physicalConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype
      (MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V)]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (weight :
      MainTheorem.Eq30.FirstCleanFrequency data V →
        MainTheorem.Eq30.SecondCleanFrequency data V →
          MainTheorem.Eq30.ThirdCleanFrequency data V →
            MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V → ℝ) :
    (∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
      ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
        ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
          ∑ fourth : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
            weight first second third fourth *
              if data.source.fourthLiveFrequency A hnormal data.hUsup fourth =
                  dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
                    dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
                      dualFrequencyAction
                        (Basis26.ThirdRow.k3Map data) third
                then 1 else 0) =
      data.source.physicalConstraintSum A hnormal data.hUsup
        (fun source =>
          weight source.1.1 source.1.2.1 source.1.2.2.1
            (data.source.completeFourthFrequency source)) := by
  classical
  let K4 := Eq29.ClearedK4Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count
  let FourthStatic := Basis26.FourthRow.StaticIndex
    data.source.sharedA2 data.source.finePartition
  let splitFourth := Equiv.sumArrowEquivProdArrow K4 FourthStatic V
  have splitFourthSum
      (summand :
        MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V → ℝ) :
      (∑ fourth, summand fourth) =
        ∑ fourth : K4 → V, ∑ fourthStatic : FourthStatic → V,
          summand (Sum.elim fourth fourthStatic) := by
    calc
      (∑ fourth, summand fourth) =
          ∑ pair, summand (splitFourth.symm pair) :=
        (@Equiv.sum_comp
          ((K4 → V) × (FourthStatic → V))
          (MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) ℝ
          inferInstance inferInstance inferInstance
          splitFourth.symm summand).symm
      _ = ∑ fourth : K4 → V, ∑ fourthStatic : FourthStatic → V,
          summand (Sum.elim fourth fourthStatic) := by
        rw [Fintype.sum_prod_type]
        rfl
  unfold Basis26.Source.physicalConstraintSum
  rw [Fintype.sum_prod_type]
  have hcleared := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceEquiv data V)
    (fun cleared => ∑ fourthStatic,
      weight cleared.1 cleared.2.1 cleared.2.2.1
          (data.source.completeFourthFrequency (cleared, fourthStatic)) *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (cleared, fourthStatic) = 0 then 1 else 0)
  rw [← hcleared]
  change _ =
    ∑ source : MainTheorem.Eq30.ClearedSourceTuple data V,
      ∑ fourthStatic,
        weight source.first source.second source.third
            (data.source.completeFourthFrequency
              (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic)) *
          if data.source.physicalFourSourceFrequency A hnormal data.hUsup
              (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic) = 0
            then 1 else 0
  letI : Fintype (MainTheorem.Eq30.ClearedSourceProduct data V) :=
    instFintypeProd _ _
  have htuple := Equiv.sum_comp
    (MainTheorem.Eq30.clearedSourceTupleEquivProduct data V).symm
    (fun source => ∑ fourthStatic,
      weight source.first source.second source.third
          (data.source.completeFourthFrequency
            (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic)) *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            (MainTheorem.Eq30.clearedSourceEquiv data V source, fourthStatic) = 0
          then 1 else 0)
  rw [← htuple]
  simp only [MainTheorem.Eq30.ClearedSourceProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro third _
  rw [splitFourthSum]
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro fourthStatic _
  change
    weight first second third (Sum.elim fourth fourthStatic) *
          (if data.source.fourthLiveFrequency A hnormal data.hUsup
                (Sum.elim fourth fourthStatic) =
              dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
                dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
                  dualFrequencyAction
                    (Basis26.ThirdRow.k3Map data) third
            then 1 else 0) =
      weight first second third (Sum.elim fourth fourthStatic) *
        if data.source.physicalFourSourceFrequency A hnormal data.hUsup
            ((first, second, third, fourth), fourthStatic) = 0 then 1 else 0
  apply congrArg (weight first second third (Sum.elim fourth fourthStatic) * ·)
  apply if_congr
  · let firstLive :=
      dualFrequencyAction (Basis26.FirstRow.k1Map data) first
    let secondLive :=
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second
    let thirdLive :=
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
    let fourthLive :=
      data.source.fourthLiveFrequency A hnormal data.hUsup
        (Sum.elim fourth fourthStatic)
    have hphysical :
        data.source.physicalFourSourceFrequency A hnormal data.hUsup
            ((first, second, third, fourth), fourthStatic) =
          firstLive + secondLive + thirdLive + fourthLive := by
      rfl
    rw [hphysical]
    change
      fourthLive = firstLive + secondLive + thirdLive ↔
        firstLive + secondLive + thirdLive + fourthLive = 0
    constructor
    · intro hfourth
      rw [hfourth]
      exact add_self_eq_zero_of_f2 _
    · intro hzero
      calc
        fourthLive = fourthLive + 0 := (add_zero fourthLive).symm
        _ = fourthLive + (firstLive + secondLive + thirdLive + fourthLive) := by
          rw [hzero]
        _ = firstLive + secondLive + thirdLive := by
          calc
            fourthLive + (firstLive + secondLive + thirdLive + fourthLive) =
                (fourthLive + fourthLive) +
                  (firstLive + secondLive + thirdLive) := by
              ac_rfl
            _ = firstLive + secondLive + thirdLive := by
              rw [add_self_eq_zero_of_f2, zero_add]
  · rfl
  · rfl

end Grassmann.Pseudorandom
