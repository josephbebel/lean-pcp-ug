import Grassmann.Pseudorandom.Eq30.Diagonal.Form18Coefficient
import Grassmann.Pseudorandom.Eq30.Diagonal.CleanCoefficient
import Grassmann.Pseudorandom.Eq29.Fourier.FirstThreeSection
import Grassmann.Pseudorandom.Section7.PartialDiagonal
import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Eq30.FourthSource.Collapse
import Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing
import Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarPsiGuard
import Grassmann.Pseudorandom.Eq30.FourthSquare.Translation
import Grassmann.Pseudorandom.Eq30.GammaCauchy
import Grassmann.Pseudorandom.Eq30.Physical.DeltaCauchy
import Grassmann.Pseudorandom.Eq30.FourthSquare.PhysicalGammaAverage
import Grassmann.Pseudorandom.Eq30.Physical.SourceDiagonal
import Grassmann.Pseudorandom.Eq30.ResidualTranslation
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.Diagonal.SignedBatch
import Grassmann.Pseudorandom.Eq30.StaticBatch.IndexTransport
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.Lemma72.Kernel.RowRepresentativeCovariance
import Grassmann.Pseudorandom.Lemma72.Kernel.SourceFiberCovariance

/-!
# The common-live four-factor Fourier expansion

For equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The *live* coordinates are the variables of the §7
inputs `K₁, …, K₄` with the `σ(·)` terms removed ("clean"), and the *static* ones the rest of
basis (26). The product of four functions pulled back along linear maps from a
common live assignment `x` is expanded in the Fourier basis; averaging over `x` keeps exactly the
frequency tuples that satisfy the equation-(29) source constraint. This is done twice: with the
fourth function on the clean coordinates `K4`
(`MainTheorem.Eq30.avg_genuineKPullback_eq_residualConstraint`) and with the fourth function on the
complete fourth source `K4 ⊕ Static`, which adds the `M₄` generators placed in `J₄`
(`MainTheorem.Eq30.avg_fullFourthPullback_eq_sourceConstraint`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v


/-- Fourier expansion of a product of four pullbacks at a common point `x`:
`∏ⱼ Fⱼ (Mⱼ x)` is the sum over frequency tuples of the product of the four Fourier coefficients
times the character of `∑ⱼ dualFrequencyAction Mⱼ (frequency j)` at `x`. The index types are
abstract, so the lemma applies to both forms of the source constraint below. -/
theorem MainTheorem.Eq30.fourierCoeff_fourPullback_eq_frequencySum
    {I₁ I₂ I₃ I₄ L V : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃] [DecidableEq I₄]
    [Fintype L] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F₁ : (I₁ → V) → ℝ) (F₂ : (I₂ → V) → ℝ)
    (F₃ : (I₃ → V) → ℝ) (F₄ : (I₄ → V) → ℝ)
    (M₁ : (I₁ → F2) →ₗ[F2] (L → F2))
    (M₂ : (I₂ → F2) →ₗ[F2] (L → F2))
    (M₃ : (I₃ → F2) →ₗ[F2] (L → F2))
    (M₄ : (I₄ → F2) →ₗ[F2] (L → F2))
    (x : HVertex L V) :
    F₁ (tupleLinearMapAction M₁ x) * F₂ (tupleLinearMapAction M₂ x) *
        F₃ (tupleLinearMapAction M₃ x) * F₄ (tupleLinearMapAction M₄ x) =
      ∑ fourth, ∑ third, ∑ second, ∑ first,
        fourierCoeff B F₁ first * fourierCoeff B F₂ second *
            fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
          hCharacter B
            (dualFrequencyAction M₁ first +
              dualFrequencyAction M₂ second +
              dualFrequencyAction M₃ third +
              dualFrequencyAction M₄ fourth) x := by
  classical
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₁)
    (tupleLinearMapAction M₁ x)]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₂)
    (tupleLinearMapAction M₂ x)]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₃)
    (tupleLinearMapAction M₃ x)]
  rw [← congrFun (hCharacterCombination_fourierCoeff_eq B hB F₄)
    (tupleLinearMapAction M₄ x)]
  rw [hCharacterCombination_tupleLinearMapAction B M₁
    (fun T => fourierCoeff B F₁ T) (fun T => T) x]
  rw [hCharacterCombination_tupleLinearMapAction B M₂
    (fun T => fourierCoeff B F₂ T) (fun T => T) x]
  rw [hCharacterCombination_tupleLinearMapAction B M₃
    (fun T => fourierCoeff B F₃ T) (fun T => T) x]
  rw [hCharacterCombination_tupleLinearMapAction B M₄
    (fun T => fourierCoeff B F₄ T) (fun T => T) x]
  exact hCharacterCombination_mul_four
    (B := B)
    (c₁ := fun T => fourierCoeff B F₁ T)
    (c₂ := fun T => fourierCoeff B F₂ T)
    (c₃ := fun T => fourierCoeff B F₃ T)
    (c₄ := fun T => fourierCoeff B F₄ T)
    (T₁ := fun T => dualFrequencyAction M₁ T)
    (T₂ := fun T => dualFrequencyAction M₂ T)
    (T₃ := fun T => dualFrequencyAction M₃ T)
    (T₄ := fun T => dualFrequencyAction M₄ T)
    x

/-- Averaging the four clean-`K` pullbacks over the live assignment gives the sum of products of
Fourier coefficients weighted by the equation-(29) source constraint
`Eq29.constraintIndicator` of the K4 residual `MainTheorem.Eq30.fourthK4ResidualAfterThirdShear`.
The fourth function is expanded only on `K4`; its residual live action enters through the
constraint. -/
theorem MainTheorem.Eq30.avg_genuineKPullback_eq_residualConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F₁ : (Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) → ℝ)
    (F₂ : (Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) → ℝ)
    (F₃ : (Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) → ℝ)
    (F₄ : (Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) → ℝ) :
    Probability.avg (fun x : HVertex data.source.simultaneousLiveIndex V =>
      F₁ (tupleLinearMapAction
            (eq29ClearedK1Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        F₂ (tupleLinearMapAction
            (eq29ClearedK2Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
      F₃ (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      F₄ (tupleLinearMapAction
        ((data.source.fourthMapAfterThirdShear
            A hnormal data.hUsup).comp
          (Sum.elimZeroRight :
            (Basis26.FourthRow.K4Index data.source.sharedA2
                data.source.finePartition → F2) →ₗ[F2]
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition → F2))) x)) =
      ∑ fourth : Basis26.FourthRow.K4Index data.source.sharedA2
            data.source.finePartition → V,
        ∑ third : Eq29.ClearedK3Index data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count → V,
          ∑ second : Eq29.ClearedK2Index data.source.sharedA2.n1
                data.source.sharedA2.n3 data.source.sharedA2.n5
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count → V,
            ∑ first : Eq29.ClearedK1Index data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count → V,
              fourierCoeff B F₁ first * fourierCoeff B F₂ second *
                  fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
                Eq29.constraintIndicator
                  (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
                    data hnormal)
                  (first, second, third, fourth) := by
  classical
  let firstMap :=
    eq29ClearedK1Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let secondMap :=
    eq29ClearedK2Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let thirdMap :=
    eq29ClearedK3Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let fourthMap :=
    (data.source.fourthMapAfterThirdShear A hnormal data.hUsup).comp
      (Sum.elimZeroRight :
        (Basis26.FourthRow.K4Index data.source.sharedA2
            data.source.finePartition → F2) →ₗ[F2]
          (Basis26.FourthRow.CoefficientSplitIndex
            data.source.sharedA2 data.source.finePartition → F2))
  change
    Probability.avg (fun x =>
      F₁ (tupleLinearMapAction firstMap x) *
          F₂ (tupleLinearMapAction secondMap x) *
        F₃ (tupleLinearMapAction thirdMap x) *
      F₄ (tupleLinearMapAction fourthMap x)) = _
  have hpointwise
      (x : HVertex data.source.simultaneousLiveIndex V) :
      F₁ (tupleLinearMapAction firstMap x) *
            F₂ (tupleLinearMapAction secondMap x) *
          F₃ (tupleLinearMapAction thirdMap x) *
        F₄ (tupleLinearMapAction fourthMap x) =
        ∑ fourth, ∑ third, ∑ second, ∑ first,
          fourierCoeff B F₁ first * fourierCoeff B F₂ second *
              fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
            hCharacter B
              (dualFrequencyAction firstMap first +
                dualFrequencyAction secondMap second +
                dualFrequencyAction thirdMap third +
                dualFrequencyAction fourthMap fourth) x := by
    exact MainTheorem.Eq30.fourierCoeff_fourPullback_eq_frequencySum
      B hB F₁ F₂ F₃ F₄ firstMap secondMap thirdMap fourthMap x
  calc
    Probability.avg (fun x =>
        F₁ (tupleLinearMapAction firstMap x) *
            F₂ (tupleLinearMapAction secondMap x) *
          F₃ (tupleLinearMapAction thirdMap x) *
        F₄ (tupleLinearMapAction fourthMap x)) =
      Probability.avg (fun x =>
        ∑ fourth, ∑ third, ∑ second, ∑ first,
          fourierCoeff B F₁ first * fourierCoeff B F₂ second *
              fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
            hCharacter B
              (dualFrequencyAction firstMap first +
                dualFrequencyAction secondMap second +
                dualFrequencyAction thirdMap third +
                dualFrequencyAction fourthMap fourth) x) := by
      exact congrArg Probability.avg (funext hpointwise)
    _ = _ := by
      simp_rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [Probability.avg_mul_left]
      rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
      apply congrArg
        (fun value : ℝ =>
          fourierCoeff B F₁ first * fourierCoeff B F₂ second *
              fourierCoeff B F₃ third * fourierCoeff B F₄ fourth * value)
      unfold Eq29.constraintIndicator
      apply if_congr
      · have hfourth :
            dualFrequencyAction fourthMap fourth =
              dualFrequencyAction
                  (eq29ClearedK4Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount data.source.delta1Count)
                  fourth +
                dualFrequencyAction
                  (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
                    data hnormal) fourth := by
            have hcleanMap :
                data.source.clearedFourthMap A =
                  eq29ClearedK4Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount
                    data.source.delta1Count := by
              apply LinearMap.ext
              exact data.source.clearedFourthMap_eq_k4 A
            unfold fourthMap
            rw [MainTheorem.Eq30.fourthMapAfterThirdShear_comp_k4
              data hnormal]
            rw [dualFrequencyAction_addMap]
            rw [hcleanMap]
            rfl
        rw [hfourth]
        unfold Eq29.fourSourceFrequency firstMap secondMap thirdMap
        simp only [add_assoc]
      · rfl
      · rfl

/-- The analogue of `MainTheorem.Eq30.avg_genuineKPullback_eq_residualConstraint` with the fourth
function on the complete fourth source `K4 ⊕ Static`: the live average of the four pullbacks is
the sum of products of Fourier coefficients over the frequency tuples whose combined dual
actions vanish at every live coordinate. The fourth frequency still ranges over `K4 ⊕ Static`. -/
theorem MainTheorem.Eq30.avg_fullFourthPullback_eq_sourceConstraint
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
    (F₁ : (Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) → ℝ)
    (F₂ : (Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) → ℝ)
    (F₃ : (Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) → ℝ)
    (F₄ : (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) → ℝ) :
    Probability.avg (fun x : HVertex data.source.simultaneousLiveIndex V =>
      F₁ (tupleLinearMapAction
            (eq29ClearedK1Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
        F₂ (tupleLinearMapAction
            (eq29ClearedK2Map data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) x) *
      F₃ (tupleLinearMapAction
          (eq29ClearedK3Map data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) x) *
      F₄ (tupleLinearMapAction
        (data.source.fourthMapAfterThirdShear
          A hnormal data.hUsup) x)) =
      ∑ fourth : Basis26.FourthRow.CoefficientSplitIndex
            data.source.sharedA2 data.source.finePartition → V,
        ∑ third : Eq29.ClearedK3Index data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count → V,
          ∑ second : Eq29.ClearedK2Index data.source.sharedA2.n1
                data.source.sharedA2.n3 data.source.sharedA2.n5
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count → V,
            ∑ first : Eq29.ClearedK1Index data.source.sharedA2.n1
                  data.source.sharedA2.n2 data.source.sharedA2.n5
                  data.source.sharedA2.n6 data.source.a7Rank
                  data.source.a7ComplementCount data.source.delta1Count → V,
              fourierCoeff B F₁ first * fourierCoeff B F₂ second *
                  fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
                if ∀ i,
                    dualFrequencyAction
                        (eq29ClearedK1Map data.source.sharedA2.n1
                          data.source.sharedA2.n2 data.source.sharedA2.n3
                          data.source.sharedA2.n4 data.source.sharedA2.n5
                          data.source.sharedA2.n6 data.source.a7Rank
                          data.source.a7ComplementCount
                          data.source.delta1Count) first i +
                      dualFrequencyAction
                        (eq29ClearedK2Map data.source.sharedA2.n1
                          data.source.sharedA2.n2 data.source.sharedA2.n3
                          data.source.sharedA2.n4 data.source.sharedA2.n5
                          data.source.sharedA2.n6 data.source.a7Rank
                          data.source.a7ComplementCount
                          data.source.delta1Count) second i +
                    dualFrequencyAction
                      (eq29ClearedK3Map data.source.sharedA2.n1
                        data.source.sharedA2.n2 data.source.sharedA2.n3
                        data.source.sharedA2.n4 data.source.sharedA2.n5
                        data.source.sharedA2.n6 data.source.a7Rank
                        data.source.a7ComplementCount
                        data.source.delta1Count) third i +
                  dualFrequencyAction
                    (data.source.fourthMapAfterThirdShear
                      A hnormal data.hUsup) fourth i = 0
                  then 1 else 0 := by
  classical
  let firstMap :=
    eq29ClearedK1Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let secondMap :=
    eq29ClearedK2Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let thirdMap :=
    eq29ClearedK3Map data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let fourthMap := data.source.fourthMapAfterThirdShear
    A hnormal data.hUsup
  change
    Probability.avg (fun x =>
      F₁ (tupleLinearMapAction firstMap x) *
          F₂ (tupleLinearMapAction secondMap x) *
        F₃ (tupleLinearMapAction thirdMap x) *
      F₄ (tupleLinearMapAction fourthMap x)) = _
  have hpointwise
      (x : HVertex data.source.simultaneousLiveIndex V) :
      F₁ (tupleLinearMapAction firstMap x) *
            F₂ (tupleLinearMapAction secondMap x) *
          F₃ (tupleLinearMapAction thirdMap x) *
        F₄ (tupleLinearMapAction fourthMap x) =
        ∑ fourth, ∑ third, ∑ second, ∑ first,
          fourierCoeff B F₁ first * fourierCoeff B F₂ second *
              fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
            hCharacter B
              (dualFrequencyAction firstMap first +
                dualFrequencyAction secondMap second +
                dualFrequencyAction thirdMap third +
                dualFrequencyAction fourthMap fourth) x := by
    exact MainTheorem.Eq30.fourierCoeff_fourPullback_eq_frequencySum
      B hB F₁ F₂ F₃ F₄ firstMap secondMap thirdMap fourthMap x
  calc
    Probability.avg (fun x =>
        F₁ (tupleLinearMapAction firstMap x) *
            F₂ (tupleLinearMapAction secondMap x) *
          F₃ (tupleLinearMapAction thirdMap x) *
        F₄ (tupleLinearMapAction fourthMap x)) =
      Probability.avg (fun x =>
        ∑ fourth, ∑ third, ∑ second, ∑ first,
          fourierCoeff B F₁ first * fourierCoeff B F₂ second *
              fourierCoeff B F₃ third * fourierCoeff B F₄ fourth *
            hCharacter B
              (dualFrequencyAction firstMap first +
                dualFrequencyAction secondMap second +
                dualFrequencyAction thirdMap third +
                dualFrequencyAction fourthMap fourth) x) := by
      exact congrArg Probability.avg (funext hpointwise)
    _ = _ := by
      simp_rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro fourth _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro first _
      rw [Probability.avg_mul_left]
      rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
      rfl

/-- The live frequency `∑ⱼ dualFrequencyAction Mⱼ (frequency j)` of a complete-source frequency
tuple, where the first three maps are the cleared maps K1, K2, K3 and the fourth is
`Basis26.Source.fourthMapAfterThirdShear` applied to the complete fourth frequency. -/
noncomputable def Basis26.Source.commonLiveFrequency
    {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule (F2) (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      source.sharedA2 source.finePartition)]
    (frequency : Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    source.simultaneousLiveIndex → V :=
  dualFrequencyAction
      (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count) frequency.1.1 +
    dualFrequencyAction
      (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count) frequency.1.2.1 +
    dualFrequencyAction
      (eq29ClearedK3Map source.sharedA2.n1 source.sharedA2.n2
        source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
        source.sharedA2.n6 source.a7Rank source.a7ComplementCount
        source.delta1Count) frequency.1.2.2.1 +
    dualFrequencyAction
      (source.fourthMapAfterThirdShear A hnormal hUsup)
      (source.completeFourthFrequency frequency)


end Grassmann.Pseudorandom
