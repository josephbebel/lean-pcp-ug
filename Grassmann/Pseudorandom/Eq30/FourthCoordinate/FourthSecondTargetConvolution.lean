import Grassmann.Pseudorandom.Eq30.Physical.TargetGrouping
import Grassmann.Pseudorandom.Eq29.Fourier.K2TargetAssembly

/-!
# Equation (30) M4/M2 target convolution

This file reindexes the signed fourth-second target amplitude by the shared
K2 frequency, the paper's residual coordinates, and the complementary live
coordinates.  The complementary coordinates remain inside the translated M4
coefficient, as required before the fixed-shared Cauchy--Schwarz step.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The fourth-second target amplitude in the exact K2 coordinates used by
Term 2 of equation (30). -/
theorem MainTheorem.Eq30.paperFourthSecondTargetAmplitude_eq_k2Convolution
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperFourthSecondTargetAmplitude data B F rows static target =
      let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
          data.source.sharedA2.n2 data.source.sharedA2.n4
          data.source.sharedA2.n6 data.source.delta1Count :=
        { Y := 0, B := 0, T := 0, N := 0 }
      ∑ shared : Eq29.ClearedFrequency.TermTwoShared V
          data.source.sharedA2.n1 data.source.sharedA2.n3
          data.source.sharedA2.n5 data.source.a7Rank,
        ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
            data.source.a7ComplementCount data.source.a7Rank
            data.source.delta1Count,
          ∑ complement : HVertex
              (eq29ClearedK2TargetComplement data.source.sharedA2.n1
                data.source.sharedA2.n2 data.source.sharedA2.n3
                data.source.sharedA2.n4 data.source.sharedA2.n5
                data.source.sharedA2.n6 data.source.a7Rank
                data.source.a7ComplementCount data.source.delta1Count) V,
            let second := eq29ClearedK2TargetAssemble
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count
              (Eq29.PaperFrequency.termTwoK2SourceOfRoles shared zeroLeft residual)
              complement
            fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static) second *
              fourierCoeff B
                (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static)
                (second + target) := by
  classical
  unfold MainTheorem.Eq30.paperFourthSecondTargetAmplitude
  rw [sum_pair_mul_indicator_eq_convolution]
  let Live := data.source.simultaneousLiveIndex
  let Source := Eq29.ClearedK2Index data.source.sharedA2.n1
    data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let Comp := eq29ClearedK2TargetComplement data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let Shared := Eq29.ClearedFrequency.TermTwoShared V
    data.source.sharedA2.n1 data.source.sharedA2.n3
    data.source.sharedA2.n5 data.source.a7Rank
  let Residual := Eq29.PaperFrequency.TermTwoResidual V
    data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count
  letI : Fintype Source := inferInstance
  letI : Fintype Comp := inferInstance
  letI : Fintype (Source → V) := inferInstance
  letI : Fintype (Comp → V) := inferInstance
  letI : Fintype ((Source → V) × (Comp → V)) := inferInstance
  letI : Fintype Shared := inferInstance
  letI : Fintype Residual := inferInstance
  letI : Fintype (Shared × Residual) := inferInstance
  letI : Fintype ((Shared × Residual) × (Comp → V)) := inferInstance
  let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
      data.source.sharedA2.n2 data.source.sharedA2.n4
      data.source.sharedA2.n6 data.source.delta1Count :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let split : (Live → V) ≃ ((Source → V) × (Comp → V)) :=
    eq29ClearedK2TargetSplitEquiv data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
  let sourceEquiv : Shared × Residual ≃ (Source → V) :=
    Equiv.ofBijective
      (fun pair => Eq29.PaperFrequency.termTwoK2SourceOfRoles
        pair.1 zeroLeft pair.2)
      ⟨Eq29.PaperFrequency.termTwoK2SourceOfRoles_injective_shared_residual
          zeroLeft,
        Eq29.PaperFrequency.termTwoK2SourceOfRoles_surjective zeroLeft⟩
  let rolesSplit : ((Source → V) × (Comp → V)) ≃
      ((Shared × Residual) × (Comp → V)) :=
    (sourceEquiv.prodCongr (Equiv.refl (Comp → V))).symm
  let secondCoefficient := fun frequency : Live → V =>
    fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static) frequency
  let fourthCoefficient := fun frequency : Live → V =>
    fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static) frequency
  calc
    (∑ second : Live → V,
        secondCoefficient second * fourthCoefficient (second + target)) =
        ∑ pair : (Source → V) × (Comp → V),
          secondCoefficient (split.symm pair) *
            fourthCoefficient (split.symm pair + target) := by
      apply Fintype.sum_equiv split
      intro second
      simp
    _ = ∑ pair : (Shared × Residual) × (Comp → V),
        secondCoefficient (split.symm (rolesSplit.symm pair)) *
          fourthCoefficient (split.symm (rolesSplit.symm pair) + target) := by
      apply Fintype.sum_equiv rolesSplit
      intro pair
      simp
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl

/-- Translating by a supported M1/M3 target preserves every fixed-shared K2
fiber sum.  Only the residual `(D,S,X)` frequency and the complementary live
frequency are translated, and both translations are bijections. -/
theorem MainTheorem.Eq30.fixedSharedK2_translate_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (weight : HVertex data.source.simultaneousLiveIndex V → ℝ)
    (target : HVertex data.source.simultaneousLiveIndex V)
    (residualTarget : Eq29.PaperFrequency.TermTwoResidual V
      data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count)
    (hselected :
      (eq29ClearedK2TargetSplitEquiv data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count target).1 =
          let zeroShared : Eq29.ClearedFrequency.TermTwoShared V
              data.source.sharedA2.n1 data.source.sharedA2.n3
              data.source.sharedA2.n5 data.source.a7Rank :=
            { W := 0, Z := 0, P := 0, Q := 0 }
          let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
              data.source.sharedA2.n2 data.source.sharedA2.n4
              data.source.sharedA2.n6 data.source.delta1Count :=
            { Y := 0, B := 0, T := 0, N := 0 }
          Eq29.PaperFrequency.termTwoK2SourceOfRoles
            zeroShared zeroLeft residualTarget)
    (shared : Eq29.ClearedFrequency.TermTwoShared V
      data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank) :
    let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
        data.source.sharedA2.n2 data.source.sharedA2.n4
        data.source.sharedA2.n6 data.source.delta1Count :=
      { Y := 0, B := 0, T := 0, N := 0 }
    (∑ residual : Eq29.PaperFrequency.TermTwoResidual V
        data.source.a7ComplementCount data.source.a7Rank
        data.source.delta1Count,
      ∑ complement : HVertex
          (eq29ClearedK2TargetComplement data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) V,
        weight
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            (Eq29.PaperFrequency.termTwoK2SourceOfRoles
              shared zeroLeft residual) complement + target)) =
      ∑ residual : Eq29.PaperFrequency.TermTwoResidual V
          data.source.a7ComplementCount data.source.a7Rank
          data.source.delta1Count,
        ∑ complement : HVertex
            (eq29ClearedK2TargetComplement data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count) V,
          weight
            (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count
              (Eq29.PaperFrequency.termTwoK2SourceOfRoles
                shared zeroLeft residual) complement) := by
  classical
  dsimp only
  let Residual := Eq29.PaperFrequency.TermTwoResidual V
    data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count
  let Comp := eq29ClearedK2TargetComplement data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let zeroShared : Eq29.ClearedFrequency.TermTwoShared V
      data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank :=
    { W := 0, Z := 0, P := 0, Q := 0 }
  let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
      data.source.sharedA2.n2 data.source.sharedA2.n4
      data.source.sharedA2.n6 data.source.delta1Count :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let split := eq29ClearedK2TargetSplitEquiv
    (V := V) data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  have hroles (residual : Residual) :
      Eq29.PaperFrequency.termTwoK2SourceOfRoles shared zeroLeft residual +
          Eq29.PaperFrequency.termTwoK2SourceOfRoles
            zeroShared zeroLeft residualTarget =
        Eq29.PaperFrequency.termTwoK2SourceOfRoles
          shared zeroLeft (residual + residualTarget) := by
    rcases shared with ⟨W, Z, P, Q⟩
    rcases residual with ⟨D, S, X⟩
    rcases residualTarget with ⟨D', S', X'⟩
    funext k
    rcases k with ((((i | i) | i) | (i | i)) | (i | i)) <;>
      simp [zeroShared, zeroLeft,
        Eq29.PaperFrequency.termTwoK2SourceOfRoles,
        Eq29.PaperFrequency.productEquivTermTwoRoles,
        Eq29.PaperFrequency.kSourceFourOfProduct,
        Eq29.PaperFrequency.ofProduct, eq29ClearedK2SourceOf, Equiv.add_def,
        Eq29.PaperFrequency.termTwoResidualEquivTuple]
  have hsplitAdd (x y : HVertex data.source.simultaneousLiveIndex V) :
      split (x + y) =
        ((split x).1 + (split y).1, (split x).2 + (split y).2) := by
    rfl
  have hsplitAssemble
      (selected : HVertex (Eq29.ClearedK2Index data.source.sharedA2.n1
        data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count) V)
      (complement : Comp → V) :
      split
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            selected complement) =
        (selected, complement) := by
    exact split.apply_symm_apply (selected, complement)
  have hassemble (residual : Residual) (complement : Comp → V) :
      eq29ClearedK2TargetAssemble data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count
          (Eq29.PaperFrequency.termTwoK2SourceOfRoles
            shared zeroLeft residual) complement + target =
        eq29ClearedK2TargetAssemble data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count
          (Eq29.PaperFrequency.termTwoK2SourceOfRoles
            shared zeroLeft (residual + residualTarget))
          (complement + (split target).2) := by
    apply split.injective
    rw [hsplitAdd, hsplitAssemble, hsplitAssemble]
    apply Prod.ext
    · rw [hselected]
      exact hroles residual
    · rfl
  let residualShift : Residual ≃ Residual := Equiv.addRight residualTarget
  let complementShift : (Comp → V) ≃ (Comp → V) :=
    Equiv.addRight (split target).2
  calc
    (∑ residual : Residual, ∑ complement : Comp → V,
        weight
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            (Eq29.PaperFrequency.termTwoK2SourceOfRoles
              shared zeroLeft residual) complement + target)) =
        ∑ residual : Residual, ∑ complement : Comp → V,
          weight
            (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
              data.source.sharedA2.n2 data.source.sharedA2.n3
              data.source.sharedA2.n4 data.source.sharedA2.n5
              data.source.sharedA2.n6 data.source.a7Rank
              data.source.a7ComplementCount data.source.delta1Count
              (Eq29.PaperFrequency.termTwoK2SourceOfRoles
                shared zeroLeft (residualShift residual))
              (complementShift complement)) := by
      apply Finset.sum_congr rfl
      intro residual _
      apply Finset.sum_congr rfl
      intro complement _
      apply congrArg weight
      exact hassemble residual complement
    _ = ∑ residual : Residual, ∑ complement : Comp → V,
        weight
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            (Eq29.PaperFrequency.termTwoK2SourceOfRoles
              shared zeroLeft (residualShift residual)) complement) := by
      apply Finset.sum_congr rfl
      intro residual _
      exact Equiv.sum_comp complementShift (fun complement : Comp → V =>
        weight
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            (Eq29.PaperFrequency.termTwoK2SourceOfRoles
              shared zeroLeft (residualShift residual)) complement))
    _ = _ := Equiv.sum_comp residualShift (fun residual : Residual =>
      ∑ complement : Comp → V,
        weight
          (eq29ClearedK2TargetAssemble data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.sharedA2.n5
            data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count
            (Eq29.PaperFrequency.termTwoK2SourceOfRoles
              shared zeroLeft residual) complement))

end Grassmann.Pseudorandom
