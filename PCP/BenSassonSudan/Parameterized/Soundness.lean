import PCP.BenSassonSudan.Recursive.OneStepSoundness
import PCP.BenSassonSudan.Parameterized.Distance
import PCP.BenSassonSudan.Parameterized.Verifier

/-!
# Rejection averaging with an explicit column degree

This file proves the averaging step of one-step soundness for the recursive Reed–Solomon PCPP
verifier whose column child verifiers test degree `d` (`StructuredChildVerifiersAtDegree`). The
rejection probability is at least the average of the row child soundness, `s` applied to the row
distances, and the column child soundness, `s` applied to the distances of the columns from
Reed–Solomon codewords of degree below `d`. The argument averages over the finite product
randomness and over the fair coin choosing a row or a column test.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The distance of the restriction of the partial oracle `f` and the input `p` to column `α`
from the Reed–Solomon code of degree below `d` on the column coordinates. -/
noncomputable def structuredColumnDistance_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (d : ℕ)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (α : L00) : ℝ :=
  distanceFromCode
    (reedSolomonCode (structuredColumnCoordinates L0 L1) d)
    (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)

/-- The rejection probability of the recursive step with column degree `d` is at least
`(avg_β s(row distance of β) + avg_α s(column distance of α)) / 2`. -/
theorem structuredRecursiveRejection_ge_childSoundnessAverage_at_degree
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    [Fintype L1] [Fintype L00] (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (d : ℕ)
    (V : StructuredChildVerifiersAtDegree L0 L1 L00 extra RowIndex ColumnIndex q Rand d s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    (Probability.avg (fun β : L1 => s
        (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)) +
      Probability.avg (fun α : L00 => s
        (structuredColumnDistance_at_degree L0 L1 L00 extra hL0 d
          π.partialOracle p α))) / 2 ≤
      Probability.eventProb
        (structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand d s rowFintype columnFintype V p π) := by
  let rowReject : L1 × Rand → Prop := fun z =>
    ¬ (V.row z.1).accept z.2
      (PCPPVerifier.localView (V.row z.1)
        (structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p z.1)
        (π.rowOracle z.1) z.2)
  let columnReject : L00 × Rand → Prop := fun z =>
    ¬ (V.column z.1).accept z.2
      (PCPPVerifier.localView (V.column z.1)
        (structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p z.1)
        (π.columnOracle z.1) z.2)
  have hrow : ∀ β : L1,
      s (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β) ≤
        Probability.eventProb (fun R : Rand => rowReject (β, R)) := by
    intro β
    have h := PCPPVerifier.soundness_rejectionProb (V.row β)
      (δ := structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)
      (x := structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β)
      (by simp [structuredRowDistance]) (π.rowOracle β)
    simpa [rowReject, structuredRowDistance] using h
  have hcolumn : ∀ α : L00,
      s (structuredColumnDistance_at_degree L0 L1 L00 extra hL0 d
          π.partialOracle p α) ≤
        Probability.eventProb (fun R : Rand => columnReject (α, R)) := by
    intro α
    have h := PCPPVerifier.soundness_rejectionProb (V.column α)
      (δ := structuredColumnDistance_at_degree L0 L1 L00 extra hL0 d
        π.partialOracle p α)
      (x := structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
      (by simp [structuredColumnDistance_at_degree]) (π.columnOracle α)
    simpa [columnReject, structuredColumnDistance_at_degree] using h
  have hrowAvg :
      Probability.avg (fun β : L1 => s
          (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)) ≤
        Probability.avg (fun β : L1 => Probability.eventProb (fun R : Rand => rowReject (β, R))) := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun β _hβ => hrow β) (Nat.cast_nonneg _)
  have hcolumnAvg :
      Probability.avg (fun α : L00 => s
          (structuredColumnDistance_at_degree L0 L1 L00 extra hL0 d
            π.partialOracle p α)) ≤
        Probability.avg (fun α : L00 => Probability.eventProb (fun R : Rand => columnReject (α, R))) := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun α _hα => hcolumn α) (Nat.cast_nonneg _)
  have hrowEvent :
      Probability.avg (fun β : L1 => Probability.eventProb (fun R : Rand => rowReject (β, R))) =
        Probability.eventProb rowReject := by
    symm
    exact Probability.eventProb_prod_eq_avg_right rowReject
  have hcolumnEvent :
      Probability.avg (fun α : L00 => Probability.eventProb (fun R : Rand => columnReject (α, R))) =
        Probability.eventProb columnReject := by
    symm
    exact Probability.eventProb_prod_eq_avg_right columnReject
  have hrowProduct :
      Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => rowReject z.1) =
        Probability.eventProb rowReject := by
    calc
      Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => rowReject z.1) =
          Probability.avg (fun z : L1 × Rand =>
            Probability.eventProb (fun w : L00 × Rand => rowReject z)) :=
        Probability.eventProb_prod_eq_avg_right _
      _ = Probability.avg (fun z : L1 × Rand => Probability.propIndicator (rowReject z)) := by
        apply Probability.avg_eq_of_const
        intro z
        simpa using (Probability.eventProb_const (Ω := L00 × Rand) (rowReject z))
      _ = Probability.eventProb rowReject := by
        unfold Probability.eventProb
        apply Probability.avg_eq_of_const
        intro z
        simp [Probability.propIndicator]
  have hcolumnProduct :
      Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => columnReject z.2) =
        Probability.eventProb columnReject := by
    calc
      Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => columnReject z.2) =
          Probability.avg (fun z : L00 × Rand =>
            Probability.eventProb (fun w : L1 × Rand => columnReject z)) :=
        Probability.eventProb_prod_eq_avg_left _
      _ = Probability.avg (fun z : L00 × Rand => Probability.propIndicator (columnReject z)) := by
        apply Probability.avg_eq_of_const
        intro z
        simpa using (Probability.eventProb_const (Ω := L1 × Rand) (columnReject z))
      _ = Probability.eventProb columnReject := by
        unfold Probability.eventProb
        apply Probability.avg_eq_of_const
        intro z
        simp [Probability.propIndicator]
  have hrowParent :
      Probability.eventProb (fun r : structuredRecursiveRandom L1 L00 Rand =>
        if r.1 then rowReject (r.2.1.1, r.2.1.2)
        else columnReject (r.2.2.1, r.2.2.2)) =
        (Probability.eventProb rowReject + Probability.eventProb columnReject) / 2 := by
    calc
      Probability.eventProb (fun r : structuredRecursiveRandom L1 L00 Rand =>
          if r.1 then rowReject (r.2.1.1, r.2.1.2)
          else columnReject (r.2.2.1, r.2.2.2)) =
          Probability.avg (fun b : Bool =>
            Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) =>
              if b then rowReject z.1 else columnReject z.2)) := by
        rw [Probability.eventProb_prod_eq_avg_right]
      _ = Probability.avg (fun b : Bool =>
          if b then Probability.eventProb rowReject else Probability.eventProb columnReject) := by
        apply Probability.avg_eq_of_const
        intro b
        cases b
        · simpa using hcolumnProduct
        · simpa using hrowProduct
      _ = (Probability.eventProb rowReject + Probability.eventProb columnReject) / 2 := by
        simp [Probability.avg]
  have hparentEvent :
      Probability.eventProb
          (structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand d s rowFintype columnFintype V p π) =
        Probability.eventProb (fun r : structuredRecursiveRandom L1 L00 Rand =>
          if r.1 then rowReject (r.2.1.1, r.2.1.2)
          else columnReject (r.2.2.1, r.2.2.2)) := by
    have hiff : ∀ r : structuredRecursiveRandom L1 L00 Rand,
        structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand d s rowFintype columnFintype V p π r ↔
          (if r.1 then rowReject (r.2.1.1, r.2.1.2)
          else columnReject (r.2.2.1, r.2.2.2)) := by
      intro r
      rcases r with ⟨b, ⟨β, R⟩, ⟨α, R'⟩⟩
      cases b with
      | false =>
          change
            (¬ structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
              q Rand d s rowFintype columnFintype V
              (false, (β, R), (α, R'))
              (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
                (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
                  q Rand d s rowFintype columnFintype V (false, (β, R), (α, R')) i))) ↔
              columnReject (α, R')
          rw [structuredRecursiveAccept_column_at_degree
            L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand d s
              rowFintype columnFintype V p π β R α R']
      | true =>
          change
            (¬ structuredRecursiveAccept_at_degree L0 L1 L00 extra RowIndex ColumnIndex
              q Rand d s rowFintype columnFintype V
              (true, (β, R), (α, R'))
              (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
                (structuredRecursiveQuery_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
                  q Rand d s rowFintype columnFintype V (true, (β, R), (α, R')) i))) ↔
              rowReject (β, R)
          rw [structuredRecursiveAccept_row_at_degree
            L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand d s
              rowFintype columnFintype V p π β R α R']
    apply le_antisymm
    · apply Probability.eventProb_mono
      intro r hr
      exact (hiff r).mp hr
    · apply Probability.eventProb_mono
      intro r hr
      exact (hiff r).mpr hr
  calc
    (Probability.avg (fun β : L1 => s
        (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)) +
      Probability.avg (fun α : L00 => s
        (structuredColumnDistance_at_degree L0 L1 L00 extra hL0 d
          π.partialOracle p α))) / 2 ≤
        (Probability.eventProb rowReject + Probability.eventProb columnReject) / 2 := by
      rw [← hrowEvent, ← hcolumnEvent]
      exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
        (add_le_add hrowAvg hcolumnAvg)
    _ = Probability.eventProb
        (structuredRecursiveReject_at_degree L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand d s rowFintype columnFintype V p π) := by
      rw [hparentEvent, hrowParent]

end
end
end PCP.BenSassonSudan
