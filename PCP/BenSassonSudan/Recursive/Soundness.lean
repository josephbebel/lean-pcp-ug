import PCP.BenSassonSudan.Recursive.RandomTape
import PCP.BenSassonSudan.Recursive.StructuredConsistency

/-!
# Child soundness averaged over rows and columns

The first inequality in the soundness induction of Section 6.4 of the full version of
Ben-Sasson–Sudan. If the row and column child verifiers have soundness function `s`, the
recursive verifier, which picks a row or a column with probability `1/2` each, rejects with
probability at least the average of `s` applied to the row distances and to the column distances
(`structuredRecursiveRejection_ge_childSoundnessAverage`). Bounding the parent distance by these
child distances is Lemma 6.11, proved in `PCP.BenSassonSudan.Recursive.GlobalConsistency`; the two
steps are combined in `PCP.BenSassonSudan.Recursive.OneStepSoundness`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-- The distance of the row restriction at `β` (of the partial oracle `f` and parent word `p`) from
the Reed–Solomon code of degree `|Lβ| / 8` on the row coordinates. -/
noncomputable def structuredRowDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (β : L1) : ℝ :=
  distanceFromCode
    (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
      ((structuredRowCoordinates L0 L1 L00 extra β).card / 8))
    (structuredRowRestriction L0 L1 L00 extra hL0 f p β)

/-- The distance of the column restriction at `α` from the Reed–Solomon code of degree
`|Z_{L0}(L₁)| / 8` on the column coordinates. -/
noncomputable def structuredColumnDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (α : L00) : ℝ :=
  distanceFromCode
    (reedSolomonCode (structuredColumnCoordinates L0 L1)
      ((structuredColumnCoordinates L0 L1).card / 8))
    (structuredColumnRestriction L0 L1 L00 extra hL0 f p α)

/-- The event, over the random string, that one recursive verifier step rejects the parent word
`p` with proof `π`. -/
def structuredRecursiveReject
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    structuredRecursiveRandom L1 L00 Rand → Prop :=
  fun r => ¬ structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex
    q Rand s rowFintype columnFintype V r
    (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
      (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
        q Rand s rowFintype columnFintype V r i))

/-- The rejection probability of one recursive step is at least
`(avg_β s(rowDist β) + avg_α s(colDist α)) / 2`, where `s` is the soundness function of the child
verifiers. -/
theorem structuredRecursiveRejection_ge_childSoundnessAverage
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    [Fintype L1] [Fintype L00] (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    (Probability.avg (fun β : L1 => s
        (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)) +
      Probability.avg (fun α : L00 => s
        (structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α))) / 2 ≤
      Probability.eventProb
        (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V p π) := by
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
      s (structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α) ≤
        Probability.eventProb (fun R : Rand => columnReject (α, R)) := by
    intro α
    have h := PCPPVerifier.soundness_rejectionProb (V.column α)
      (δ := structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α)
      (x := structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
      (by simp [structuredColumnDistance]) (π.columnOracle α)
    simpa [columnReject, structuredColumnDistance] using h
  have hrowAvg :
      Probability.avg (fun β : L1 => s
          (structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)) ≤
        Probability.avg (fun β : L1 => Probability.eventProb (fun R : Rand => rowReject (β, R))) := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun β _hβ => hrow β) (Nat.cast_nonneg _)
  have hcolumnAvg :
      Probability.avg (fun α : L00 => s
          (structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α)) ≤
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
          (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V p π) =
        Probability.eventProb (fun r : structuredRecursiveRandom L1 L00 Rand =>
          if r.1 then rowReject (r.2.1.1, r.2.1.2)
          else columnReject (r.2.2.1, r.2.2.2)) := by
    have hiff : ∀ r : structuredRecursiveRandom L1 L00 Rand,
        structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V p π r ↔
          (if r.1 then rowReject (r.2.1.1, r.2.1.2)
          else columnReject (r.2.2.1, r.2.2.2)) := by
      intro r
      rcases r with ⟨b, ⟨β, R⟩, ⟨α, R'⟩⟩
      cases b with
      | false =>
          change
            (¬ structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex
              q Rand s rowFintype columnFintype V
              (false, (β, R), (α, R'))
              (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
                (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
                  q Rand s rowFintype columnFintype V (false, (β, R), (α, R')) i))) ↔
              columnReject (α, R')
          rw [structuredRecursiveAccept_column
            L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand s
              rowFintype columnFintype V p π β R α R']
      | true =>
          change
            (¬ structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex
              q Rand s rowFintype columnFintype V
              (true, (β, R), (α, R'))
              (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
                (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
                  q Rand s rowFintype columnFintype V (true, (β, R), (α, R')) i))) ↔
              rowReject (β, R)
          rw [structuredRecursiveAccept_row
            L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand s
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
        (structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α))) / 2 ≤
        (Probability.eventProb rowReject + Probability.eventProb columnReject) / 2 := by
      rw [← hrowEvent, ← hcolumnEvent]
      exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
        (add_le_add hrowAvg hcolumnAvg)
    _ = Probability.eventProb
        (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V p π) := by
      rw [hparentEvent, hrowParent]

end
end
end PCP.BenSassonSudan
