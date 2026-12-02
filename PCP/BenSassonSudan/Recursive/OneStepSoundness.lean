import PCP.BenSassonSudan.Recursive.GlobalConsistency
import PCP.BenSassonSudan.Recursive.Soundness

/-!
# Linear one-step soundness of the recursive Reed–Solomon verifier

This file combines the parent/child distance estimate of Lemma 6.11 of Ben-Sasson–Sudan (full
version) with the soundness of the row and column child verifiers, averaged over the random choice
of row or column. With linear child soundness `t ↦ t / κ`, the quantitative form the recursive
Reed–Solomon construction needs, a parent word at distance `δ` is rejected with probability at
least `δ / (704 κ)` (`structuredOneStepSoundness_linear`).
-/

namespace PCP.BenSassonSudan
section
noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Linear one-step soundness, for `8 ∣ |L1|`: if every row and column child verifier rejects a
word at distance `t` from its code with probability at least `t / κ`, then for every proof `π`
the recursive verifier rejects a parent word `p` whose distance from the Reed–Solomon code of
degree `|L0| · (|L1| / 8)` is at least `δ` with probability at least `δ / (704 κ)`. -/
theorem structuredOneStepSoundness_linear
    (L0 L1 L00 : AddSubgroup F) (extra : F)
    [Fintype L0] [Fintype L1] [Fintype L00]
    [Fintype (↥(L0 ⊔ L1))]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (hdiv : 8 ∣ Fintype.card L1)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (κ : ℝ) (hκ : 0 < κ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand
      (fun t : ℝ => t / κ) rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (δ : ℝ)
    (hδ : δ ≤
      distanceFromCode
        (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
          (Fintype.card L0 * (Fintype.card L1 / 8)))
        (fun z : parentCoordinates (L0 ⊔ L1) =>
          p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z))) :
    δ / (704 * κ) ≤
      Probability.eventProb
        (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand (fun t : ℝ => t / κ) rowFintype columnFintype V p π) := by
  let rowAvg : ℝ := Probability.avg (fun β : L1 =>
    structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β)
  let columnAvg : ℝ := Probability.avg (fun α : L00 =>
    structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α)
  have hparent : δ ≤ 352 * rowAvg + (512 / 3 : ℝ) * columnAvg := by
    calc
      δ ≤ distanceFromCode
          (reedSolomonCode (parentCoordinates (L0 ⊔ L1))
            (Fintype.card L0 * (Fintype.card L1 / 8)))
          (fun z : parentCoordinates (L0 ⊔ L1) =>
            p ((parentCoordinateEquiv (L0 ⊔ L1)).symm z)) := hδ
      _ ≤ 352 * rowAvg + (512 / 3 : ℝ) * columnAvg := by
        simpa [rowAvg, columnAvg, structuredRowDistance,
          structuredColumnDistance] using
          (parentDistance_le_childDistanceAverages L0 L1 L00 extra hL0 hdisj
            u v hL00 hu hv hextra π.partialOracle p hdiv)
  have hrow_nonneg : 0 ≤ rowAvg := by
    dsimp [rowAvg]
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun β _hβ => distanceFromCode_nonneg _ _)
    · positivity
  have hcolumn_nonneg : 0 ≤ columnAvg := by
    dsimp [columnAvg]
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun α _hα => distanceFromCode_nonneg _ _)
    · positivity
  have hsum : δ ≤ 352 * (rowAvg + columnAvg) := by
    nlinarith [hparent]
  have hnormalized : δ / (704 * κ) ≤
      (rowAvg + columnAvg) / (2 * κ) := by
    have hden : 0 ≤ 704 * κ := by positivity
    calc
      δ / (704 * κ) ≤ (352 * (rowAvg + columnAvg)) / (704 * κ) :=
        div_le_div_of_nonneg_right hsum hden
      _ = (rowAvg + columnAvg) / (2 * κ) := by ring
  have hbranch := structuredRecursiveRejection_ge_childSoundnessAverage
    L0 L1 L00 extra hL0 RowIndex ColumnIndex q Rand
    (fun t : ℝ => t / κ) rowFintype columnFintype V p π
  have havg_row :
      Probability.avg (fun β : L1 =>
        structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β / κ) =
        rowAvg / κ := by
    dsimp [rowAvg]
    rw [show (fun β : L1 =>
        structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β / κ) =
        (fun β => (1 / κ) *
          structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β) by
          funext β
          rw [div_eq_mul_inv]
          ring]
    rw [Probability.avg_mul_left]
    ring
  have havg_column :
      Probability.avg (fun α : L00 =>
        structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α / κ) =
        columnAvg / κ := by
    dsimp [columnAvg]
    rw [show (fun α : L00 =>
        structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α / κ) =
        (fun α => (1 / κ) *
          structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α) by
          funext α
          rw [div_eq_mul_inv]
          ring]
    rw [Probability.avg_mul_left]
    ring
  have hbranch' : (rowAvg + columnAvg) / (2 * κ) ≤
      Probability.eventProb
        (structuredRecursiveReject L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand (fun t : ℝ => t / κ) rowFintype columnFintype V p π) := by
    calc
      (rowAvg + columnAvg) / (2 * κ) =
          (Probability.avg (fun β : L1 =>
            structuredRowDistance L0 L1 L00 extra hL0 π.partialOracle p β / κ) +
            Probability.avg (fun α : L00 =>
              structuredColumnDistance L0 L1 L00 extra hL0 π.partialOracle p α / κ)) / 2 := by
        rw [havg_row, havg_column]
        ring
      _ ≤ _ := by simpa using hbranch
  exact hnormalized.trans hbranch'

end
end
end PCP.BenSassonSudan
