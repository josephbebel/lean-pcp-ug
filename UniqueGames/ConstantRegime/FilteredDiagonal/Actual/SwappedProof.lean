import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.NormalizationDefect
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.CharacterProof
import UniqueGames.LongCode.Fourier

/-!
# A folded proof with omitted Fourier mass

In the two-tuple binary instance, the proof adds a coordinate-swapped difference to the first
query. It is folded, yet the nonzero answer mode `(1,0)` has a query frequency outside its
rank-one image.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

/-- Add the coordinate-swapped difference of the two queries to the first query. -/
def filteredDiagBinarySwappedProof :
    FilteredDiagQuerySpace 2 2 0 2 → FilteredDiagAnswer 2 2 :=
  fun X j => X (filteredDiagDiagTuple 0) j +
    (X (filteredDiagDiagTuple 1) j.rev - X (filteredDiagDiagTuple 0) j.rev)

/-- The query frequency obtained by pulling the answer mode back along the swapped proof. -/
def filteredDiagBinarySwappedFrequency (α : FilteredDiagAnswer 2 2) :
    FilteredDiagQueryFrequency 2 2 0 2 :=
  fun p => if p.1 0 = 0 then α p.2 - α p.2.rev else α p.2.rev

theorem filteredDiagBinarySwappedProof_folded : filteredDiagFoldedProof filteredDiagBinarySwappedProof := by
  intro X a
  funext j
  have hdiag (i : Fin 2) :
      filteredDiagShift (q := 2) (m := 2) (r := 0) a (filteredDiagDiagTuple i) = a := by
    simp [filteredDiagShift, filteredDiagIsDiagTuple_diagTuple]
  simp only [filteredDiagBinarySwappedProof, Pi.add_apply, hdiag]
  ring

theorem filteredDiagAnswerChar_binarySwappedProof (α : FilteredDiagAnswer 2 2)
    (X : FilteredDiagQuerySpace 2 2 0 2) :
    filteredDiagAnswerChar α (filteredDiagBinarySwappedProof X) =
      filteredDiagFullQueryChar (filteredDiagBinarySwappedFrequency α) X := by
  classical
  simp only [filteredDiagAnswerChar, filteredDiagFullQueryChar, stdLinearAddCharPi_apply,
    ← stdAddChar_sum_eq_prod]
  apply congrArg (ZMod.stdAddChar (N := 2))
  rw [Fintype.sum_prod_type]
  have heq :
      (∑ z : FilteredDiagTuple 2 0, ∑ j : Fin 2,
        filteredDiagBinarySwappedFrequency α (z, j) * filteredDiagFlattenQuery X (z, j)) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        filteredDiagBinarySwappedFrequency α (filteredDiagDiagTuple i, j) *
          X (filteredDiagDiagTuple i) j := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
    intro z
    have hz : filteredDiagDiagTuple (r := 0) ((Equiv.funUnique (Fin 1) (Fin 2)) z) = z := by
      funext j
      fin_cases j
      rfl
    simp only [hz, filteredDiagFlattenQuery]
  rw [heq]
  simp [Fin.sum_univ_two, filteredDiagBinarySwappedProof, filteredDiagBinarySwappedFrequency,
    filteredDiagDiagTuple, show (0 : Fin 2).rev = 1 by decide, show (1 : Fin 2).rev = 0 by decide]
  ring

theorem filteredDiagBinarySwappedProof_omits_fourier_mass :
    0 < filteredDiagOmittedRankOneMass filteredDiagBinarySwappedProof := by
  classical
  let α : FilteredDiagAnswer 2 2 := fun j => if j = 0 then 1 else 0
  let β := filteredDiagBinarySwappedFrequency α
  have hα : α ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [α] at this
  have hβ : β ∉ Set.range (filteredDiagQueryCharCoeff α) := by
    rintro ⟨y, hy⟩
    have he := congrFun hy (filteredDiagDiagTuple (r := 0) 1, (1 : Fin 2))
    simp [β, α, filteredDiagQueryCharCoeff, filteredDiagBinarySwappedFrequency,
      filteredDiagDiagTuple, show (1 : Fin 2).rev = 0 by decide] at he
  refine lt_of_le_of_ne (filteredDiagOmittedRankOneMass_nonneg _) (Ne.symm ?_)
  intro hz
  have hm := (filteredDiagOmittedRankOneMass_eq_zero_iff _).1 hz α hα β hβ
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt at hm
  rw [filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq filteredDiagBinarySwappedProof α β
    (filteredDiagAnswerChar_binarySwappedProof α)] at hm
  simp [filteredDiagAnswerSize] at hm

/-- Folding alone does not imply that the augmented profile has unit mass. -/
theorem filteredDiagBinarySwappedProof_augmented_mass_lt_one :
    (∑ c : Fin 2 → ZMod 2,
      filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize 2 2)
        (filteredDiagNormalizedProofMass filteredDiagBinarySwappedProof) c) < 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sum_filteredDiagNormalizedAugmentedCoeffMass_add_omittedRankOneMass
    filteredDiagBinarySwappedProof filteredDiagBinarySwappedProof_folded
  linarith [filteredDiagBinarySwappedProof_omits_fourier_mass]

end

end UniqueGames.ConstantRegime
