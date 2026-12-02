import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTail
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.CharacterProof
import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceFormulas

/-!
# Honest proofs for the product tail sampler

An honest proof evaluates one diagonal tuple. Its answer characters are singleton
query characters, so its omitted Fourier mass is zero. Along a consistent edge the
product tail law attains the honest completeness value.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

theorem filteredDiagBasisVector_eq_indicator_diagTuple
    {q m r : ℕ} [NeZero q] (i : Fin m) (z : FilteredDiagTuple m r) :
    filteredDiagBasisVector (q := q) i z = if z = filteredDiagDiagTuple i then 1 else 0 := by
  classical
  by_cases hz : filteredDiagIsDiagTuple z
  · have heq : z = filteredDiagDiagTuple (z 0) := by
      funext j
      exact hz j
    rw [heq]
    by_cases h : z 0 = i
    · rw [h, filteredDiagBasisVector_apply_diag]
      simp
    · have h' : filteredDiagDiagTuple (r := r) (z 0) ≠ filteredDiagDiagTuple i := by
        intro hEq
        exact h (congrFun hEq 0)
      rw [filteredDiagBasisVector_apply_diag_ne h, ite_eq_right h']
  · have h' : z ≠ filteredDiagDiagTuple i := by
      intro h
      apply hz
      rw [h]
      exact filteredDiagIsDiagTuple_diagTuple i
    rw [ite_eq_right h']
    exact filteredDiagBasisVector_codebookPred i z hz

theorem filteredDiagAnswerChar_honestCodeword
    {q m r ℓ : ℕ} [NeZero q] (α : FilteredDiagAnswer q ℓ) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagAnswerChar α (filteredDiagHonestCodeword i X) =
      filteredDiagFullQueryChar (filteredDiagQueryCharCoeff α (filteredDiagBasisVector i)) X := by
  classical
  simp only [filteredDiagAnswerChar, filteredDiagFullQueryChar, stdLinearAddCharPi_apply,
    ← stdAddChar_sum_eq_prod]
  apply congrArg (ZMod.stdAddChar (N := q))
  rw [Fintype.sum_prod_type]
  simp only [filteredDiagHonestCodeword, filteredDiagQueryCharCoeff, filteredDiagFlattenQuery,
    filteredDiagBasisVector_eq_indicator_diagTuple, ite_mul, zero_mul, one_mul]
  simp

theorem filteredDiagOmittedRankOneMass_honest_eq_zero
    {q m r ℓ : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagOmittedRankOneMass (filteredDiagHonestCodeword (q := q) (r := r) (ℓ := ℓ) i) = 0 := by
  apply (filteredDiagOmittedRankOneMass_eq_zero_iff _).mpr
  intro α _ β hβ
  let θ := filteredDiagQueryCharCoeff (r := r) α (filteredDiagBasisVector i)
  have hθ : θ ≠ β := fun he => hβ ⟨filteredDiagBasisVector i, he⟩
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
  rw [filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq _ α θ
    (filteredDiagAnswerChar_honestCodeword α i), ite_eq_right hθ]
  simp

theorem filteredDiagProductTailEdgeAcceptance_honest_eq_completeness
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p
        (filteredDiagHonestCodeword (ℓ := ℓ) i) (filteredDiagHonestCodeword (σ i)) σ =
      filteredDiagCompleteness q (r + 2) (filteredDiagAnswerSize q ℓ) := by
  let : Fact (1 < q) := ⟨by omega⟩
  refine filteredDiagEdgeAcceptance_honest_eq_completeness_of_singletonZeroProb _
    filteredDiagProductTailLaw_sum σ i ?_
  rw [← filteredDiagCodebookZeroProb_singletonCoeff,
    filteredDiagCodebookZeroProb_productTailLaw hq, filteredDiagCoeffSupport_singleton]
  simp [filteredDiagHonestCoeff]

end

end UniqueGames.ConstantRegime
