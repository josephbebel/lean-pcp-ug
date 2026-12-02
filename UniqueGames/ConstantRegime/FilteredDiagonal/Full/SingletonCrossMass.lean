import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOneEdge
import UniqueGames.ConstantRegime.FilteredDiagonal.General.CoeffEdge

/-!
# Aligned singleton cross mass

At each paired singleton, summing over answer modes costs at most the geometric mean
of the two normalized singleton masses.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagFoldedCoeff_of_nonzero_codebookJointMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F)
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (c : Fin m → ZMod q)
    (hmass : filteredDiagFullJointMass F α (filteredDiagQueryCharCoeff α (filteredDiagCodebookFreq c))
      ≠ 0) :
    filteredDiagFoldedCoeff c := by
  have hsum : filteredDiagFullDiagAnswerSum
      (filteredDiagQueryCharCoeff (r := r) α (filteredDiagCodebookFreq c)) = α := by
    by_contra hn
    exact hmass (filteredDiagFullJointMass_eq_zero_of_folded F hF α _ hn)
  have hzero : (fun j => ((∑ i, c i) - 1) * α j) = 0 := by
    funext j
    have hj := congrFun hsum j
    change (∑ i, filteredDiagCodebookFreq (r := r) c (filteredDiagDiagTuple i) * α j) = α j at hj
    have hcode (i : Fin m) : filteredDiagCodebookFreq (r := r) c (filteredDiagDiagTuple i) = c i := by
      exact congrFun (filteredDiagDiagCoeff_codebookFreq (r := r) c) i
    simp_rw [hcode, ← Finset.sum_mul] at hj
    simp [sub_mul, hj]
  exact sub_eq_zero.mp ((smul_answer_eq_zero_iff hα).mp hzero)

theorem filteredDiagPermuteQueryFrequency_singleton
    {q m r ℓ : ℕ} [NeZero q] (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (i : Fin m) :
    filteredDiagPermuteQueryFrequency σ
      (filteredDiagQueryCharCoeff (r := r) α (filteredDiagBasisVector (σ i))) =
        filteredDiagQueryCharCoeff α (filteredDiagBasisVector i) := by
  unfold filteredDiagBasisVector
  rw [filteredDiagPermuteQueryFrequency_queryCharCoeff_codebookFreq]
  exact congrArg
    (fun c => filteredDiagQueryCharCoeff (r := r) α (filteredDiagCodebookFreq c))
    (filteredDiagPermuteCoeff_singleton σ i)

theorem sum_filteredDiagCrossMass_singleton_le
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (∑ α ∈ Finset.univ.erase 0, filteredDiagCrossMass Fu Fv σ α
        (filteredDiagQueryCharCoeff α (filteredDiagBasisVector (σ i)))) ≤
      Real.sqrt (filteredDiagNormalizedProofMass Fu (filteredDiagBasisVector i) *
        filteredDiagNormalizedProofMass Fv (filteredDiagBasisVector (σ i))) := by
  unfold filteredDiagCrossMass
  simp_rw [filteredDiagPermuteQueryFrequency_singleton]
  rw [filteredDiagNormalizedProofMass_basisVector_eq_sum_fullJointMass_singleton,
    filteredDiagNormalizedProofMass_basisVector_eq_sum_fullJointMass_singleton]
  exact ForMathlib.sum_sqrt_product_le _ _ _
    (fun α => filteredDiagFullJointMass_nonneg Fu α _)
    (fun α => filteredDiagFullJointMass_nonneg Fv α _)

end

end UniqueGames.ConstantRegime
