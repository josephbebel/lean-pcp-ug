import UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeExpansion
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.JointProfiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.OneProofAcceptance

Exact one-proof acceptance expansion on the full joint Fourier profile.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagEdgeAcceptance_self_eq_fullJointMassSum
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ F F (Equiv.refl (Fin m))
      =
    ∑ α : FilteredDiagAnswer q ℓ,
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β
          * filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α β := by
  apply Complex.ofReal_injective
  rw [ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffExpansion
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ F F (Equiv.refl (Fin m))]
  unfold filteredDiagCavg filteredDiagFullJointMass filteredDiagFullProofMassAt
  rw [show (Fintype.card (FilteredDiagAnswer q ℓ) : ℂ) = filteredDiagAnswerSize q ℓ by
    simp [filteredDiagAnswerSize]]
  calc
    (∑ α : FilteredDiagAnswer q ℓ,
        ∑ β : FilteredDiagQueryFrequency q m r ℓ,
          filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α
              (filteredDiagPermuteQueryFrequency
                (q := q) (m := m) (r := r) (ℓ := ℓ) (Equiv.refl (Fin m)) β)
            * (filteredDiagFullEdgeCoeff
                (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β : ℂ)
            * Complex.conj
                (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β))
        / (filteredDiagAnswerSize q ℓ : ℂ)
        =
      (∑ α : FilteredDiagAnswer q ℓ,
        ∑ β : FilteredDiagQueryFrequency q m r ℓ,
          (filteredDiagFullEdgeCoeff
            (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β : ℂ)
            * (Complex.normSq
                (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β) : ℂ))
        / (filteredDiagAnswerSize q ℓ : ℂ) := by
        refine congrArg (fun z : ℂ => z / (filteredDiagAnswerSize q ℓ : ℂ)) ?_
        refine Finset.sum_congr rfl ?_
        intro α hα
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hperm :
            filteredDiagPermuteQueryFrequency
                (q := q) (m := m) (r := r) (ℓ := ℓ) (Equiv.refl (Fin m)) β
              =
            β := by
          funext p
          rcases p with ⟨z, j⟩
          dsimp [filteredDiagPermuteQueryFrequency]
          congr 1
        rw [hperm]
        calc
          filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
                * (filteredDiagFullEdgeCoeff
                    (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β : ℂ)
                * Complex.conj
                    (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
              =
            (filteredDiagFullEdgeCoeff
                (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β : ℂ)
              * (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
                * Complex.conj
                    (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)) := by
              ring
          _ =
            (filteredDiagFullEdgeCoeff
                (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β : ℂ)
              * (Complex.normSq
                  (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β) : ℂ) := by
              rw [Complex.mul_conj]
    _ =
      Complex.ofReal
        (∑ α : FilteredDiagAnswer q ℓ,
          ∑ β : FilteredDiagQueryFrequency q m r ℓ,
            filteredDiagFullEdgeCoeff
                (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) β
              * (Complex.normSq
                  (filteredDiagFullProofCoeff
                    (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
                  / filteredDiagAnswerSize q ℓ)) := by
        symm
        rw [Complex.ofReal_sum]
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro α hα
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        have hcast :
            ((filteredDiagAnswerSize q ℓ : ℝ) : ℂ)
              =
            (filteredDiagAnswerSize q ℓ : ℂ) := by
          norm_num
        rw [hcast]
        ring

end

end UniqueGames.ConstantRegime
