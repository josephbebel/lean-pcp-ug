import UniqueGames.ConstantRegime.FilteredDiagonal.Full.QueryOrthogonality

/-!
# Fourier coefficients of character-valued answer modes

When an answer character pulled back along a proof is itself a query character,
its full Fourier expansion is supported at that query frequency.
-/

namespace UniqueGames.ConstantRegime

open Boolean

noncomputable section

theorem filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (θ : FilteredDiagQueryFrequency q m r ℓ)
    (hchar : ∀ X, filteredDiagAnswerChar α (F X) = filteredDiagFullQueryChar θ X)
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagFullProofCoeff F α β = if θ = β then 1 else 0 := by
  classical
  let e := filteredDiagFlattenQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ)
  let g (ξ : FilteredDiagQueryFrequency q m r ℓ) :=
    filteredDiagFullQueryChar ξ (e.symm θ) * Complex.conj (filteredDiagFullQueryChar ξ (e.symm β))
  have hpoint (X : FilteredDiagQuerySpace q m r ℓ) :
      filteredDiagAnswerChar α (F X) * Complex.conj (filteredDiagFullQueryChar β X) = g (e X) := by
    rw [hchar]
    dsimp only [g, filteredDiagFullQueryChar]
    change stdLinearAddCharPi θ (e X) * Complex.conj (stdLinearAddCharPi β (e X)) =
      stdLinearAddCharPi (e X) (e (e.symm θ)) *
        Complex.conj (stdLinearAddCharPi (e X) (e (e.symm β)))
    rw [e.apply_symm_apply, e.apply_symm_apply,
      stdLinearAddCharPi_apply_comm' θ (e X), stdLinearAddCharPi_apply_comm' β (e X)]
  have havg : filteredDiagCavg (fun X => g (e X)) = filteredDiagCavg g := by
    unfold filteredDiagCavg
    rw [e.sum_comp g, Fintype.card_congr e]
  have h := filteredDiagCavg_fullQueryChar_mul_conj_eq_indicator (e.symm θ) (e.symm β)
  rw [show filteredDiagFullProofCoeff F α β = filteredDiagCavg (fun X => g (e X)) from
    congrArg filteredDiagCavg (funext hpoint), havg]
  simpa only [g, e.symm.injective.eq_iff] using h

end

end UniqueGames.ConstantRegime
