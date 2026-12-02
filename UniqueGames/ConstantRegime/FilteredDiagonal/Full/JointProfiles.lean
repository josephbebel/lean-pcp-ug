import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Profiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.JointProfiles

Normalized joint mass profiles on answer and full query frequencies.

This is the exact normalized profile attached to an actual proof:

* the joint mass on `(α, β)` is `|ĉ_F(α, β)|^2 / Q`;
* the total mass is `1`;
* the constant atom `(0, 0)` has mass exactly `1 / Q`;
* for a folded proof, every nonconstant atom lies on the affine hyperplane
  `filteredDiagFullDiagAnswerSum β = α`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- Normalized joint Fourier mass on answer and full query frequencies. -/
def filteredDiagFullJointMass
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) : ℝ :=
  filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
    / filteredDiagAnswerSize q ℓ

theorem filteredDiagFullProofCoeff_zero_answer_eq_ite
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 β
      =
    if β = 0 then (1 : ℂ) else 0 := by
  unfold filteredDiagFullProofCoeff filteredDiagCavg filteredDiagAnswerChar
  by_cases hβ : β = 0
  · simp [hβ, filteredDiagFullQueryChar]
  · have hsum :
        ∑ X : FilteredDiagQuerySpace q m r ℓ,
          filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
          =
        0 := by
      have hflat :
          (∑ X : FilteredDiagQuerySpace q m r ℓ,
          filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
          =
        ∑ x : ((FilteredDiagTuple m r × Fin ℓ) → ZMod q),
          stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β x := by
        change
          (∑ X : FilteredDiagQuerySpace q m r ℓ,
            stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β
              (filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X))
            =
          ∑ x : ((FilteredDiagTuple m r × Fin ℓ) → ZMod q),
            stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β x
        exact
          (Equiv.sum_comp
            (filteredDiagFlattenQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ))
            (g := fun x : ((FilteredDiagTuple m r × Fin ℓ) → ZMod q) =>
              stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β x))
      rw [hflat]
      simpa [hβ] using
        sum_stdLinearAddCharPi_eq_ite
          (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β
    have hsumConj :
        ∑ X : FilteredDiagQuerySpace q m r ℓ,
          Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X)
          =
        0 := by
      have hconj := congrArg Complex.conj hsum
      simpa [Complex.conj_sum] using hconj
    rw [ite_eq_right hβ, div_eq_zero_iff]
    left
    simpa [stdLinearAddCharPi_apply] using hsumConj

theorem filteredDiagFullJointMass_zero_zero
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 0
      =
    1 / filteredDiagAnswerSize q ℓ := by
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
  rw [filteredDiagFullProofCoeff_zero_answer_eq_ite (q := q) (m := m) (r := r) (ℓ := ℓ) F 0]
  simp [filteredDiagAnswerSize]

theorem filteredDiagFullJointMass_zero_of_zero_answer_ne_zero_freq
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    {β : FilteredDiagQueryFrequency q m r ℓ}
    (hβ : β ≠ 0) :
    filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 β = 0 := by
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
  rw [filteredDiagFullProofCoeff_zero_answer_eq_ite (q := q) (m := m) (r := r) (ℓ := ℓ) F β]
  simp [hβ]

theorem sum_filteredDiagFullJointMass_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    ∑ α : FilteredDiagAnswer q ℓ,
      ∑ β : FilteredDiagQueryFrequency q m r ℓ,
        filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
      =
    1 := by
  unfold filteredDiagFullJointMass
  calc
    ∑ α : FilteredDiagAnswer q ℓ,
        ∑ β : FilteredDiagQueryFrequency q m r ℓ,
          filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
            / filteredDiagAnswerSize q ℓ
      =
    ∑ α : FilteredDiagAnswer q ℓ,
        (∑ β : FilteredDiagQueryFrequency q m r ℓ,
          filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)
            / filteredDiagAnswerSize q ℓ := by
        refine Finset.sum_congr rfl ?_
        intro α hα
        rw [Finset.sum_div]
    _ =
      ∑ α : FilteredDiagAnswer q ℓ, (1 : ℝ) / filteredDiagAnswerSize q ℓ := by
        refine Finset.sum_congr rfl ?_
        intro α hα
        rw [sum_filteredDiagFullProofMassAt_eq_one]
    _ = 1 := by
        rw [Finset.sum_const]
        simp only [nsmul_eq_mul]
        rw [show (Finset.univ.card : ℝ) = filteredDiagAnswerSize q ℓ by
          simp [filteredDiagAnswerSize]]
        have hQ : (filteredDiagAnswerSize q ℓ : ℝ) ≠ 0 := by
          unfold filteredDiagAnswerSize
          exact_mod_cast (pow_ne_zero ℓ (NeZero.ne q))
        field_simp [hQ]

theorem filteredDiagFullJointMass_eq_zero_of_folded
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (hβ : filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β ≠ α) :
    filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α β = 0 := by
  unfold filteredDiagFullJointMass
  simp [filteredDiagFullProofMassAt_eq_zero_of_diagAnswerSum_ne
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α β hβ]

end

end UniqueGames.ConstantRegime
