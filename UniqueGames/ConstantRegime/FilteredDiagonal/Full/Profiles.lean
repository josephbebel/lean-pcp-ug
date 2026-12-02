import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Parseval

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.Profiles

Actual full-frequency mass profiles for folded proofs.

For a fixed nonzero answer frequency `α`, the full query-frequency coefficients of a folded proof
already form an honest probability distribution on the affine hyperplane
`filteredDiagFullDiagAnswerSum β = α`. This is the clean exact normalization/support object behind
the remaining filtered-diagonal acceptance expansion.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Full-frequency mass at fixed answer frequency `α`. -/
def filteredDiagFullProofMassAt
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) : ℝ :=
  Complex.normSq
    (filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β)

theorem filteredDiagFullProofMassAt_nonneg
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    0 ≤ filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β := by
  unfold filteredDiagFullProofMassAt
  exact Complex.normSq_nonneg _

theorem sum_filteredDiagFullProofMassAt_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β : FilteredDiagQueryFrequency q m r ℓ,
      filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
      =
    1 := by
  exact sum_normSq_filteredDiagFullProofCoeff_eq_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) F α

theorem filteredDiagFullProofMassAt_eq_zero_of_diagAnswerSum_ne
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (hβ : filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β ≠ α) :
    filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β = 0 := by
  unfold filteredDiagFullProofMassAt
  simp [filteredDiagFullProofCoeff_eq_zero_of_diagAnswerSum_ne
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α β hβ]

theorem sum_filteredDiagFullProofMassAt_eq_one_on_diagAnswerSum
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ) :
    ∑ β ∈ Finset.univ.filter
        (fun β : FilteredDiagQueryFrequency q m r ℓ =>
          filteredDiagFullDiagAnswerSum (q := q) (m := m) (r := r) (ℓ := ℓ) β = α),
      filteredDiagFullProofMassAt (q := q) (m := m) (r := r) (ℓ := ℓ) F α β
      =
    1 := by
  exact sum_normSq_filteredDiagFullProofCoeff_eq_one_on_diagAnswerSum
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α

end

end UniqueGames.ConstantRegime
