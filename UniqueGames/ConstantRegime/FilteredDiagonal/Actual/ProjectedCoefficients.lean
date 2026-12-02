import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.QueryProjection

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProjectedCoefficients

Projected forms of the actual proof coefficients.

For a fixed answer frequency `α`, the proof coefficient at tail frequency `y` is exactly the
Fourier coefficient of the projected scalar function `X ↦ ψ(α(F(X)))` against the ambient
character indexed by `y`. This is the clean algebraic form needed for the remaining Parseval step.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem filteredDiagProofCoeff_eq_projected
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y
      =
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      filteredDiagAnswerChar (q := q) α (F X)
        * Complex.conj
            (stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
              (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X) y)) := by
  unfold filteredDiagProofCoeff filteredDiagCavg
  calc
    (↑(Fintype.card (FilteredDiagQuerySpace q m r ℓ)))⁻¹ *
        ∑ X : FilteredDiagQuerySpace q m r ℓ,
          filteredDiagAnswerChar (q := q) α (F X) *
            Complex.conj (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)
      =
    (↑(Fintype.card (FilteredDiagQuerySpace q m r ℓ)))⁻¹ *
        ∑ X : FilteredDiagQuerySpace q m r ℓ,
          filteredDiagAnswerChar (q := q) α (F X) *
            Complex.conj
              (stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
                (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X) y) := by
        congr 1
        refine Finset.sum_congr rfl ?_
        intro X hX
        rw [filteredDiagQueryChar_eq_projectedAddChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X]
    _ =
    (∑ X : FilteredDiagQuerySpace q m r ℓ,
          filteredDiagAnswerChar (q := q) α (F X) *
            Complex.conj
              (stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
                (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X) y)) /
        ↑(Fintype.card (FilteredDiagQuerySpace q m r ℓ)) := by
        rw [div_eq_mul_inv]
        ring

@[simp] theorem filteredDiagProofCoeff_zero_answer
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 y
      =
    filteredDiagCavg (fun _X : FilteredDiagQuerySpace q m r ℓ => (1 : ℂ)) := by
  rw [filteredDiagProofCoeff_eq_projected (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 y]
  refine congrArg filteredDiagCavg ?_
  funext X
  simp [filteredDiagAnswerProjection, filteredDiagAnswerChar_zero]

end

end UniqueGames.ConstantRegime
