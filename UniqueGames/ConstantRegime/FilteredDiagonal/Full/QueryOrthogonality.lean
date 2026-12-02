import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Fourier

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.QueryOrthogonality

Orthogonality of the full query-space characters.

This is the full-query step toward the remaining Parseval theorem: when we average over all full
query frequencies `β`, the characters collapse to an equality test on the underlying query-space
points.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- Reconstruct a query-space point from its flattened coordinates. -/
def filteredDiagUnflattenQuery
    {q m r ℓ : ℕ} [NeZero q]
    (f : FilteredDiagTuple m r × Fin ℓ → ZMod q) :
    FilteredDiagQuerySpace q m r ℓ :=
  fun z j => f (z, j)

@[simp] theorem filteredDiagUnflatten_flatten
    {q m r ℓ : ℕ} [NeZero q]
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagUnflattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X)
      =
    X := by
  funext z j
  rfl

@[simp] theorem filteredDiagFlatten_unflatten
    {q m r ℓ : ℕ} [NeZero q]
    (f : FilteredDiagTuple m r × Fin ℓ → ZMod q) :
    filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagUnflattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) f)
      =
    f := by
  funext p
  rcases p with ⟨z, j⟩
  rfl

/-- Equivalence between the query-space representation and its flattened coordinate form. -/
def filteredDiagFlattenQueryEquiv
    {q m r ℓ : ℕ} [NeZero q] :
    FilteredDiagQuerySpace q m r ℓ ≃ (FilteredDiagTuple m r × Fin ℓ → ZMod q) where
  toFun := filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ)
  invFun := filteredDiagUnflattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ)
  left_inv := filteredDiagUnflatten_flatten (q := q) (m := m) (r := r) (ℓ := ℓ)
  right_inv := filteredDiagFlatten_unflatten (q := q) (m := m) (r := r) (ℓ := ℓ)

theorem filteredDiagCavg_fullQueryChar_mul_conj_eq_indicator
    {q m r ℓ : ℕ} [NeZero q]
    (X X' : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagCavg (fun β : FilteredDiagQueryFrequency q m r ℓ =>
      filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
        * Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X'))
      =
    if X = X' then (1 : ℂ) else 0 := by
  rw [show (fun β : FilteredDiagQueryFrequency q m r ℓ =>
      filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X
        * Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X'))
      =
    fun β : FilteredDiagQueryFrequency q m r ℓ =>
      stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ)
        (filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X
          - filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X') β by
      funext β
      rw [show Complex.conj
          (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X')
            =
          ((filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X'))⁻¹ by
            unfold filteredDiagFullQueryChar filteredDiagFlattenQuery
            rw [← AddChar.inv_apply_eq_conj]]
      unfold filteredDiagFullQueryChar filteredDiagFlattenQuery
      rw [stdLinearAddCharPi_apply_comm'
        (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β (fun p => X p.1 p.2)]
      rw [stdLinearAddCharPi_apply_comm'
        (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β (fun p => X' p.1 p.2)]
      rw [← div_eq_mul_inv]
      rw [← stdLinearAddCharPi_sub_apply'
        (q := q) (ι := FilteredDiagTuple m r × Fin ℓ)
        (fun p : FilteredDiagTuple m r × Fin ℓ => X p.1 p.2)
        (fun p : FilteredDiagTuple m r × Fin ℓ => X' p.1 p.2) β]]
  unfold filteredDiagCavg
  rw [sum_stdLinearAddCharPi_eq_ite
    (q := q) (ι := FilteredDiagTuple m r × Fin ℓ)
    (filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X
      - filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X')]
  by_cases hXX' : X = X'
  · simp [hXX']
  · have hsub :
        filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X
          - filteredDiagFlattenQuery (q := q) (m := m) (r := r) (ℓ := ℓ) X' ≠ 0 := by
      intro hzero
      apply hXX'
      apply (filteredDiagFlattenQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ)).injective
      exact sub_eq_zero.mp hzero
    simp [hXX', hsub]

end

end UniqueGames.ConstantRegime
