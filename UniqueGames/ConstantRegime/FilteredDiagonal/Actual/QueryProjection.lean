import UniqueGames.ConstantRegime.FilteredDiagonal.General.Averages
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Characters
import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Profiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.QueryProjection

Projection identities for query characters.

For a fixed answer frequency `α`, the ambient query characters indexed by tail frequencies `y`
are exactly the additive characters of the projected query
`z ↦ ∑ j, α_j X(z,j)`. Averaging over all tail frequencies therefore collapses to equality of
those projections.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- Projection of a query-space point onto ambient coordinates using an answer frequency `α`. -/
def filteredDiagAnswerProjection
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (X : FilteredDiagQuerySpace q m r ℓ) :
    FilteredDiagAmbient q m r :=
  fun z => ∑ j : Fin ℓ, α j * X z j

theorem filteredDiagQueryChar_eq_projectedAddChar
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r)
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X
      =
    stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
      (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X) y := by
  unfold filteredDiagQueryChar filteredDiagFlattenQuery filteredDiagQueryCharCoeff
    filteredDiagAnswerProjection
  simp only [stdLinearAddCharPi_apply]
  calc
    ∏ p : FilteredDiagTuple m r × Fin ℓ,
        ZMod.stdAddChar (N := q) ((y p.1 * α p.2) * X p.1 p.2)
      =
    ∏ z : FilteredDiagTuple m r,
        ∏ j : Fin ℓ, ZMod.stdAddChar (N := q) ((y z * α j) * X z j) := by
          simp [Fintype.prod_prod_type]
    _ =
    ∏ z : FilteredDiagTuple m r,
        ZMod.stdAddChar (N := q) (∑ j : Fin ℓ, (y z * α j) * X z j) := by
          refine Finset.prod_congr rfl ?_
          intro z hz
          have hcharSum (s : Finset (Fin ℓ)) :
              ZMod.stdAddChar (N := q)
                  (∑ j ∈ s, (y z * α j) * X z j)
                =
              ∏ j ∈ s, ZMod.stdAddChar (N := q) ((y z * α j) * X z j) := by
            classical
            induction s using Finset.induction_on with
            | empty =>
                simp
            | insert j s hjs ih =>
                rw [Finset.sum_insert hjs, Finset.prod_insert hjs]
                rw [AddChar.map_add_eq_mul]
                rw [ih]
          simpa using (hcharSum Finset.univ).symm
    _ =
    ∏ z : FilteredDiagTuple m r,
        ZMod.stdAddChar (N := q) ((∑ j : Fin ℓ, α j * X z j) * y z) := by
          refine Finset.prod_congr rfl ?_
          intro z hz
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = _ := by
          simp [mul_comm]

theorem filteredDiagCavg_queryChar_mul_conj_eq_indicator_projection
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ)
    (X X' : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagCavg (fun y : FilteredDiagAmbient q m r =>
      filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X
        * Complex.conj
            (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X'))
      =
    if filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X
        =
       filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X'
    then (1 : ℂ) else 0 := by
  rw [show (fun y : FilteredDiagAmbient q m r =>
      filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X
        * Complex.conj
            (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X'))
      =
    fun y : FilteredDiagAmbient q m r =>
      stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
          (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X
            - filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X') y by
      funext y
      rw [filteredDiagQueryChar_eq_projectedAddChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X]
      rw [filteredDiagQueryChar_eq_projectedAddChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X']
      rw [show Complex.conj
          (stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
            (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X') y)
            =
          ((stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r)
            (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X')) y)⁻¹ by
            rw [← AddChar.inv_apply_eq_conj]]
      rw [← div_eq_mul_inv]
      rw [← stdLinearAddCharPi_sub_apply'
        (q := q) (ι := FilteredDiagTuple m r)
        (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X)
        (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X') y]]
  unfold filteredDiagCavg
  rw [sum_stdLinearAddCharPi_eq_ite
    (q := q) (ι := FilteredDiagTuple m r)
    (filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X
      - filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X')]
  by_cases hproj :
      filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X
        =
      filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X'
  · simp [hproj]
  · have hsub :
        filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X
          - filteredDiagAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) α X' ≠ 0 := by
      intro hzero
      exact hproj (sub_eq_zero.mp hzero)
    simp [hproj, hsub]

end

end UniqueGames.ConstantRegime
