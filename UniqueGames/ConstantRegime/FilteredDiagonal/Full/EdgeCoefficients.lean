import UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeCharacters
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Parseval

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeCoefficients

Fourier coefficients of proofs precomposed with the verifier right-query map.

This is the full-edge coefficient step toward the acceptance expansion: it identifies how a full
query-frequency coefficient transforms under right-query precomposition.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

lemma filteredDiagPermuteQuery_left_right
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ.symm
        (filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X)
      =
    X := by
  ext z j
  simp [filteredDiagPermuteQuery]

lemma filteredDiagPermuteQuery_right_left
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ
        (filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ.symm X)
      =
    X := by
  ext z j
  simp [filteredDiagPermuteQuery]

/-- The right-query map is a bijection of the full query space for fixed `σ`, `a`, `b`. -/
def filteredDiagRightQueryEquiv
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r) :
    FilteredDiagQuerySpace q m r ℓ ≃ FilteredDiagQuerySpace q m r ℓ where
  toFun := fun X => filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b
  invFun := fun X =>
    filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ.symm X
      - filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b
  left_inv := by
    intro X
    dsimp [filteredDiagRightQuery]
    rw [filteredDiagPermuteQuery_left_right]
    abel
  right_inv := by
    intro X
    dsimp [filteredDiagRightQuery]
    rw [sub_add_cancel, filteredDiagPermuteQuery_right_left]

lemma filteredDiagCavg_rightQuery_complex
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r)
    (f : FilteredDiagQuerySpace q m r ℓ → ℂ) :
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
      f (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))
      =
    filteredDiagCavg f := by
  classical
  unfold filteredDiagCavg
  have hsum :
      (∑ X : FilteredDiagQuerySpace q m r ℓ,
        f (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))
        =
      ∑ X : FilteredDiagQuerySpace q m r ℓ, f X := by
    change
      (∑ X : FilteredDiagQuerySpace q m r ℓ,
        f ((filteredDiagRightQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ) σ a b) X))
        =
      ∑ X : FilteredDiagQuerySpace q m r ℓ, f X
    exact
      (Equiv.sum_comp (filteredDiagRightQueryEquiv (q := q) (m := m) (r := r) (ℓ := ℓ) σ a b)
        (g := f))
  simp [hsum]

theorem filteredDiagFullProofCoeff_precomp_rightQuery
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ)
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ)
        (fun X => F (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))
        α
        (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ)
        (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
          (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a
      *
      filteredDiagFullProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α β := by
  unfold filteredDiagFullProofCoeff
  let c : ℂ :=
    stdLinearAddCharPi (q := q) (ι := Fin ℓ)
      (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a
  let H : FilteredDiagQuerySpace q m r ℓ → ℂ := fun Y =>
    filteredDiagAnswerChar (q := q) α (F Y)
      * Complex.conj (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β Y)
  have hc_unit : c * Complex.conj c = 1 := by
    dsimp [c]
    rw [← AddChar.inv_apply_eq_conj]
    rw [← AddChar.map_neg_eq_inv]
    rw [← AddChar.map_add_eq_mul]
    simp
  have hpoint :
      ∀ X : FilteredDiagQuerySpace q m r ℓ,
        filteredDiagAnswerChar (q := q) α
            (F (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))
          * Complex.conj
              (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
                (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X)
          =
        c * H (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b) := by
    intro X
    have hright :=
      filteredDiagFullQueryChar_rightQuery
        (q := q) (m := m) (r := r) (ℓ := ℓ) σ β X a b
    have hconj :
        Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
              (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X)
          =
        c * Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
              (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)) := by
      calc
        Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
              (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X)
            =
          (c * Complex.conj c)
            * Complex.conj
                (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
                  (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X) := by
            rw [hc_unit]
            ring
        _ =
          c * Complex.conj
            (c *
              filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
                (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X) := by
            rw [Complex.conj_mul]
            ring
        _ =
          c * Complex.conj
            (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
              (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)) := by
            rw [← hright]
    rw [hconj]
    dsimp [H]
    ring
  have hcavg_const :
      filteredDiagCavg (fun Y : FilteredDiagQuerySpace q m r ℓ => c * H Y)
        =
      c * filteredDiagCavg H := by
    unfold filteredDiagCavg
    rw [← Finset.mul_sum]
    ring
  calc
    filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagAnswerChar (q := q) α
            (F (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b))
          * Complex.conj
              (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
                (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X))
        =
      filteredDiagCavg (fun X : FilteredDiagQuerySpace q m r ℓ =>
        c * H (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)) := by
        refine congrArg filteredDiagCavg ?_
        funext X
        exact hpoint X
    _ =
      filteredDiagCavg (fun Y : FilteredDiagQuerySpace q m r ℓ => c * H Y) := by
        rw [filteredDiagCavg_rightQuery_complex (q := q) (m := m) (r := r) (ℓ := ℓ) σ a b
          (fun Y => c * H Y)]
    _ = c * filteredDiagCavg H := hcavg_const
    _ = c * filteredDiagCavg (fun Y : FilteredDiagQuerySpace q m r ℓ =>
        filteredDiagAnswerChar (q := q) α (F Y)
          * Complex.conj
              (filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β Y)) := by
        rfl

end

end UniqueGames.ConstantRegime
