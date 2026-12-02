import UniqueGames.ConstantRegime.FilteredDiagonal.Full.Fourier
import UniqueGames.ConstantRegime.FilteredDiagonal.General.VerifierObject

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeCharacters

Full-query character formulas for the verifier-side right-query map.

These identities isolate the exact effect of the unique-edge permutation and the sampled rank-one
shift on a full query-frequency character.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- Permutation action on full query frequencies induced by a label permutation. -/
def filteredDiagPermuteQueryFrequency
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ) :
    FilteredDiagQueryFrequency q m r ℓ :=
  fun p => β (filteredDiagPermuteTuple (m := m) (r := r) σ p.1, p.2)

/-- The answer-frequency obtained by pairing a full query frequency `β` with an ambient shift `b`
coordinatewise in the tuple variable. -/
def filteredDiagFullAnswerProjection
    {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (b : FilteredDiagAmbient q m r) :
    FilteredDiagAnswer q ℓ :=
  fun j => ∑ z : FilteredDiagTuple m r, β (z, j) * b z

theorem filteredDiagFullQueryChar_rankOneShift
    {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
        (X + filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ)
      (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) β b) a
      *
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β X := by
  unfold filteredDiagFullQueryChar filteredDiagFlattenQuery filteredDiagFullAnswerProjection
    filteredDiagRankOneShift
  rw [show
      (fun p : FilteredDiagTuple m r × Fin ℓ =>
        (X + fun z => (b z) • a) p.1 p.2)
      =
      (fun p : FilteredDiagTuple m r × Fin ℓ => X p.1 p.2)
        + (fun p : FilteredDiagTuple m r × Fin ℓ => b p.1 * a p.2) by
        funext p
        simp [smul_eq_mul]]
  rw [AddChar.map_add_eq_mul]
  have hshiftChar :
      stdLinearAddCharPi (q := q) (ι := FilteredDiagTuple m r × Fin ℓ) β
          (fun p : FilteredDiagTuple m r × Fin ℓ => b p.1 * a p.2)
        =
      stdLinearAddCharPi (q := q) (ι := Fin ℓ)
        (fun j => ∑ z : FilteredDiagTuple m r, β (z, j) * b z) a := by
    simp only [stdLinearAddCharPi_apply]
    calc
      (∏ p : FilteredDiagTuple m r × Fin ℓ,
          ZMod.stdAddChar (N := q) (β p * (b p.1 * a p.2)))
        =
      ∏ z : FilteredDiagTuple m r,
        ∏ j : Fin ℓ, ZMod.stdAddChar (N := q) ((β (z, j) * b z) * a j) := by
          simp [Fintype.prod_prod_type, mul_assoc, mul_comm]
      _ =
      ∏ j : Fin ℓ,
        ZMod.stdAddChar (N := q) ((∑ z : FilteredDiagTuple m r, β (z, j) * b z) * a j) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hcharSum (s : Finset (FilteredDiagTuple m r)) :
              ZMod.stdAddChar (N := q)
                  (∑ z ∈ s, (β (z, j) * b z) * a j)
                =
              ∏ z ∈ s, ZMod.stdAddChar (N := q) ((β (z, j) * b z) * a j) := by
            classical
            induction s using Finset.induction_on with
            | empty =>
                simp
            | insert z s hzs ih =>
                rw [Finset.sum_insert hzs, Finset.prod_insert hzs]
                rw [AddChar.map_add_eq_mul]
                rw [ih]
          simpa [Finset.sum_mul, mul_assoc] using (hcharSum Finset.univ).symm
      _ = _ := by
          rfl
  rw [hshiftChar]
  ring

theorem filteredDiagFullQueryChar_permuteQuery
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
        (filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X)
      =
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
      (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X := by
  unfold filteredDiagFullQueryChar filteredDiagFlattenQuery filteredDiagPermuteQuery
    filteredDiagPermuteQueryFrequency
  simp only [stdLinearAddCharPi_apply]
  calc
    ∏ p : FilteredDiagTuple m r × Fin ℓ,
        ZMod.stdAddChar (N := q) (β p * X (fun j => σ.symm (p.1 j)) p.2)
      =
    ∏ z : FilteredDiagTuple m r,
      ∏ j : Fin ℓ, ZMod.stdAddChar (N := q) (β (filteredDiagPermuteTuple (m := m) (r := r) σ z, j) * X z j) := by
        classical
        let e : (FilteredDiagTuple m r × Fin ℓ) ≃ (FilteredDiagTuple m r × Fin ℓ) :=
          { toFun := fun p => (fun j => σ (p.1 j), p.2)
            invFun := fun p => (fun j => σ.symm (p.1 j), p.2)
            left_inv := by
              intro p
              ext <;> simp
            right_inv := by
              intro p
              ext <;> simp }
        let g : FilteredDiagTuple m r × Fin ℓ → ℂ := fun p =>
          ZMod.stdAddChar (N := q)
            (β p * X (fun j => σ.symm (p.1 j)) p.2)
        calc
          ∏ p : FilteredDiagTuple m r × Fin ℓ,
              ZMod.stdAddChar (N := q) (β p * X (fun j => σ.symm (p.1 j)) p.2)
              =
            ∏ z : FilteredDiagTuple m r,
              ∏ j : Fin ℓ,
                ZMod.stdAddChar (N := q) (β (fun k => σ (z k), j) * X z j) := by
              simpa [g, e, Fintype.prod_prod_type] using
                (Equiv.prod_comp e (g := g)).symm
          _ =
            ∏ z : FilteredDiagTuple m r,
              ∏ j : Fin ℓ,
                ZMod.stdAddChar (N := q)
                  (β (filteredDiagPermuteTuple (m := m) (r := r) σ z, j) * X z j) := by
              rfl
    _ = _ := by
        simpa using
          (Fintype.prod_prod_type'
            (fun z : FilteredDiagTuple m r => fun j : Fin ℓ =>
              ZMod.stdAddChar (N := q)
                (β (filteredDiagPermuteTuple (m := m) (r := r) σ z, j) * X z j))).symm

theorem filteredDiagFullAnswerProjection_permute
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
      (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b
      =
    filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ) β
      (fun z => b (fun j => σ.symm (z j))) := by
  funext j
  unfold filteredDiagFullAnswerProjection filteredDiagPermuteQueryFrequency filteredDiagPermuteTuple
  classical
  let e : FilteredDiagTuple m r ≃ FilteredDiagTuple m r :=
    { toFun := fun z j' => σ.symm (z j')
      invFun := fun z j' => σ (z j')
      left_inv := by intro z; funext j'; simp
      right_inv := by intro z; funext j'; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl ?_
  intro z hz
  simp [e, mul_comm]

theorem filteredDiagFullQueryChar_rightQuery
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (β : FilteredDiagQueryFrequency q m r ℓ)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) β
        (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ)
      (filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) b) a
      *
    filteredDiagFullQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ)
      (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X := by
  rw [filteredDiagRightQuery]
  rw [filteredDiagFullQueryChar_permuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ β
    (X + filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b)]
  rw [filteredDiagFullQueryChar_rankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ)
    (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ β) X a b]

end

end UniqueGames.ConstantRegime
