import UniqueGames.ConstantRegime.FilteredDiagonal.General.Codebook

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.VerifierObject

Concrete verifier-side objects for the general filtered-diagonal gadget.

This file turns the filtered-diagonal Section 1 prose into actual Lean definitions on
the query-space model:

* rank-one shifts `a ⊗ b`;
* the right-query map induced by a permutation constraint and a sampled tail increment;
* the corresponding honest-codeword evaluation identity.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The rank-one query shift corresponding to `a ⊗ b`. -/
def filteredDiagRankOneShift
    {q m r ℓ : ℕ} [NeZero q]
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    FilteredDiagQuerySpace q m r ℓ :=
  fun z => (b z) • a

/-- The right-query transformation for a unique constraint `σ` and sampled shift `a ⊗ b`. -/
def filteredDiagRightQuery
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    FilteredDiagQuerySpace q m r ℓ :=
  filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ
    (X + filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b)

/-- Equality-test acceptance on one edge query pair. -/
def filteredDiagEdgeAccepts
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) : Prop :=
  Fu X = Fv (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)

instance instDecidableFilteredDiagEdgeAccepts
    {q m r ℓ : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (σ : Equiv.Perm (Fin m))
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    Decidable (filteredDiagEdgeAccepts Fu Fv σ X a b) := by
  classical
  infer_instance

theorem filteredDiagHonestCodeword_rankOneShift
    {q m r ℓ : ℕ} [NeZero q]
    (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i
        (X + filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b)
      =
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i X
      + (b (filteredDiagDiagTuple (r := r) i)) • a := by
  ext j
  simp [filteredDiagHonestCodeword, filteredDiagRankOneShift]

theorem filteredDiagHonestCodeword_rightQuery
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i)
        (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a b)
      =
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i X
      + (b (filteredDiagDiagTuple (r := r) i)) • a := by
  rw [filteredDiagRightQuery]
  rw [filteredDiagHonestCodeword_covariant (q := q) (m := m) (r := r) (ℓ := ℓ) σ i
    (X + filteredDiagRankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) a b)]
  exact filteredDiagHonestCodeword_rankOneShift (q := q) (m := m) (r := r) (ℓ := ℓ) i X a b

theorem filteredDiagHonestCodeword_rightQuery_basisVector
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i)
        (filteredDiagRightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X a
          (filteredDiagBasisVector (q := q) (m := m) (r := r) i))
      =
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i X + a := by
  rw [filteredDiagHonestCodeword_rightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ i X a
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)]
  rw [filteredDiagBasisVector_apply_diag]
  simp

theorem filteredDiagEdgeAccepts_honest_iff
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) (b : FilteredDiagAmbient q m r) :
    filteredDiagEdgeAccepts
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ X a b
      ↔
    (b (filteredDiagDiagTuple (r := r) i)) • a = 0 := by
  unfold filteredDiagEdgeAccepts
  rw [filteredDiagHonestCodeword_rightQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ i X a b]
  constructor
  · intro h
    have hsub :=
      congrArg
        (fun t => t - filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i X)
        h
    simpa using hsub.symm
  · intro h
    rw [h, add_zero]

theorem filteredDiagEdgeAccepts_honest_basisVector_iff
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ)
    (a : FilteredDiagAnswer q ℓ) :
    filteredDiagEdgeAccepts
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ X a (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      ↔
    a = 0 := by
  rw [filteredDiagEdgeAccepts_honest_iff (q := q) (m := m) (r := r) (ℓ := ℓ) σ i X a
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)]
  rw [filteredDiagBasisVector_apply_diag]
  simp

end

end UniqueGames.ConstantRegime
