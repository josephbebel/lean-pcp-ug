import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Filter
import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Basic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Codebook

Concrete general `q,d` codebook objects for the filtered-diagonal note.

This file formalizes filtered-diagonal Sections 1 and 2 at the level of the actual
function-space model:

* diagonal codebook basis vectors in the ambient tuple space;
* the folding shift corresponding to `a ⊗ u_0`;
* the permutation action supporting unique constraints;
* honest codewords and their folded/covariant behavior.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instDecidableFilteredDiagIsDiagTupleCodebook
    {m r : ℕ} (z : FilteredDiagTuple m r) : Decidable (filteredDiagIsDiagTuple z) := by
  classical
  infer_instance

/-- The answer alphabet `A = F_q^ℓ`. -/
abbrev FilteredDiagAnswer (q ℓ : ℕ) [NeZero q] := Fin ℓ → ZMod q

/-- The verifier query domain `A ⊗ W`, represented as `W → A` in the finite function model. -/
abbrev FilteredDiagQuerySpace (q m r ℓ : ℕ) [NeZero q] :=
  FilteredDiagTuple m r → FilteredDiagAnswer q ℓ

/-- The diagonal codebook basis vector `y_i`. -/
def filteredDiagBasisVector
    {q m r : ℕ} [NeZero q] (i : Fin m) : FilteredDiagAmbient q m r :=
  filteredDiagCodebookFreq (q := q) (m := m) (r := r)
    (filteredDiagSingletonCoeff (q := q) (m := m) i)

/-- The folding vector `u_0 = y_1 + ... + y_m`, represented as the indicator of diagonal tuples. -/
def filteredDiagFoldingVector
    {q m r : ℕ} [NeZero q] : FilteredDiagAmbient q m r :=
  filteredDiagCodebookFreq (q := q) (m := m) (r := r) (fun _ => 1)

/-- The rank-one shift `a ⊗ u_0`, represented in the query-space model. -/
def filteredDiagShift
    {q m r ℓ : ℕ} [NeZero q] (a : FilteredDiagAnswer q ℓ) :
    FilteredDiagQuerySpace q m r ℓ := by
  classical
  exact fun z => if filteredDiagIsDiagTuple z then a else 0

/-- Tuple permutation corresponding to a unique constraint `σ`. -/
def filteredDiagPermuteTuple
    {m r : ℕ} (σ : Equiv.Perm (Fin m)) :
    FilteredDiagTuple m r → FilteredDiagTuple m r :=
  fun z j => σ (z j)

/-- Query-space permutation induced by `σ`, using `σ⁻¹` on tuple coordinates so that honest
labels transform covariantly. -/
def filteredDiagPermuteQuery
    {q m r ℓ : ℕ} [NeZero q] (σ : Equiv.Perm (Fin m)) :
    FilteredDiagQuerySpace q m r ℓ → FilteredDiagQuerySpace q m r ℓ :=
  fun X z => X (fun j => σ.symm (z j))

/-- Honest codeword for label `i`: evaluate the query tensor at `y_i`. -/
def filteredDiagHonestCodeword
    {q m r ℓ : ℕ} [NeZero q] (i : Fin m) :
    FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ :=
  fun X => X (filteredDiagDiagTuple (r := r) i)

/-- Folded-proof predicate in the query-space model. -/
def filteredDiagFoldedProof
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) : Prop :=
  ∀ X a, F (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a) = F X + a

theorem filteredDiagBasisVector_apply_diag
    {q m r : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagBasisVector (q := q) (m := m) (r := r) i
      (filteredDiagDiagTuple (r := r) i) = 1 := by
  classical
  have hdiag : filteredDiagIsDiagTuple (filteredDiagDiagTuple (r := r) i) :=
    filteredDiagIsDiagTuple_diagTuple (m := m) (r := r) i
  simp [filteredDiagBasisVector, filteredDiagCodebookFreq, filteredDiagSingletonCoeff,
    filteredDiagDiagTuple, hdiag]

theorem filteredDiagBasisVector_apply_diag_ne
    {q m r : ℕ} [NeZero q] {i j : Fin m} (hij : j ≠ i) :
    filteredDiagBasisVector (q := q) (m := m) (r := r) i
      (filteredDiagDiagTuple (r := r) j) = 0 := by
  classical
  have hdiag : filteredDiagIsDiagTuple (filteredDiagDiagTuple (r := r) j) :=
    filteredDiagIsDiagTuple_diagTuple (m := m) (r := r) j
  simp [filteredDiagBasisVector, filteredDiagCodebookFreq, filteredDiagSingletonCoeff,
    filteredDiagDiagTuple, hdiag, hij]

theorem filteredDiagFoldingVector_apply_diag
    {q m r : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagFoldingVector (q := q) (m := m) (r := r)
      (filteredDiagDiagTuple (r := r) i) = 1 := by
  classical
  simp [filteredDiagFoldingVector, filteredDiagCodebookFreq, filteredDiagIsDiagTuple_diagTuple]

theorem filteredDiagShift_apply_diag
    {q m r ℓ : ℕ} [NeZero q]
    (a : FilteredDiagAnswer q ℓ) (i : Fin m) :
    filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a
      (filteredDiagDiagTuple (r := r) i) = a := by
  classical
  have hdiag : filteredDiagIsDiagTuple (filteredDiagDiagTuple (r := r) i) :=
    filteredDiagIsDiagTuple_diagTuple (m := m) (r := r) i
  ext j
  simp [filteredDiagShift, hdiag]

theorem filteredDiagShift_apply_offDiag
    {q m r ℓ : ℕ} [NeZero q]
    (a : FilteredDiagAnswer q ℓ) {z : FilteredDiagTuple m r}
    (hz : ¬ filteredDiagIsDiagTuple z) :
    filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a z = 0 := by
  classical
  ext j
  simp [filteredDiagShift, hz]

theorem filteredDiagHonestCodeword_folded
    {q m r ℓ : ℕ} [NeZero q]
    (i : Fin m) :
    filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ)
      (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i) := by
  intro X a
  ext j
  simp [filteredDiagHonestCodeword, filteredDiagShift_apply_diag]

theorem filteredDiagPermuteTuple_diag
    {m r : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagPermuteTuple (m := m) (r := r) σ (filteredDiagDiagTuple (r := r) i)
      =
    filteredDiagDiagTuple (r := r) (σ i) := by
  funext j
  simp [filteredDiagPermuteTuple, filteredDiagDiagTuple]

theorem filteredDiagHonestCodeword_covariant
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (i : Fin m) (X : FilteredDiagQuerySpace q m r ℓ) :
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i)
        (filteredDiagPermuteQuery (q := q) (m := m) (r := r) (ℓ := ℓ) σ X)
      =
    filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i X := by
  have hdiag : (fun _ : Fin (r + 1) => i) = filteredDiagDiagTuple (r := r) i := by
    funext j
    simp [filteredDiagDiagTuple]
  ext j
  simp [filteredDiagHonestCodeword, filteredDiagPermuteQuery, filteredDiagDiagTuple, hdiag]

end

end UniqueGames.ConstantRegime
