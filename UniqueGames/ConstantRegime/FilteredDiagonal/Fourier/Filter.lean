import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.CodebookOperator
import Boolean.FiniteGroup.ZModPiOrthogonality

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Filter

The subgroup-filter part of the general filtered-diagonal spectrum.

The ambient frequency space is the function space on `(d - 1)`-tuples of labels. The codebook
sector consists of frequencies supported on diagonal tuples only. Averaging a character over the
orthogonal subgroup of the diagonal codebook is therefore just averaging over the off-diagonal
coordinates, which kills every off-codebook frequency and acts trivially on the codebook sector.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

/-- Tuples of labels of length `r + 1`. This is the coordinate index set of
`(F_q^m)^{⊗ (r + 1)}`. -/
abbrev FilteredDiagTuple (m r : ℕ) := Fin (r + 1) → Fin m

/-- Ambient frequency vectors for the filtered-diagonal gadget. -/
abbrev FilteredDiagAmbient (q m r : ℕ) [NeZero q] := FilteredDiagTuple m r → ZMod q

/-- The diagonal tuple indexed by `i`. -/
def filteredDiagDiagTuple {m r : ℕ} (i : Fin m) : FilteredDiagTuple m r :=
  fun _ => i

/-- A tuple is diagonal if all of its coordinates are equal. -/
def filteredDiagIsDiagTuple {m r : ℕ} (z : FilteredDiagTuple m r) : Prop :=
  ∀ j, z j = z 0

/-- Off-diagonal tuples. -/
abbrev FilteredDiagOffDiagTuple (m r : ℕ) := {z : FilteredDiagTuple m r // ¬ filteredDiagIsDiagTuple z}

local instance instDecidableFilteredDiagIsDiagTuple
    {m r : ℕ} (z : FilteredDiagTuple m r) : Decidable (filteredDiagIsDiagTuple z) := by
  classical
  infer_instance

local instance instFintypeFilteredDiagOffDiagTuple
    (m r : ℕ) : Fintype (FilteredDiagOffDiagTuple m r) := by
  classical
  infer_instance

/-- Predicate saying that an ambient frequency lies in the diagonal codebook sector. -/
def filteredDiagCodebookPred
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) : Prop :=
  ∀ z, ¬ filteredDiagIsDiagTuple z → y z = 0

local instance instDecidableFilteredDiagCodebookPred
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) :
    Decidable (filteredDiagCodebookPred y) := by
  classical
  infer_instance

/-- The coefficient vector on the diagonal codebook basis extracted from an ambient frequency. -/
def filteredDiagDiagCoeff
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) : Fin m → ZMod q :=
  fun i => y (filteredDiagDiagTuple (r := r) i)

/-- The ambient frequency associated to a codebook coefficient vector. -/
def filteredDiagCodebookFreq
    {q m r : ℕ} [NeZero q] (c : Fin m → ZMod q) : FilteredDiagAmbient q m r :=
  fun z => if filteredDiagIsDiagTuple z then c (z 0) else 0

/-- The subgroup-filter coefficient: average of the additive character over the off-diagonal
coordinate subgroup. -/
def filteredDiagFilterCoeff
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) : ℂ :=
  (∑ x : FilteredDiagOffDiagTuple m r → ZMod q,
      stdLinearAddCharPi (q := q) (ι := FilteredDiagOffDiagTuple m r) (fun z => y z.1) x)
    / (Fintype.card (FilteredDiagOffDiagTuple m r → ZMod q) : ℂ)

/-- The full filtered-diagonal spectral coefficient attached to an ambient frequency. -/
def filteredDiagFullCoeff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (y : FilteredDiagAmbient q m r) : ℂ :=
  filteredDiagFilterCoeff (q := q) (m := m) (r := r) y
    *
  filteredDiagCodebookPureCoeff (q := q) (m := m) (n := r) (filteredDiagDiagCoeff y)

theorem filteredDiagIsDiagTuple_diagTuple
    {m r : ℕ} (i : Fin m) :
    filteredDiagIsDiagTuple (filteredDiagDiagTuple (r := r) i) := by
  intro j
  rfl

theorem filteredDiagDiagTuple_eq_of_isDiag
    {m r : ℕ} {z : FilteredDiagTuple m r}
    (hz : filteredDiagIsDiagTuple z) :
    filteredDiagDiagTuple (r := r) (z 0) = z := by
  funext j
  exact (hz j).symm

theorem filteredDiagDiagCoeff_codebookFreq
    {q m r : ℕ} [NeZero q] (c : Fin m → ZMod q) :
    filteredDiagDiagCoeff (q := q) (m := m) (r := r) (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      = c := by
  funext i
  have hdiag : filteredDiagIsDiagTuple (filteredDiagDiagTuple (r := r) i) :=
    filteredDiagIsDiagTuple_diagTuple (m := m) (r := r) i
  simp [filteredDiagDiagCoeff, filteredDiagCodebookFreq, hdiag, filteredDiagDiagTuple]

theorem filteredDiagCodebookPred_iff_offDiagZero
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) :
    filteredDiagCodebookPred (q := q) (m := m) (r := r) y
      ↔
    (fun z : FilteredDiagOffDiagTuple m r => y z.1) = 0 := by
  constructor
  · intro hy
    funext z
    exact hy z.1 z.2
  · intro hy z hz
    have := congrArg (fun f => f ⟨z, hz⟩) hy
    simpa using this

theorem filteredDiagCodebookPred_codebookFreq
    {q m r : ℕ} [NeZero q] (c : Fin m → ZMod q) :
    filteredDiagCodebookPred (q := q) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) := by
  intro z hz
  simp [filteredDiagCodebookFreq, hz]

theorem filteredDiagCodebookFreq_eq_of_pred
    {q m r : ℕ} [NeZero q]
    {y : FilteredDiagAmbient q m r}
    (hy : filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagCodebookFreq (q := q) (m := m) (r := r) (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y) = y := by
  funext z
  by_cases hz : filteredDiagIsDiagTuple z
  · rw [filteredDiagCodebookFreq]
    simp [hz]
    change y (filteredDiagDiagTuple (r := r) (z 0)) = y z
    rw [filteredDiagDiagTuple_eq_of_isDiag (r := r) hz]
  · simp [filteredDiagCodebookFreq, hz, hy z hz]

theorem filteredDiagFilterCoeff_eq_ite
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) :
    filteredDiagFilterCoeff (q := q) (m := m) (r := r) y
      =
    if filteredDiagCodebookPred (q := q) (m := m) (r := r) y then 1 else 0 := by
  classical
  let rOff : FilteredDiagOffDiagTuple m r → ZMod q := fun z => y z.1
  by_cases hOff : rOff = 0
  · have hy : filteredDiagCodebookPred (q := q) (m := m) (r := r) y :=
      (filteredDiagCodebookPred_iff_offDiagZero (q := q) (m := m) (r := r) y).2 hOff
    unfold filteredDiagFilterCoeff
    rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := FilteredDiagOffDiagTuple m r) (r := rOff)]
    simp [hOff, hy]
  · have hy : ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y := by
      intro hy
      exact hOff ((filteredDiagCodebookPred_iff_offDiagZero (q := q) (m := m) (r := r) y).1 hy)
    unfold filteredDiagFilterCoeff
    rw [sum_stdLinearAddCharPi_eq_ite (q := q) (ι := FilteredDiagOffDiagTuple m r) (r := rOff)]
    simp [hOff, hy]

theorem filteredDiagFilterCoeff_eq_one_of_codebookPred
    {q m r : ℕ} [NeZero q]
    {y : FilteredDiagAmbient q m r}
    (hy : filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFilterCoeff (q := q) (m := m) (r := r) y = 1 := by
  rw [filteredDiagFilterCoeff_eq_ite]
  simp [hy]

theorem filteredDiagFilterCoeff_eq_zero_of_not_codebookPred
    {q m r : ℕ} [NeZero q]
    {y : FilteredDiagAmbient q m r}
    (hy : ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFilterCoeff (q := q) (m := m) (r := r) y = 0 := by
  rw [filteredDiagFilterCoeff_eq_ite]
  simp [hy]

theorem filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    {y : FilteredDiagAmbient q m r}
    (hy : filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFullCoeff (q := q) (m := m) (r := r) y
      =
    filteredDiagRawCoeff q (r + 2)
      (filteredDiagCoeffSupport (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y)).card := by
  unfold filteredDiagFullCoeff
  rw [filteredDiagFilterCoeff_eq_one_of_codebookPred (q := q) (m := m) (r := r) hy, one_mul]
  norm_num [filteredDiagCodebookPureCoeff_eq_rawCoeff (q := q) (m := m) (n := r) hq,
    filteredDiagDiagCoeff]

theorem filteredDiagFullCoeff_eq_zero_of_not_codebookPred
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    {y : FilteredDiagAmbient q m r}
    (hy : ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFullCoeff (q := q) (m := m) (r := r) y = 0 := by
  unfold filteredDiagFullCoeff
  rw [filteredDiagFilterCoeff_eq_zero_of_not_codebookPred (q := q) (m := m) (r := r) hy]
  simp

theorem filteredDiagFullCoeff_codebookFreq_eq_rawCoeff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (c : Fin m → ZMod q) :
    filteredDiagFullCoeff (q := q) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      =
    filteredDiagRawCoeff q (r + 2) (filteredDiagCoeffSupport c).card := by
  rw [filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred (q := q) (m := m) (r := r) hq
    (filteredDiagCodebookPred_codebookFreq (q := q) (m := m) (r := r) c)]
  rw [filteredDiagDiagCoeff_codebookFreq]

end

end UniqueGames.ConstantRegime
