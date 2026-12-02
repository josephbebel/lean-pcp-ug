import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Filter
import Mathlib.Basic.Complex.Basic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Acceptance

Acceptance coefficients for the general filtered-diagonal operator.

This file is the Fourier-inversion layer above `FilteredDiagonalFilter`. It derives the exact
acceptance coefficient attached to an ambient frequency:

* on the diagonal codebook sector, the coefficient depends only on support size;
* off the codebook sector, the coefficient is uniform.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem filteredDiagCoeffSupport_smul_eq
    {q m : ℕ} [NeZero q] [Fact q.Prime]
    {c : Fin m → ZMod q} {t : ZMod q}
    (ht : t ≠ 0) :
    filteredDiagCoeffSupport (fun i => t * c i) = filteredDiagCoeffSupport c := by
  ext i
  simp [filteredDiagCoeffSupport, ht, mul_eq_zero]

theorem filteredDiagCodebookPred_smul_iff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    {y : FilteredDiagAmbient q m r} {t : ZMod q}
    (ht : t ≠ 0) :
    filteredDiagCodebookPred (q := q) (m := m) (r := r) (t • y)
      ↔
    filteredDiagCodebookPred (q := q) (m := m) (r := r) y := by
  constructor
  · intro h z hz
    have hzero : t * y z = 0 := h z hz
    exact (mul_eq_zero.mp hzero).resolve_left ht
  · intro h z hz
    simp [h z hz]

/-- The equality-test acceptance coefficient extracted from the full Fourier coefficient by
Fourier inversion on `ZMod q`. -/
def filteredDiagFourierAcceptCoeff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (y : FilteredDiagAmbient q m r) : ℂ :=
  (∑ t : ZMod q, filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y))
    / (q : ℂ)

theorem filteredDiagFourierAcceptCoeff_eq_acceptCoeff_of_codebookPred
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    {y : FilteredDiagAmbient q m r}
    (hy : filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFourierAcceptCoeff (q := q) (m := m) (r := r) y
      =
    filteredDiagAcceptCoeff q (r + 2)
      (filteredDiagCoeffSupport (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y)).card := by
  unfold filteredDiagFourierAcceptCoeff
  have hsum :
      ∑ t : ZMod q, filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y)
        =
      1
        + (((q - 1 : ℕ) : ℂ)
            * filteredDiagRawCoeff q (r + 2)
                (filteredDiagCoeffSupport
                  (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y)).card) := by
    classical
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun t : ZMod q => filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y))
      (a := 0) (Finset.mem_univ 0)]
    have hzero :
        filteredDiagFullCoeff (q := q) (m := m) (r := r) ((0 : ZMod q) • y) = 1 := by
      rw [show ((0 : ZMod q) • y) = 0 by
        ext z
        simp]
      rw [filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred (q := q) (m := m) (r := r) hq]
      · simp [filteredDiagDiagCoeff, filteredDiagCoeffSupport, filteredDiagRawCoeff]
      · intro z hz
        simp
    rw [hzero]
    have hconst :
        ∑ t ∈ Finset.erase (Finset.univ : Finset (ZMod q)) 0,
            filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y)
          =
        ∑ t ∈ Finset.erase (Finset.univ : Finset (ZMod q)) 0,
            ((filteredDiagRawCoeff q (r + 2)
              (filteredDiagCoeffSupport
                (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y)).card : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro t htUniv
      have ht : t ≠ 0 := by
        simpa using Finset.mem_erase.mp htUniv
      rw [filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred (q := q) (m := m) (r := r) hq]
      · rw [show
            filteredDiagCoeffSupport
              (filteredDiagDiagCoeff (q := q) (m := m) (r := r) (t • y))
              =
            filteredDiagCoeffSupport
              (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y) by
              apply filteredDiagCoeffSupport_smul_eq (q := q) (m := m)
              simpa [filteredDiagDiagCoeff] using ht]
      ·
        rw [filteredDiagCodebookPred_smul_iff (q := q) (m := m) (r := r) (t := t) ht]
        exact hy
    rw [hconst]
    have hcard :
        (Finset.erase (Finset.univ : Finset (ZMod q)) 0).card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
    ring_nf
  rw [hsum]
  simp [filteredDiagAcceptCoeff]
  have hcast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast]

theorem filteredDiagFourierAcceptCoeff_eq_uniform_of_not_codebookPred
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    {y : FilteredDiagAmbient q m r}
    (hy : ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagFourierAcceptCoeff (q := q) (m := m) (r := r) y = (1 : ℂ) / q := by
  unfold filteredDiagFourierAcceptCoeff
  rw [← Finset.sum_erase_add (s := Finset.univ)
    (f := fun t : ZMod q => filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y))
    (a := 0) (Finset.mem_univ 0)]
  have hzero :
      filteredDiagFullCoeff (q := q) (m := m) (r := r) ((0 : ZMod q) • y) = 1 := by
    rw [show ((0 : ZMod q) • y) = 0 by
      ext z
      simp]
    have hq : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
    rw [filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred (q := q) (m := m) (r := r) hq]
    · simp [filteredDiagDiagCoeff, filteredDiagCoeffSupport, filteredDiagRawCoeff]
    · intro z hz
      simp
  rw [hzero]
  have hsumZero :
      ∑ t ∈ Finset.erase (Finset.univ : Finset (ZMod q)) 0,
          filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y)
        = 0 := by
    refine Finset.sum_eq_zero ?_
    intro t ht
    have ht0 : t ≠ 0 := by
      simpa using (Finset.mem_erase.mp ht).1
    rw [filteredDiagFullCoeff_eq_zero_of_not_codebookPred (q := q) (m := m) (r := r)]
    intro hty
    have := (filteredDiagCodebookPred_smul_iff (q := q) (m := m) (r := r) (t := t) ht0).1 hty
    exact hy this
  rw [show
      ∑ t ∈ Finset.erase (Finset.univ : Finset (ZMod q)) 0,
          filteredDiagFullCoeff (q := q) (m := m) (r := r) (t • y) = 0
      from hsumZero]
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  field_simp [hq0]
  ring

end

end UniqueGames.ConstantRegime
