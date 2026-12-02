import UniqueGames.ConstantRegime.FilteredDiagonal.General.Characters
import Boolean.FiniteGroup.Basic
import ForMathlib.Analysis.Complex.ConjAbsCompat
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.FourierProfiles

Fourier-profile objects for folded proofs in the general filtered-diagonal verifier.

This file starts the missing end-to-end Fourier expansion layer from
the filtered-diagonal route by defining the actual nonconstant Fourier coefficients and ambient
mass profile attached to a proof. The expansion/certificate theorems are still separate, but these
definitions are the concrete objects they must be built from.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped ComplexConjugate

noncomputable section

/-- The answer-space additive character indexed by `α`. -/
def filteredDiagAnswerChar
    {q ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) : FilteredDiagAnswer q ℓ → ℂ :=
  stdLinearAddCharPi (q := q) (ι := Fin ℓ) α

/-- The Fourier coefficient of a proof on answer frequency `α` and tail frequency `y`. -/
def filteredDiagProofCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r) : ℂ :=
  (Fintype.card (FilteredDiagQuerySpace q m r ℓ) : ℂ)⁻¹ *
    ∑ X : FilteredDiagQuerySpace q m r ℓ,
      filteredDiagAnswerChar (q := q) α (F X)
        * conj (filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X)

/-- The nonconstant Fourier mass of a proof on one ambient tail frequency, obtained by summing the
squared norms of all nonzero answer-frequency coefficients. -/
def filteredDiagProofMass
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) : ℝ :=
  ∑ α ∈ Finset.univ.erase 0,
    Complex.normSq (filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y)

@[simp] theorem filteredDiagAnswerChar_zero
    {q ℓ : ℕ} [NeZero q] :
    filteredDiagAnswerChar (q := q) (ℓ := ℓ) 0 = 1 := by
  ext a
  simp [filteredDiagAnswerChar]

theorem filteredDiagProofMass_nonneg
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    0 ≤ filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y := by
  unfold filteredDiagProofMass
  exact Finset.sum_nonneg (fun α hα => Complex.normSq_nonneg _)

theorem filteredDiagProofMass_eq_zero_of_allCoeff_zero
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r)
    (hzero :
      ∀ α : FilteredDiagAnswer q ℓ, α ≠ 0 →
        filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α y = 0) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y = 0 := by
  unfold filteredDiagProofMass
  refine Finset.sum_eq_zero ?_
  intro α hα
  have hα0 : α ≠ 0 := by
    exact Finset.mem_erase.mp hα |>.1
  simp [hzero α hα0]

end

end UniqueGames.ConstantRegime
