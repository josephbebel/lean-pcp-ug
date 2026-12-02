import Mathlib.Analysis.Complex.Basic

/-!
# Short names for complex conjugation and absolute value

Defines `Complex.conj` as an abbreviation of `starRingEnd ℂ` and `Complex.abs z` as an
abbreviation of `‖z‖`, together with their basic algebraic lemmas.
-/

open scoped BigOperators
open scoped ComplexConjugate

/-- Complex conjugation as a ring endomorphism of `ℂ`; an abbreviation of `starRingEnd ℂ`. -/
abbrev Complex.conj : ℂ →+* ℂ := starRingEnd ℂ

@[simp] theorem Complex.conj_mul (z w : ℂ) :
    Complex.conj (z * w) = Complex.conj z * Complex.conj w := by
  simp [Complex.conj]

@[simp] theorem Complex.conj_add (z w : ℂ) :
    Complex.conj (z + w) = Complex.conj z + Complex.conj w := by
  simp [Complex.conj]

@[simp] theorem Complex.conj_sub (z w : ℂ) :
    Complex.conj (z - w) = Complex.conj z - Complex.conj w := by
  simp [sub_eq_add_neg, Complex.conj]

@[simp] theorem Complex.conj_div (z w : ℂ) :
    Complex.conj (z / w) = Complex.conj z / Complex.conj w := by
  simp [div_eq_mul_inv, Complex.conj]

@[simp] theorem Complex.conj_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.conj (Finset.sum s f) = Finset.sum s (fun x => Complex.conj (f x)) := by
  simp [Complex.conj]

@[simp] theorem Complex.conj_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.conj (Finset.prod s f) = Finset.prod s (fun x => Complex.conj (f x)) := by
  simp [Complex.conj]

/-- The complex absolute value `|z|`; an abbreviation of `‖z‖`. -/
noncomputable abbrev Complex.abs (z : ℂ) : ℝ := ‖z‖

theorem Complex.sq_abs (z : ℂ) :
    Complex.abs z ^ (2 : ℕ) = z.re ^ (2 : ℕ) + z.im ^ (2 : ℕ) := by
  change ‖z‖ ^ (2 : ℕ) = z.re ^ (2 : ℕ) + z.im ^ (2 : ℕ)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The real part of a finite sum is the sum of the real parts. -/
theorem Complex.map_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.re (Finset.sum s f) = Finset.sum s (fun x => Complex.re (f x)) := by
  simp only [re_sum]

namespace Complex.abs

@[simp] theorem nonneg (z : ℂ) : 0 ≤ Complex.abs z := by
  exact norm_nonneg z

end Complex.abs
