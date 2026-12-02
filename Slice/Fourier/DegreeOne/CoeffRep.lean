import Slice.Fourier.DegreeOne.CenteredEigen

/-!
# Coefficients of degree-one functions

Every element of `degreeSubspace m k 1` is a linear combination of the centered coordinate
indicators (`degreeSubspace_one_coeff_rep`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)


/-- Any element of `degreeSubspace m k 1` is a linear combination of centered indicators. -/
lemma degreeSubspace_one_coeff_rep (m k : ℕ) (g : Slice m k → ℝ) (hg : g ∈ degreeSubspace m k 1) :
    ∃ coeffs : Fin m → ℝ, g = fun S => ∑ i : Fin m, coeffs i * centeredCoordIndicator i S := by
  rw [degreeSubspace_one_eq] at hg
  induction hg using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨i, hh_eq⟩ := hh
    use fun j => if j = i then 1 else 0
    rw [← hh_eq]
    ext S
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hji; simp only [hji, ↓reduceIte, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | zero =>
    use fun _ => 0
    ext S
    simp only [zero_mul, Finset.sum_const_zero, Pi.zero_apply]
  | add x y _ _ ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx
    obtain ⟨cy, hcy⟩ := ihy
    use fun i => cx i + cy i
    ext S
    simp only [Pi.add_apply, hcx, hcy, add_mul, Finset.sum_add_distrib]
  | smul a x _ ihx =>
    obtain ⟨cx, hcx⟩ := ihx
    use fun i => a * cx i
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, hcx]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring


end EigenspaceDimension

end Slice.Fourier
