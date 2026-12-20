import PCP.MRLowDegree.Degree.Reduction

/-!
# Top homogeneous part of a multivariate polynomial

Lemma 10.2 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
considers a polynomial `Q` of degree `D > d` and the coefficient of `α₀^D` after restricting `Q`
to a sampled three-dimensional subspace. That coefficient is the top homogeneous part of `Q`
evaluated at the sampled base point.

This file proves the algebraic facts used there: the degree-`D` homogeneous part
`homogeneousDegreePart D P`, obtained by keeping the support monomials of total degree `D`, has
total degree at most `D`, and it is nonzero when `D` is the total degree of a nonzero `P`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

open scoped BigOperators

variable {σ R : Type*}

/-- Total degree of a monomial exponent vector. -/
def monomialTotalDegree (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e => e

/--
The homogeneous part of total degree `D`, obtained by retaining only support
monomials of that total degree.
-/
def homogeneousDegreePart [CommSemiring R] [DecidableEq σ]
    (D : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support.filter (fun m => monomialTotalDegree m = D),
    MvPolynomial.monomial m ((P).coeff (m))

theorem homogeneousDegreePart_coeff_of_mem_support_degree
    [CommSemiring R] [DecidableEq σ] {D : ℕ} {P : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ P.support) (hdeg : monomialTotalDegree m = D) :
    ((homogeneousDegreePart D P)).coeff (m) = (P).coeff (m) := by
  classical
  unfold homogeneousDegreePart
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n hn hnm
    have hne : n ≠ m := by
      exact fun h => hnm h
    simp [hne, hne.symm]
  · intro hm_not
    exact False.elim (hm_not (by simp [hm, hdeg]))

theorem homogeneousDegreePart_coeff_eq_zero_of_degree_ne
    [CommSemiring R] [DecidableEq σ] {D : ℕ} {P : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hdeg : monomialTotalDegree m ≠ D) :
    ((homogeneousDegreePart D P)).coeff (m) = 0 := by
  classical
  unfold homogeneousDegreePart
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro n hn
  have hnm : n ≠ m := by
    intro h
    subst n
    exact hdeg (Finset.mem_filter.mp hn).2
  simp [hnm, hnm.symm]

/-- The degree-`D` homogeneous part has total degree at most `D`. -/
theorem homogeneousDegreePart_totalDegree_le
    [CommSemiring R] [DecidableEq σ] (D : ℕ) (P : MvPolynomial σ R) :
    (homogeneousDegreePart D P).totalDegree ≤ D := by
  classical
  unfold homogeneousDegreePart
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have hdeg : monomialTotalDegree m = D := (Finset.mem_filter.mp hm).2
  calc
    (MvPolynomial.monomial m ((P).coeff (m))).totalDegree ≤ monomialTotalDegree m :=
      MvPolynomial.totalDegree_monomial_le m ((P).coeff (m))
    _ = D := hdeg

/--
A polynomial has a support monomial of total degree equal to its total degree,
provided it is nonzero.
-/
theorem exists_mem_support_monomialTotalDegree_eq_totalDegree
    [CommSemiring R] {P : MvPolynomial σ R} (hP : P ≠ 0) :
    ∃ m : σ →₀ ℕ, m ∈ P.support ∧ monomialTotalDegree m = P.totalDegree := by
  classical
  have hcoeff : AddMonoidAlgebra.coeff P ≠ 0 := by
    intro h
    exact hP (AddMonoidAlgebra.coeff_eq_zero.mp h)
  rcases P.support.exists_mem_eq_sup
      (Finsupp.support_nonempty_iff.mpr hcoeff)
      (fun m : σ →₀ ℕ => monomialTotalDegree m) with
    ⟨m, hm, hsup⟩
  refine ⟨m, hm, ?_⟩
  simpa [MvPolynomial.totalDegree, monomialTotalDegree] using hsup.symm

/--
If `D` is the total degree of a nonzero polynomial, then the degree-`D`
homogeneous part is nonzero.
-/
theorem homogeneousDegreePart_ne_zero_of_totalDegree_eq
    [CommSemiring R] [DecidableEq σ] {D : ℕ} {P : MvPolynomial σ R}
    (hP : P ≠ 0) (hD : P.totalDegree = D) :
    homogeneousDegreePart D P ≠ 0 := by
  classical
  rcases exists_mem_support_monomialTotalDegree_eq_totalDegree
      (P := P) hP with
    ⟨m, hm, hmdeg⟩
  have hcoeff :
      ((homogeneousDegreePart D P)).coeff (m) = (P).coeff (m) :=
    homogeneousDegreePart_coeff_of_mem_support_degree
      (D := D) (P := P) hm (by simpa [hD] using hmdeg)
  have hcoeff_ne : (P).coeff (m) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  intro hzero
  have hcoeff_zero : ((homogeneousDegreePart D P)).coeff (m) = 0 := by
    rw [hzero]
    simp
  exact hcoeff_ne (hcoeff.symm.trans hcoeff_zero)

/-- The top homogeneous part of a nonzero polynomial is nonzero. -/
theorem topHomogeneousPart_ne_zero
    [CommSemiring R] [DecidableEq σ] {P : MvPolynomial σ R} (hP : P ≠ 0) :
    homogeneousDegreePart P.totalDegree P ≠ 0 :=
  homogeneousDegreePart_ne_zero_of_totalDegree_eq (P := P) hP rfl

/-- The top homogeneous part has degree bounded by the total degree of `P`. -/
theorem topHomogeneousPart_totalDegree_le
    [CommSemiring R] [DecidableEq σ] (P : MvPolynomial σ R) :
    (homogeneousDegreePart P.totalDegree P).totalDegree ≤ P.totalDegree :=
  homogeneousDegreePart_totalDegree_le P.totalDegree P

end

end
end PCP.MRLowDegree
