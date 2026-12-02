import PCP.MRLowDegree.Degree.TopHomogeneousPart

/-!
# Top homogeneous coefficients on a line

This file proves the one-variable algebraic fact behind the degree reduction in Lemma 10.2 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.  If a global
polynomial `P` is restricted to the line `t ↦ t z`, then the coefficient of `t^D` is the
degree-`D` homogeneous part of `P` evaluated at `z`
(`coeff_lineRestrictionPolynomial_eq_eval_homogeneousDegreePart`).  Consequently, if the
restriction has degree below `deg P`, the top homogeneous part of `P` vanishes at `z`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ}

/-- The one-variable line substitution `xᵢ ↦ zᵢ X`. -/
def lineCoordinatePolynomial (z : Fin n → F) (i : Fin n) : Polynomial F :=
  Polynomial.C (z i) * Polynomial.X

/-- Restrict a multivariate polynomial to the line `t ↦ t z`. -/
def lineRestrictionPolynomial
    (z : Fin n → F) (P : MvPolynomial (Fin n) F) : Polynomial F :=
  MvPolynomial.aeval (lineCoordinatePolynomial z) P

/--
Product of substituted monomial factors along a line.  A monomial with
exponent vector `m` becomes
`(∏ zᵢ ^ mᵢ) X^(|m|)`.
-/
theorem finsupp_prod_lineCoordinatePolynomial_pow
    (z : Fin n → F) (m : Fin n →₀ ℕ) :
    (m.prod fun i k => lineCoordinatePolynomial z i ^ k) =
      Polynomial.C (m.prod fun i k => z i ^ k) *
        Polynomial.X ^ monomialTotalDegree m := by
  classical
  unfold lineCoordinatePolynomial monomialTotalDegree
  change (∏ i ∈ m.support, (Polynomial.C (z i) * Polynomial.X) ^ m i) =
    Polynomial.C (∏ i ∈ m.support, z i ^ m i) *
      Polynomial.X ^ (∑ i ∈ m.support, m i)
  simp only [mul_pow, ← Polynomial.C_pow]
  rw [Finset.prod_mul_distrib]
  rw [← map_prod Polynomial.C]
  rw [Finset.prod_pow_eq_pow_sum]

/--
The coefficient of a line-restricted monomial is concentrated in its total
degree.
-/
theorem coeff_aeval_lineCoordinatePolynomial_monomial
    (z : Fin n → F) (m : Fin n →₀ ℕ) (c : F) (D : ℕ) :
    (MvPolynomial.aeval (lineCoordinatePolynomial z) (MvPolynomial.monomial m c)).coeff D =
      if D = monomialTotalDegree m then
        c * m.prod fun i k => z i ^ k
      else 0 := by
  classical
  rw [MvPolynomial.aeval_monomial]
  rw [finsupp_prod_lineCoordinatePolynomial_pow]
  change (Polynomial.C c * (Polynomial.C (m.prod fun i k => z i ^ k) *
      Polynomial.X ^ monomialTotalDegree m)).coeff D =
      if D = monomialTotalDegree m then
        c * m.prod (fun i k => z i ^ k)
      else 0
  rw [← mul_assoc, ← Polynomial.C_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

/--
The top-line coefficient identity: the `t^D` coefficient of `P(t z)` is the
degree-`D` homogeneous part of `P` evaluated at `z`.
-/
theorem coeff_lineRestrictionPolynomial_eq_eval_homogeneousDegreePart
    (z : Fin n → F) (P : MvPolynomial (Fin n) F) (D : ℕ) :
    (lineRestrictionPolynomial z P).coeff D =
      MvPolynomial.eval z (homogeneousDegreePart D P) := by
  classical
  unfold lineRestrictionPolynomial homogeneousDegreePart
  calc
    (MvPolynomial.aeval (lineCoordinatePolynomial z) P).coeff D
        =
      (MvPolynomial.aeval (lineCoordinatePolynomial z)
          (∑ m ∈ P.support,
            MvPolynomial.monomial m (P.coeff m))).coeff D := by
          rw [← MvPolynomial.as_sum P]
    _ =
      (∑ m ∈ P.support,
          MvPolynomial.aeval (lineCoordinatePolynomial z)
            (MvPolynomial.monomial m (P.coeff m))).coeff D := by
          rw [MvPolynomial.aeval_sum]
    _ =
      ∑ m ∈ P.support,
        if D = monomialTotalDegree m then
          (P).coeff (m) * m.prod fun i k => z i ^ k
        else 0 := by
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_congr rfl
          intro m hm
          exact coeff_aeval_lineCoordinatePolynomial_monomial z m
            ((P).coeff (m)) D
    _ =
      ∑ m ∈ P.support.filter (fun m => monomialTotalDegree m = D),
        (P).coeff (m) * m.prod fun i k => z i ^ k := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hdeg : monomialTotalDegree m = D
          · simp [hdeg]
          · have hD : D ≠ monomialTotalDegree m := fun h => hdeg h.symm
            simp [hdeg, hD]
    _ =
      MvPolynomial.eval z
        (∑ m ∈ P.support.filter (fun m => monomialTotalDegree m = D),
          MvPolynomial.monomial m ((P).coeff (m))) := by
          rw [MvPolynomial.eval_sum]
          apply Finset.sum_congr rfl
          intro m hm
          rw [MvPolynomial.eval_monomial]

/--
If the restriction of `P` to the radial line through `z` has degree below
`D`, then the degree-`D` homogeneous part of `P` vanishes at `z`.
-/
theorem eval_homogeneousDegreePart_eq_zero_of_lineRestriction_natDegree_lt
    (z : Fin n → F) (P : MvPolynomial (Fin n) F) {D : ℕ}
    (hdeg : (lineRestrictionPolynomial z P).natDegree < D) :
    MvPolynomial.eval z (homogeneousDegreePart D P) = 0 := by
  rw [← coeff_lineRestrictionPolynomial_eq_eval_homogeneousDegreePart z P D]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

/--
If the restriction of `P` to the line through `z` has degree at most `d`, every homogeneous
part of `P` of degree `D > d` vanishes at `z`.
-/
theorem eval_homogeneousDegreePart_eq_zero_of_lineRestriction_natDegree_le
    (z : Fin n → F) (P : MvPolynomial (Fin n) F) {d D : ℕ}
    (hdeg : (lineRestrictionPolynomial z P).natDegree ≤ d) (hdD : d < D) :
    MvPolynomial.eval z (homogeneousDegreePart D P) = 0 :=
  eval_homogeneousDegreePart_eq_zero_of_lineRestriction_natDegree_lt z P
    (lt_of_le_of_lt hdeg hdD)

/--
If the restriction of `P` to the line `t ↦ t z` has degree at most `d < deg P`, then the top
homogeneous part of `P` vanishes at `z`.
-/
theorem topHomogeneous_eval_eq_zero_of_lineRestriction_natDegree_le
    (z : Fin n → F) (P : MvPolynomial (Fin n) F) {d : ℕ}
    (hdeg : (lineRestrictionPolynomial z P).natDegree ≤ d)
    (hd : d < P.totalDegree) :
    MvPolynomial.eval z (homogeneousDegreePart P.totalDegree P) = 0 :=
  eval_homogeneousDegreePart_eq_zero_of_lineRestriction_natDegree_le z P hdeg hd

end

end
end PCP.MRLowDegree
