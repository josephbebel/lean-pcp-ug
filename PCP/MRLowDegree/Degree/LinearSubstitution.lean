import PCP.MRLowDegree.Degree.TopHomogeneousPart

/-!
# Degree bounds for linear substitutions

The manifold restriction of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, substitutes each ambient variable by a linear trivariate polynomial.  This
file proves that substituting polynomials of total degree at most one does not increase total
degree (`totalDegree_aeval_le_of_totalDegree_le_one`).
-/

namespace PCP.MRLowDegree
section

noncomputable section

open scoped BigOperators

variable {σ τ R : Type*}

/--
Evaluating a monomial under a substitution whose coordinate images have degree
`≤ 1` produces a polynomial of degree at most the monomial's total degree.
-/
theorem totalDegree_aeval_monomial_le_monomialTotalDegree
    [CommSemiring R] [DecidableEq σ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ R)
    (hφ : ∀ i : σ, (φ i).totalDegree ≤ 1)
    (m : σ →₀ ℕ) (c : R) :
    (MvPolynomial.aeval φ (MvPolynomial.monomial m c)).totalDegree ≤
      monomialTotalDegree m := by
  classical
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      (m.prod fun i k => φ i ^ k) =
        ∏ i ∈ m.support, φ i ^ m i := by
    rfl
  calc
    (algebraMap R (MvPolynomial τ R) c *
        m.prod (fun i k => φ i ^ k)).totalDegree
        ≤ (algebraMap R (MvPolynomial τ R) c).totalDegree +
            (m.prod (fun i k => φ i ^ k)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (m.prod (fun i k => φ i ^ k)).totalDegree := by
          simp
    _ = (m.prod (fun i k => φ i ^ k)).totalDegree := by ring
    _ = (∏ i ∈ m.support, φ i ^ m i).totalDegree := by rw [hprod]
    _ ≤ ∑ i ∈ m.support, (φ i ^ m i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd m.support (fun i => φ i ^ m i)
    _ ≤ ∑ i ∈ m.support, m i * (φ i).totalDegree := by
          exact Finset.sum_le_sum fun i _hi => MvPolynomial.totalDegree_pow (φ i) (m i)
    _ ≤ ∑ i ∈ m.support, m i * 1 := by
          exact Finset.sum_le_sum fun i _hi =>
            Nat.mul_le_mul_left (m i) (hφ i)
    _ = monomialTotalDegree m := by
          simp [monomialTotalDegree, Finsupp.sum]

/--
Substituting degree-`≤ 1` coordinate polynomials cannot increase total degree.
-/
theorem totalDegree_aeval_le_of_totalDegree_le_one
    [CommSemiring R] [DecidableEq σ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ R)
    (hφ : ∀ i : σ, (φ i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree := by
  classical
  calc
    (MvPolynomial.aeval φ P).totalDegree =
        (MvPolynomial.aeval φ
          (∑ m ∈ P.support,
            MvPolynomial.monomial m ((P).coeff (m)))).totalDegree := by
          rw [← MvPolynomial.as_sum P]
    _ =
        (∑ m ∈ P.support,
          MvPolynomial.aeval φ
            (MvPolynomial.monomial m ((P).coeff (m)))).totalDegree := by
          rw [MvPolynomial.aeval_sum]
    _ ≤ P.totalDegree := by
          apply MvPolynomial.totalDegree_finsetSum_le
          intro m hm
          calc
            (MvPolynomial.aeval φ
                (MvPolynomial.monomial m ((P).coeff (m)))).totalDegree
                ≤ monomialTotalDegree m :=
                  totalDegree_aeval_monomial_le_monomialTotalDegree
                    φ hφ m ((P).coeff (m))
            _ ≤ P.totalDegree := by
                  exact MvPolynomial.le_totalDegree hm

end

end
end PCP.MRLowDegree
