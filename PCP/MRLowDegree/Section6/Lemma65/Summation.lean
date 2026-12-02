import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# Summing coordinate degrees (Lemma 6.5 of Moshkovitz–Raz)

The algebraic step of the degree collapse of Lemma 6.5 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*: the total degree of a polynomial is at most the sum of its
coordinate degrees, so if every coordinate degree is at most `d`, the total degree is at most
`m d` (`totalDegree_le_card_mul_of_degreeOf_le`). The bounds on the coordinate degrees are proved
in `PCP.MRLowDegree.Section6.Lemma65.Geometry` and combined with this step in
`PCP.MRLowDegree.Section6.Lemma65.Basis`.
-/

namespace PCP.MRLowDegree
section


noncomputable section

open scoped BigOperators

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The total degree of a finite-variable polynomial is bounded by the sum of its
individual coordinate degrees.
-/
theorem totalDegree_le_sum_degreeOf
    {σ R : Type*} [Fintype σ] [CommSemiring R]
    (P : MvPolynomial σ R) :
    P.totalDegree ≤ ∑ i : σ, P.degreeOf i := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro monomial hmonomial
  calc
    monomial.sum (fun _ exponent => exponent)
        ≤ ∑ i : σ, monomial i := by
          rw [Finsupp.sum_fintype]
          intros
          rfl
    _ ≤ ∑ i : σ, P.degreeOf i := by
          exact Finset.sum_le_sum fun i _hi =>
            MvPolynomial.le_degreeOf_of_mem_support i hmonomial

/--
If every coordinate degree is at most `d`, then total degree is at most
`(# variables) * d`.
-/
theorem totalDegree_le_card_mul_of_degreeOf_le
    {σ R : Type*} [Fintype σ] [CommSemiring R]
    (P : MvPolynomial σ R) {d : ℕ}
    (hdegreeOf : ∀ i : σ, P.degreeOf i ≤ d) :
    P.totalDegree ≤ Fintype.card σ * d := by
  classical
  calc
    P.totalDegree ≤ ∑ i : σ, P.degreeOf i :=
      totalDegree_le_sum_degreeOf P
    _ ≤ ∑ _i : σ, d := by
      exact Finset.sum_le_sum fun i _hi => hdegreeOf i
    _ = Fintype.card σ * d := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]

end

end
end PCP.MRLowDegree
