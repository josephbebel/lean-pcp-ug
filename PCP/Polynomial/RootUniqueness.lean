import PCP.Polynomial.SchwartzZippel

/-!
# Univariate root uniqueness

The proof of Lemma 7.3 of Moshkovitz–Raz, *Sub-Constant Error Low Degree Test of Almost Linear
Size*, that a large clique comes from a low-degree polynomial, repeatedly uses the elementary univariate fact that a degree-`≤ d` polynomial is determined by
its values on `d + 1` distinct points.  This file records that fact over a finite field.
-/

namespace PCP

noncomputable section

/--
A univariate polynomial with more distinct roots than its natural degree is
the zero polynomial.
-/
theorem polynomial_eq_zero_of_natDegree_lt_root_finset_card
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : Polynomial K) (S : Finset K)
    (hroots : ∀ x : K, x ∈ S → Polynomial.eval x p = 0)
    (hcard : p.natDegree < S.card) :
    p = 0 := by
  classical
  by_contra hp
  let rootSet : Finset K := Finset.univ.filter fun x : K => Polynomial.eval x p = 0
  have hSsubset : S ⊆ rootSet := by
    intro x hx
    simp [rootSet, hroots x hx]
  have hSle : S.card ≤ rootSet.card := Finset.card_le_card hSsubset
  have hroot : rootSet.card ≤ p.natDegree :=
    polynomial_rootSet_card_le_natDegree p hp
  exact (not_lt_of_ge (hSle.trans hroot)) hcard

/--
Two univariate polynomials of degree at most `d` that agree on more than `d`
distinct points are equal.
-/
theorem polynomial_eq_of_natDegree_le_of_eq_on_finset
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p q : Polynomial K} {S : Finset K} {d : ℕ}
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d)
    (hcard : d < S.card)
    (heq : ∀ x : K, x ∈ S → Polynomial.eval x p = Polynomial.eval x q) :
    p = q := by
  have hdiffdeg : (p - q).natDegree ≤ d := by
    simpa using Polynomial.natDegree_sub_le_of_le hpdeg hqdeg
  have hroots : ∀ x : K, x ∈ S → Polynomial.eval x (p - q) = 0 := by
    intro x hx
    simp [Polynomial.eval_sub, heq x hx]
  have hzero := polynomial_eq_zero_of_natDegree_lt_root_finset_card
    (p := p - q) (S := S) hroots (hdiffdeg.trans_lt hcard)
  exact sub_eq_zero.mp hzero

end

end PCP
