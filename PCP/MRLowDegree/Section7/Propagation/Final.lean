import PCP.MRLowDegree.Section7.Interpolation.Polynomial

/-!
# Final parallel-slice propagation for large cliques

The last algebraic step of Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*: parameterize a hyperplane so that its intersections with one
selected parallel family are coordinate slices. If the constructed polynomial `Q` (degree
`≤ 2d`) and the local hyperplane polynomial (degree `≤ d`) agree on `2d + 1` such slices, they
agree on the whole hyperplane.

This file proves that step for multivariate polynomials on `Base ⊕ Unit`; the coordinate
parameterization and the selected transverse cuts are inputs.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K Base ι : Type*} [Field K]

/--
MR Lemma 7.3 final algebraic propagation step. Let `Q` be the constructed
polynomial of degree `≤ 2d` and `target` a local polynomial of degree `≤ d`
on a hyperplane parameterized as `Base ⊕ Unit`. If they agree on `2d + 1`
parallel coordinate slices (outer coordinate `coord i`, `coord` injective on `nodes`), then they
agree everywhere.

The proof restricts both to each line in the outer coordinate and compares univariate
polynomials of degree `≤ 2d` at `2d + 1` points. In the paper this step is applied after showing
that every clique hyperplane is transverse to one of the selected parallel families.
-/
theorem eval_eq_on_all_parallel_slices_of_eq_on_two_mul_degree_succ_slices
    [DecidableEq Base] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (nodes : Finset ι) (coord : ι → K)
    (Q target : MvPolynomial (LargeCliqueCoord Base) K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = 2 * d + 1)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_cuts :
      ∀ (i : ι), i ∈ nodes →
        ∀ base : Base → K,
          MvPolynomial.eval (largeCliquePoint base (coord i)) Q =
            MvPolynomial.eval (largeCliquePoint base (coord i)) target) :
    ∀ (base : Base → K) (t : K),
      MvPolynomial.eval (largeCliquePoint base t) Q =
        MvPolynomial.eval (largeCliquePoint base t) target := by
  intro base t
  have hQ_line :
      (largeCliqueLineRestrictionPolynomial base Q).natDegree ≤ 2 * d := by
    exact (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree
      (Base := Base) base Q).trans hQdeg
  have hd_le_two_mul : d ≤ 2 * d := by
    nlinarith
  have htarget_line :
      (largeCliqueLineRestrictionPolynomial base target).natDegree ≤ 2 * d := by
    exact (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree
      (Base := Base) base target).trans
      (htarget_deg.trans hd_le_two_mul)
  have heq_nodes :
      ∀ x : K, x ∈ nodes.image coord →
        Polynomial.eval x (largeCliqueLineRestrictionPolynomial base Q) =
          Polynomial.eval x (largeCliqueLineRestrictionPolynomial base target) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [eval_largeCliqueLineRestrictionPolynomial,
      eval_largeCliqueLineRestrictionPolynomial]
    exact heq_on_cuts i hi base
  have hcard_image :
      2 * d < (nodes.image coord).card := by
    rw [Finset.card_image_of_injOn hcoord, hcard]
    exact Nat.lt_succ_self (2 * d)
  have hpoly := polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := largeCliqueLineRestrictionPolynomial base Q)
      (q := largeCliqueLineRestrictionPolynomial base target)
      (S := nodes.image coord) (d := 2 * d)
      hQ_line htarget_line hcard_image heq_nodes t
  rw [eval_largeCliqueLineRestrictionPolynomial,
    eval_largeCliqueLineRestrictionPolynomial] at hpoly
  exact hpoly

end

end
end PCP.MRLowDegree
