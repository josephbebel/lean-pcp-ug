import PCP.MRLowDegree.Section7.Propagation.Final

/-!
# Final propagation along the inner selected coordinate

`PCP.MRLowDegree.Section7.Propagation.Final` proves the final propagation step of Lemma 7.3 of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, for the outer
distinguished coordinate of `LargeCliqueCoord Base`. The polynomial constructed in Lemma 7.3
uses two distinguished coordinates: the first selected family is the outer coordinate and the
second selected family is the inner coordinate of `LargeCliqueCoord (LargeCliqueCoord Rest)`.
This file proves the corresponding propagation theorem for the inner coordinate.
-/

namespace PCP.MRLowDegree
section

noncomputable section

variable {K Rest ι : Type*} [Field K]

/--
MR Lemma 7.3 final propagation along the inner distinguished coordinate.

If `Q` has total degree `≤ 2d`, `target` has total degree `≤ d`, and they agree on `2d + 1`
parallel slices of the inner coordinate of `(Rest ⊕ Unit) ⊕ Unit` (inner coordinate `coord i`,
`coord` injective on `nodes`), then they agree everywhere.
-/
theorem eval_eq_on_all_inner_parallel_slices_of_eq_on_two_mul_degree_succ_slices
    [DecidableEq Rest] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (nodes : Finset ι) (coord : ι → K)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = 2 * d + 1)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_cuts :
      ∀ (i : ι), i ∈ nodes →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest (coord i)) outer) Q =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest (coord i)) outer) target) :
    ∀ (rest : Rest → K) (inner outer : K),
      MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) outer) Q =
        MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest inner) outer) target := by
  intro rest inner outer
  have hQ_line :
      (largeCliqueInnerLineRestrictionPolynomial rest outer Q).natDegree ≤ 2 * d := by
    exact (largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree
      rest outer Q).trans hQdeg
  have hd_le_two_mul : d ≤ 2 * d := by
    nlinarith
  have htarget_line :
      (largeCliqueInnerLineRestrictionPolynomial rest outer target).natDegree ≤ 2 * d := by
    exact (largeCliqueInnerLineRestrictionPolynomial_natDegree_le_totalDegree
      rest outer target).trans (htarget_deg.trans hd_le_two_mul)
  have heq_nodes :
      ∀ x : K, x ∈ nodes.image coord →
        Polynomial.eval x (largeCliqueInnerLineRestrictionPolynomial rest outer Q) =
          Polynomial.eval x
            (largeCliqueInnerLineRestrictionPolynomial rest outer target) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [eval_largeCliqueInnerLineRestrictionPolynomial,
      eval_largeCliqueInnerLineRestrictionPolynomial]
    exact heq_on_cuts i hi rest outer
  have hcard_image :
      2 * d < (nodes.image coord).card := by
    rw [Finset.card_image_of_injOn hcoord, hcard]
    exact Nat.lt_succ_self (2 * d)
  have hpoly := polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := largeCliqueInnerLineRestrictionPolynomial rest outer Q)
      (q := largeCliqueInnerLineRestrictionPolynomial rest outer target)
      (S := nodes.image coord) (d := 2 * d)
      hQ_line htarget_line hcard_image heq_nodes inner
  rw [eval_largeCliqueInnerLineRestrictionPolynomial,
    eval_largeCliqueInnerLineRestrictionPolynomial] at hpoly
  exact hpoly

/--
Point-function form of
`eval_eq_on_all_inner_parallel_slices_of_eq_on_two_mul_degree_succ_slices`: under the same
hypotheses, `Q` and `target` agree at every point.
-/
theorem eval_eq_on_all_points_of_eq_on_inner_parallel_slices
    [DecidableEq Rest] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (nodes : Finset ι) (coord : ι → K)
    (Q target : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = 2 * d + 1)
    (hQdeg : Q.totalDegree ≤ 2 * d)
    (htarget_deg : target.totalDegree ≤ d)
    (heq_on_cuts :
      ∀ (i : ι), i ∈ nodes →
        ∀ (rest : Rest → K) (outer : K),
          MvPolynomial.eval (largeCliquePoint (largeCliquePoint rest (coord i)) outer) Q =
            MvPolynomial.eval
              (largeCliquePoint (largeCliquePoint rest (coord i)) outer) target) :
    ∀ point : LargeCliqueCoord (LargeCliqueCoord Rest) → K,
      MvPolynomial.eval point Q = MvPolynomial.eval point target := by
  intro point
  let rest : Rest → K := fun r => point (Sum.inl (Sum.inl r))
  let inner : K := point (Sum.inl (Sum.inr ()))
  let outer : K := point (Sum.inr ())
  have hpoint :
      largeCliquePoint (largeCliquePoint rest inner) outer = point := by
    funext c
    cases c with
    | inl c =>
        cases c <;> simp [largeCliquePoint, rest, inner]
    | inr u =>
        simp [largeCliquePoint, outer]
  rw [← hpoint]
  exact eval_eq_on_all_inner_parallel_slices_of_eq_on_two_mul_degree_succ_slices
    nodes coord Q target hcoord hcard hQdeg htarget_deg heq_on_cuts
    rest inner outer

end

end
end PCP.MRLowDegree
