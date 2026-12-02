import Mathlib.LinearAlgebra.Lagrange
import PCP.Polynomial.RootUniqueness

/-!
# Univariate interpolation for the large cliques of Lemma 7.3

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear
size*, has two separate parts. `PCP.MRLowDegree.Section7.Selection.Averaging` proves the
finite density extraction that supplies two rich transverse parallel families. This file
proves the algebraic part:

* a Lagrange interpolant has the prescribed values on the selected slices, and degree
  `≤ d` on `d + 1` nodes;
* a degree-`≤ d` univariate restriction is determined by more than `d` slice
  values;
* therefore equality, or vanishing of a difference polynomial, propagates from
  many parallel slices to every slice.
-/

namespace PCP.MRLowDegree
section

noncomputable section

/--
The Lagrange interpolant over a selected finite set of slice coordinates takes the
prescribed value at each selected slice (the interpolation nodes in MR Lemma 7.3).
-/
theorem lagrangeInterpolate_eval_of_mem
    {K ι : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes) :
    Polynomial.eval (coord i) (Lagrange.interpolate nodes coord values) =
      values i := by
  exact Lagrange.eval_interpolate_at_node
    (s := nodes) (v := coord) (r := values) hcoord hi

/--
The univariate Lagrange interpolant over `m` selected slice coordinates has degree `< m`,
provided it is not the zero polynomial.
-/
theorem lagrangeInterpolate_natDegree_lt_card
    {K ι : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → K)
    (hcoord : Set.InjOn coord nodes)
    (hpoly : Lagrange.interpolate nodes coord values ≠ 0) :
    (Lagrange.interpolate nodes coord values).natDegree < nodes.card := by
  have hdeg :
      (Lagrange.interpolate nodes coord values).degree <
        (nodes.card : WithBot ℕ) := by
    exact Lagrange.degree_interpolate_lt
      (s := nodes) (v := coord) (r := values) hcoord
  exact (Polynomial.natDegree_lt_iff_degree_lt hpoly).mpr hdeg

/--
The `d + 1` node form of `lagrangeInterpolate_natDegree_lt_card`.  This is the form
used for the first selected parallel family in MR Lemma 7.3.
-/
theorem lagrangeInterpolate_natDegree_le_of_card_eq_succ
    {K ι : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1) :
    (Lagrange.interpolate nodes coord values).natDegree ≤ d := by
  by_cases hpoly : Lagrange.interpolate nodes coord values = 0
  · simp [hpoly]
  · have hlt := lagrangeInterpolate_natDegree_lt_card
      nodes coord values hcoord hpoly
    rw [hcard] at hlt
    exact Nat.le_of_lt_succ hlt

/--
Evaluation form of finite univariate uniqueness: two degree-`≤ d`
restrictions agreeing on more than `d` selected slice coordinates agree on
every slice coordinate.
-/
theorem polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p q : Polynomial K} {S : Finset K} {d : ℕ}
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d)
    (hcard : d < S.card)
    (heq : ∀ x : K, x ∈ S → Polynomial.eval x p = Polynomial.eval x q) :
    ∀ x : K, Polynomial.eval x p = Polynomial.eval x q := by
  intro x
  have hpoly := PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
    (p := p) (q := q) (S := S) (d := d) hpdeg hqdeg hcard heq
  rw [hpoly]

/--
Slice propagation for a vanishing difference (MR Lemma 7.3). If each univariate section
has degree at most `d` and vanishes on more than `d` selected parallel slices, then it
vanishes on all parallel slices.
-/
theorem vanishes_on_all_parallel_slices_of_vanishes_on_many_slices
    {K β : Type*} [Field K] [Fintype K] [DecidableEq K]
    (sectionPoly : β → Polynomial K) (S : Finset K) {d : ℕ}
    (hdeg : ∀ b : β, (sectionPoly b).natDegree ≤ d)
    (hzero : ∀ b : β, ∀ x : K, x ∈ S → Polynomial.eval x (sectionPoly b) = 0)
    (hcard : d < S.card) :
    ∀ b : β, ∀ x : K, Polynomial.eval x (sectionPoly b) = 0 := by
  intro b x
  have hpoly := PCP.polynomial_eq_zero_of_natDegree_lt_root_finset_card
    (p := sectionPoly b) (S := S) (hzero b) ((hdeg b).trans_lt hcard)
  rw [hpoly]
  simp

/--
Slice propagation for equality (MR Lemma 7.3). If two families of univariate
restrictions have degree at most `d` and, for every transverse fiber, agree on more than
`d` selected parallel slices, then they agree on every slice.
-/
theorem equal_on_all_parallel_slices_of_equal_on_many_slices
    {K β : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p q : β → Polynomial K) (S : Finset K) {d : ℕ}
    (hpdeg : ∀ b : β, (p b).natDegree ≤ d)
    (hqdeg : ∀ b : β, (q b).natDegree ≤ d)
    (heq : ∀ b : β, ∀ x : K, x ∈ S → Polynomial.eval x (p b) = Polynomial.eval x (q b))
    (hcard : d < S.card) :
    ∀ b : β, ∀ x : K, Polynomial.eval x (p b) = Polynomial.eval x (q b) := by
  intro b x
  exact polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
    (p := p b) (q := q b) (S := S) (d := d)
    (hpdeg b) (hqdeg b) hcard (heq b) x

/--
The `2d + 1`-slice form of `equal_on_all_parallel_slices_of_equal_on_many_slices`, for
restrictions of degree `≤ 2d`, as used in MR Lemma 7.3 for the degree-`≤ 2d`
interpolating polynomial `Q`.
-/
theorem equal_on_all_parallel_slices_of_equal_on_two_mul_degree_succ_slices
    {K β : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p q : β → Polynomial K) (S : Finset K) {d : ℕ}
    (hpdeg : ∀ b : β, (p b).natDegree ≤ 2 * d)
    (hqdeg : ∀ b : β, (q b).natDegree ≤ 2 * d)
    (heq :
      ∀ b : β, ∀ x : K, x ∈ S →
        Polynomial.eval x (p b) = Polynomial.eval x (q b))
    (hcard : S.card = 2 * d + 1) :
    ∀ b : β, ∀ x : K, Polynomial.eval x (p b) = Polynomial.eval x (q b) := by
  apply equal_on_all_parallel_slices_of_equal_on_many_slices
    (p := p) (q := q) (S := S) (d := 2 * d)
    hpdeg hqdeg heq
  rw [hcard]
  exact Nat.lt_succ_self (2 * d)

end

end
end PCP.MRLowDegree
