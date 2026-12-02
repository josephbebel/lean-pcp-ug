import PCP.BGHSV04.Verifier.RandomCarriers
import PCP.BGHSV04.Verifier.TestPredicates
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial restrictions to canonical lines

The Proximity test reads a multivariate assignment polynomial on an affine line. This file
defines the restriction `canonicalLineRestriction` of a polynomial `p` to the line
`t ↦ base + t • direction` as a univariate polynomial, bounds its degree by the total degree of
`p`, and proves its evaluation law. The consequence `lowDegreeLineAccepts_canonicalLineRestriction`
is that a polynomial of total degree at most `D` passes the low-degree line predicate on every
canonical line.
-/

namespace PCP.BGHSV04
section


open scoped BigOperators

noncomputable section

/-- The affine polynomial `base i + direction i * X`: coordinate `i` of the line
`t ↦ base + t • direction`. -/
def canonicalLineFactor
    {F d : Type*} [Field F] (base direction : d → F) (i : d) : Polynomial F :=
  Polynomial.C (base i) + Polynomial.C (direction i) * Polynomial.X

/-- The restriction of `p` to the line `t ↦ base + t • direction`, as a univariate polynomial:
each variable `X i` is replaced by `base i + direction i * X`. -/
def canonicalLineRestriction
    {F d : Type*} [Field F] (base direction : d → F) (p : MvPolynomial d F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (canonicalLineFactor base direction) p

theorem canonicalLineFactor_natDegree_le_one
    {F d : Type*} [Field F] (base direction : d → F) (i : d) :
    (canonicalLineFactor base direction i).natDegree ≤ 1 := by
  rw [canonicalLineFactor, add_comm]
  exact Polynomial.natDegree_linear_le

theorem canonicalLineRestriction_prod_degree
    {F d : Type*} [Field F] [Fintype d] [DecidableEq d]
    (base direction : d → F) (s : d →₀ ℕ) :
    (s.prod (fun i e => canonicalLineFactor base direction i ^ e)).natDegree ≤
      s.sum fun _ e => e := by
  have hfactor : ∀ i : d, (canonicalLineFactor base direction i).natDegree ≤ 1 :=
    fun i => canonicalLineFactor_natDegree_le_one base direction i
  calc
    (s.prod (fun i e => canonicalLineFactor base direction i ^ e)).natDegree =
        (∏ i ∈ s.support, canonicalLineFactor base direction i ^ s i).natDegree := by
      rw [Finsupp.prod_of_support_subset s (s := s.support) (by simp)
        (fun i e => canonicalLineFactor base direction i ^ e) (by simp)]
    _ ≤ ∑ i ∈ s.support,
        (canonicalLineFactor base direction i ^ s i).natDegree := by
      exact Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 := by
      gcongr with i hi
      exact (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left (s i) (hfactor i)))
    _ = s.sum fun _ e => e := by
      rw [Finsupp.sum_fintype s (fun _ e => e) (by simp)]
      simp only [Nat.mul_one]
      apply Finset.sum_subset (by simp)
      intro i hi hnot
      simpa [Finsupp.mem_support_iff] using hnot

/-- The restriction of `p` to a line has degree at most the total degree of `p`. -/
theorem canonicalLineRestriction_natDegree_le
    {F d : Type*} [Field F] [Fintype d] [DecidableEq d]
    (base direction : d → F) (p : MvPolynomial d F) :
    (canonicalLineRestriction base direction p).natDegree ≤ p.totalDegree := by
  rw [canonicalLineRestriction, p.as_sum]
  simp only [map_sum]
  calc
    (∑ x ∈ p.support,
          (MvPolynomial.eval₂Hom Polynomial.C (canonicalLineFactor base direction))
            ((MvPolynomial.monomial x) (p.coeff x))).natDegree ≤
        Finset.sup p.support (fun x =>
          ((MvPolynomial.eval₂Hom Polynomial.C (canonicalLineFactor base direction))
            ((MvPolynomial.monomial x) (p.coeff x))).natDegree) := by
      exact Polynomial.natDegree_sum_le p.support _
    _ ≤ (∑ v ∈ p.support,
        (MvPolynomial.monomial v) (p.coeff v)).totalDegree := by
      apply Finset.sup_le
      intro s hs
      rw [MvPolynomial.eval₂Hom_monomial]
      calc
        (Polynomial.C (p.coeff s) *
            s.prod (fun i e => canonicalLineFactor base direction i ^ e)).natDegree ≤
            (s.prod (fun i e => canonicalLineFactor base direction i ^ e)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ ≤ s.sum fun _ e => e := canonicalLineRestriction_prod_degree base direction s
        _ = (MvPolynomial.monomial s (p.coeff s)).totalDegree := by
          rw [MvPolynomial.totalDegree_monomial s (MvPolynomial.mem_support_iff.mp hs)]
        _ ≤ (∑ v ∈ p.support,
            (MvPolynomial.monomial v) (p.coeff v)).totalDegree := by
          rw [MvPolynomial.totalDegree_monomial s (MvPolynomial.mem_support_iff.mp hs)]
          apply MvPolynomial.le_totalDegree
          have hsum :
              (∑ v ∈ p.support, (MvPolynomial.monomial v) (p.coeff v)) = p :=
            p.as_sum.symm
          rw [hsum]
          exact hs

/-- Evaluating the restriction at `t` is evaluating `p` at the point `base + t • direction`. -/
theorem canonicalLineRestriction_eval
    {F d : Type*} [Field F]
    (base direction : d → F) (p : MvPolynomial d F) (t : F) :
    (canonicalLineRestriction base direction p).eval t =
      MvPolynomial.aeval (fun i => base i + t * direction i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [canonicalLineRestriction]
  | add p q ihp ihq =>
      simp only [canonicalLineRestriction, map_add, Polynomial.eval_add]
      change (canonicalLineRestriction base direction p).eval t +
          (canonicalLineRestriction base direction q).eval t =
        MvPolynomial.aeval (fun i => base i + t * direction i) p +
          MvPolynomial.aeval (fun i => base i + t * direction i) q
      rw [ihp, ihq]
  | mul_X p j ih =>
      have hmap :
          canonicalLineRestriction base direction (p * MvPolynomial.X j) =
            canonicalLineRestriction base direction p * canonicalLineFactor base direction j := by
        simp [canonicalLineRestriction]
      rw [hmap, Polynomial.eval_mul, map_mul]
      have hj :
          (canonicalLineFactor base direction j).eval t =
            MvPolynomial.aeval (fun k : d => base k + t * direction k)
              (MvPolynomial.X j : MvPolynomial d F) := by
        simp only [canonicalLineFactor, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, MvPolynomial.aeval_def,
          MvPolynomial.eval₂_X]
        ring
      rw [ih, hj]

theorem canonicalLineRestriction_canonicalLinePoint_eval
    {F Y : Type*} [Field F]
    {n : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (p : MvPolynomial (Fin (n + 1)) F) (t : F) :
    (canonicalLineRestriction line.2.1 (direction line.1) p).eval t =
      MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p := by
  have hpoint :
      (fun i => line.2.1 i + t * direction line.1 i) =
        canonicalLinePoint direction pivot line t := by
    funext i
    simp [canonicalLinePoint, Pi.smul_apply]
  rw [← hpoint]
  exact canonicalLineRestriction_eval line.2.1 (direction line.1) p t

/-- A polynomial of total degree at most `degreeBound` passes `lowDegreeLineAccepts degreeBound`
on every canonical line. -/
theorem lowDegreeLineAccepts_canonicalLineRestriction
    {F Y : Type*} [Field F]
    {n degreeBound : ℕ} (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (p : MvPolynomial (Fin (n + 1)) F)
    (hdegree : p.totalDegree ≤ degreeBound) :
    lowDegreeLineAccepts degreeBound
      (fun t : F => MvPolynomial.aeval (canonicalLinePoint direction pivot line t) p) := by
  refine ⟨canonicalLineRestriction line.2.1 (direction line.1) p,
    canonicalLineRestriction_natDegree_le line.2.1 (direction line.1) p |>.trans hdegree, ?_⟩
  intro t
  exact (canonicalLineRestriction_canonicalLinePoint_eval direction pivot line p t).symm

end

end
end PCP.BGHSV04
