import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import PCP.Composition.Soundness
import Probability.Events.Zero
import PCP.ALMSS.Plurality
import PCP.ABSSW.Hadamard
import PCP.ABSSW.LDT.RootOfUnity
import PCP.ABSSW.SetMultilinear
import PCP.ABSSW.LDT.Weighted
import Probability.Average.Fubini

/-!
# The low-degree tests of TR26-134 through Theorem 4.1

This file develops the low-degree tests of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*A simple algebraic proof of the PCP theorem* (ECCC TR26-134), and their analysis up to
Theorem 4.1:

* affine-line restriction (the honest lines table of the warmup test,
  Algorithm 4), the TabLC root-counting step, and Fact 2.8;
* the syntactic low-degree test and local correction of Lemmas 3.3 and 3.4,
  including a counterexample to Algorithm 5's root-of-unity syntax check;
* the plurality correction of Rubinfeld–Sudan, *Robust characterizations of polynomials with
  applications to program testing* (RS96, Theorem 5 and Lemmas 6--8);
* the samplers and rejection events of Algorithm 5 (NewLDT), with the
  corrected barycentric syntax check, and of corrected Algorithm 6, with
  their perfect completeness;
* Claim 4.6, Lemma 4.3 and Lemma 4.7, the lines-table soundness theorem
  (Theorem 2.12) for Algorithm 1's TabLDT, and the full-query and
  degree-one-query conclusions of Theorem 4.1.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Restrict a multivariate polynomial to the affine line `a + Y * b`. -/
def affineLineRestriction {ι : Type*} (P : MvPolynomial ι F)
    (a b : ι → F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P

/-- The honest lines-table value at `x` is the original polynomial evaluated
at the affine point `a + x * b`. -/
theorem affineLineRestriction_eval {ι : Type*} (P : MvPolynomial ι F)
    (a b : ι → F) (x : F) :
    (affineLineRestriction P a b).eval x =
      MvPolynomial.eval (fun i => a i + x * b i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [affineLineRestriction]
  | add P Q hP hQ =>
      have hline : affineLineRestriction (P + Q) a b =
          affineLineRestriction P a b + affineLineRestriction Q a b := by
        simp only [affineLineRestriction, map_add]
      rw [hline, Polynomial.eval_add, MvPolynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
      have hline : affineLineRestriction (P * MvPolynomial.X i) a b =
          affineLineRestriction P a b *
            (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) := by
        simp only [affineLineRestriction, map_mul, MvPolynomial.eval₂Hom_X']
      rw [hline, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, hP,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]
      ring

/-- A nonzero univariate polynomial has at most its degree's worth of roots
when sampled from the nonzero elements of a finite field.  This is the
root-counting step used by the fixed-basepoint TabLC correction argument. -/
theorem polynomial_zero_eventProb_units_le_natDegree_div_card_sub_one
    [Fintype F] [DecidableEq F] (p : Polynomial F) (hp : p ≠ 0) :
    Probability.eventProb (fun x : Fˣ => Polynomial.eval (x : F) p = 0) ≤
      (p.natDegree : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  classical
  let rootSet : Finset Fˣ := Finset.univ.filter fun x : Fˣ =>
    Polynomial.eval (x : F) p = 0
  let allRoots : Finset F := Finset.univ.filter fun x : F =>
    Polynomial.eval x p = 0
  have hevent : (fun x : Fˣ => Polynomial.eval (x : F) p = 0) =
      fun x => x ∈ rootSet := by
    funext x
    simp [rootSet]
  let valEmb : Fˣ ↪ F :=
    ⟨fun x => (x : F), fun x y hxy => Units.ext hxy⟩
  have hsubset : rootSet.map valEmb ⊆ allRoots := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    simp only [allRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    change Polynomial.eval (u : F) p = 0
    exact (Finset.mem_filter.mp hu).2
  have hcard : (rootSet.card : ℝ) ≤ p.natDegree := by
    rw [← Finset.card_map]
    exact_mod_cast (le_trans (Finset.card_le_card hsubset)
      (PCP.polynomial_rootSet_card_le_natDegree p hp))
  have hunits : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  rw [hevent, Probability.eventProb_mem_finset, hunits]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- If two degree-`d` univariate polynomials disagree at zero, then their
agreement probability on a uniform nonzero field element is at most
`d / (|F| - 1)`.  This is the fixed-line root step of TabLC correction. -/
theorem polynomial_eval_eq_eventProb_units_le_degree_div_card_sub_one
    [Fintype F] [DecidableEq F] {d : ℕ} (Q A : Polynomial F)
    (hQ : Q.natDegree ≤ d) (hA : A.natDegree ≤ d)
    (hzero : Q.eval 0 ≠ A.eval 0) :
    Probability.eventProb (fun x : Fˣ => Q.eval (x : F) = A.eval (x : F)) ≤
      (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let R := Q - A
  have hR : R ≠ 0 := by
    intro hRzero
    apply hzero
    have heval := congrArg (fun S : Polynomial F => S.eval 0) hRzero
    have hsub : Q.eval 0 - A.eval 0 = 0 := by
      simpa [R, Polynomial.eval_sub] using heval
    exact sub_eq_zero.mp hsub
  have hRdegree : R.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le Q A).trans (max_le hQ hA)
  have hevent : (fun x : Fˣ => Q.eval (x : F) = A.eval (x : F)) =
      fun x : Fˣ => R.eval (x : F) = 0 := by
    funext x
    simp only [R, Polynomial.eval_sub]
    apply propext
    constructor
    · intro h
      rw [h]
      ring
    · exact sub_eq_zero.mp
  calc
    Probability.eventProb (fun x : Fˣ => Q.eval (x : F) = A.eval (x : F)) =
        Probability.eventProb (fun x : Fˣ => R.eval (x : F) = 0) := by rw [hevent]
    _ ≤ (R.natDegree : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) :=
      polynomial_zero_eventProb_units_le_natDegree_div_card_sub_one R hR
    _ ≤ (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hRdegree)
        (Nat.cast_nonneg _)

/-- The TabLC fixed-basepoint root transport: disagreement at zero on a
family of degree-`d` lines is bounded by disagreement at a jointly uniform
nonzero line point, plus the root-counting loss. -/
theorem polynomial_eval_zero_disagreement_eventProb_le_nonzero_disagreement_add
    {B : Type*} [Fintype B] [Nonempty B] [Fintype F] [DecidableEq F]
    {d : ℕ} (Q A : B → Polynomial F)
    (hQ : ∀ b, (Q b).natDegree ≤ d) (hA : ∀ b, (A b).natDegree ≤ d) :
    Probability.eventProb (fun b => (Q b).eval 0 ≠ (A b).eval 0) ≤
      Probability.eventProb (fun bx : B × Fˣ =>
        (Q bx.1).eval (bx.2 : F) ≠ (A bx.1).eval (bx.2 : F)) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  classical
  let E0 : B → Prop := fun b => (Q b).eval 0 ≠ (A b).eval 0
  let E : B × Fˣ → Prop := fun bx =>
    (Q bx.1).eval (bx.2 : F) ≠ (A bx.1).eval (bx.2 : F)
  have hpoint : ∀ b : B,
      (if E0 b then (1 : ℝ) else 0) ≤
        Probability.eventProb (fun x : Fˣ => E (b, x)) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    intro b
    by_cases hb : E0 b
    · have hagree := polynomial_eval_eq_eventProb_units_le_degree_div_card_sub_one
        (Q b) (A b) (hQ b) (hA b) hb
      have hdisagree :
          Probability.eventProb (fun x : Fˣ =>
            (Q b).eval (x : F) ≠ (A b).eval (x : F)) =
            1 - Probability.eventProb (fun x : Fˣ =>
              (Q b).eval (x : F) = (A b).eval (x : F)) := by
        simpa only using
          (Probability.eventProb_not_eq_one_sub (fun x : Fˣ =>
            (Q b).eval (x : F) = (A b).eval (x : F)))
      simp only [hb, ite_true]
      change (1 : ℝ) ≤ Probability.eventProb (fun x : Fˣ =>
        (Q b).eval (x : F) ≠ (A b).eval (x : F)) + _
      rw [hdisagree]
      linarith
    · simp only [hb, ite_false]
      exact add_nonneg (Probability.eventProb_nonneg _) (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _))
  change Probability.eventProb E0 ≤ Probability.eventProb E + _
  rw [Probability.eventProb_prod_eq_avg_right]
  have hE0 : Probability.eventProb E0 = Probability.avg (fun b => if E0 b then (1 : ℝ) else 0) := by
    unfold Probability.eventProb
    apply congrArg Probability.avg
    funext b
    by_cases hb : E0 b <;> simp [hb]
  rw [hE0]
  change Probability.avg (fun b => if E0 b then (1 : ℝ) else 0) ≤
    Probability.avg (fun b => Probability.eventProb (fun x : Fˣ => E (b, x))) + _
  calc
    Probability.avg (fun b => if E0 b then (1 : ℝ) else 0) ≤
        Probability.avg (fun b => Probability.eventProb (fun x : Fˣ => E (b, x)) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) :=
      Probability.avg_le_avg hpoint
    _ = Probability.avg (fun b => Probability.eventProb (fun x : Fˣ => E (b, x))) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) :=
      Probability.avg_add_const _ _

/-- Each affine image of a multivariate variable has univariate degree at
most one. -/
theorem affineLineFactor_natDegree_le_one (a b : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  calc
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤
        max (Polynomial.C a).natDegree (Polynomial.C b * Polynomial.X).natDegree :=
      Polynomial.natDegree_add_le _ _
    _ ≤ max 0 (0 + 1) := by
      apply max_le
      · simp
      · calc
          (Polynomial.C b * Polynomial.X).natDegree ≤
              (Polynomial.C b).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 + 1 := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    _ = 1 := by norm_num

/-- Restricting one multivariate monomial to an affine line does not increase
its degree. -/
theorem affineLineRestriction_monomial_natDegree_le {ι : Type*}
    (d : ι →₀ ℕ) (c : F) (a b : ι → F) :
    (affineLineRestriction (MvPolynomial.monomial d c) a b).natDegree ≤
      d.sum (fun _ e => e) := by
  rw [affineLineRestriction, MvPolynomial.eval₂Hom_monomial]
  apply (Polynomial.natDegree_mul_le).trans
  have hprod : (d.prod (fun i e =>
      (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ e)).natDegree ≤
      d.sum (fun _ e => e) := by
    unfold Finsupp.prod
    calc
      (∏ i ∈ d.support,
          (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ d i).natDegree ≤
          ∑ i ∈ d.support,
            ((Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) ^ d i).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i ∈ d.support, d i * 1 := by
        apply Finset.sum_le_sum
        intro i _hi
        exact (Polynomial.natDegree_pow_le).trans
          (Nat.mul_le_mul_left _ (affineLineFactor_natDegree_le_one (a i) (b i)))
      _ = d.sum (fun _ e => e) := by simp [Finsupp.sum]
  simpa only [Polynomial.natDegree_C, zero_add] using hprod

/-- Restricting a multivariate polynomial to an affine line does not increase
its total degree. -/
theorem affineLineRestriction_natDegree_le_totalDegree {ι : Type*}
    (P : MvPolynomial ι F) (a b : ι → F) :
    (affineLineRestriction P a b).natDegree ≤ P.totalDegree := by
  have hline : affineLineRestriction P a b =
      ∑ d ∈ P.support,
        affineLineRestriction (MvPolynomial.monomial d (P.coeff d)) a b := by
    calc
      affineLineRestriction P a b =
          affineLineRestriction
            (∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d)) a b :=
        congrArg (fun R => affineLineRestriction R a b) P.as_sum
      _ = ∑ d ∈ P.support,
          affineLineRestriction (MvPolynomial.monomial d (P.coeff d)) a b := by
        simp only [affineLineRestriction, map_sum]
  rw [hline]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  calc
    (affineLineRestriction (MvPolynomial.monomial d (P.coeff d)) a b).natDegree ≤
        d.sum (fun _ e => e) :=
      affineLineRestriction_monomial_natDegree_le d (P.coeff d) a b
    _ = (Finsupp.toMultiset d).card := by simp [Finsupp.sum]
    _ ≤ P.support.sup (fun d => (Finsupp.toMultiset d).card) := by
      exact Finset.le_sup
        (f := fun d : ι →₀ ℕ => (Finsupp.toMultiset d).card) hd
    _ = P.totalDegree := P.totalDegree_eq.symm

/-- Fixed-basepoint TabLC root transport specialized to the affine
restrictions of a global polynomial. -/
theorem affineLineRestriction_zero_disagreement_eventProb_le_nonzero_disagreement_add
    {ι : Type*} [Fintype (ι → F)] [Nonempty (ι → F)] [Fintype F] [DecidableEq F]
    {d : ℕ} (P : MvPolynomial ι F) (Q : (ι → F) → Polynomial F)
    (hP : P.totalDegree ≤ d) (hQ : ∀ b, (Q b).natDegree ≤ d)
    (a : ι → F) :
    Probability.eventProb (fun b => (Q b).eval 0 ≠ MvPolynomial.eval a P) ≤
      Probability.eventProb (fun bx : (ι → F) × Fˣ =>
        (Q bx.1).eval (bx.2 : F) ≠
          MvPolynomial.eval (fun i => a i + (bx.2 : F) * bx.1 i) P) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  simpa [affineLineRestriction_eval] using
    (polynomial_eval_zero_disagreement_eventProb_le_nonzero_disagreement_add
      Q (fun b => affineLineRestriction P a b) hQ
      (fun b => (affineLineRestriction_natDegree_le_totalDegree P a b).trans hP))

/-- Fact 2.8: a degree-`c` multivariate polynomial over a characteristic-two
field is recovered from its `c + 1` nonzero primitive-root line samples. -/
theorem rootOfUnity_mvPolynomial_eval_eq_sum {ι : Type*} {c : ℕ}
    [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    MvPolynomial.eval u Q = ∑ i ∈ Finset.range (c + 1),
      MvPolynomial.eval (fun j => u j + zeta ^ (i + 1) * v j) Q := by
  let q : Polynomial F := affineLineRestriction Q u v
  have hq : q.natDegree ≤ c := by
    exact (affineLineRestriction_natDegree_le_totalDegree Q u v).trans hQ
  calc
    MvPolynomial.eval u Q = q.eval 0 := by
      rw [affineLineRestriction_eval]
      simp
    _ = ∑ i ∈ Finset.range (c + 1), q.eval (zeta ^ (i + 1)) := by
      simpa using rootOfUnity_polynomial_eval_eq_sum
        (u := (0 : F)) (v := (1 : F)) hc hzeta q hq
    _ = ∑ i ∈ Finset.range (c + 1),
        MvPolynomial.eval (fun j => u j + zeta ^ (i + 1) * v j) Q := by
      apply Finset.sum_congr rfl
      intro i hi
      exact affineLineRestriction_eval Q u v (zeta ^ (i + 1))

/-- The exact syntactic low-degree-test expression in Lemma 3.3.  Point
coordinates and values are separate because Algorithm 5 keeps field points
but evaluates a binary homogeneous query. -/
def standardLowDegreeTestValue {K A ι : Type*} [Semiring K] [AddCommMonoid A]
    {c : ℕ} (zeta : K) (f : (ι → K) → A) (u v : ι → K) : A :=
  f u + ∑ i ∈ Finset.range (c + 1),
    f (fun j => u j + zeta ^ (i + 1) * v j)

/-- A concrete counterexample to Algorithm 5's root-of-unity syntax check.
For `c = 2`, the degree-four monomial passes the check on every affine line.
This is the defect recorded in `ERRATA.md` E139. -/
theorem standardLowDegreeTestValue_degree_four_counterexample
    [CharP F 2] {zeta : F} (hzeta : IsPrimitiveRoot zeta 3)
    (u v : Fin 1 → F) :
    standardLowDegreeTestValue (c := 2) zeta (fun w => (w 0) ^ 4) u v = 0 := by
  have hne : zeta ≠ 1 := by
    intro h
    have hdiv : 3 ∣ 1 := hzeta.dvd_of_pow_eq_one 1 (by simp [h])
    omega
  have hsum : zeta ^ 2 + zeta + 1 = 0 := by
    have hfactor : (zeta - 1) * (zeta ^ 2 + zeta + 1) = 0 := by
      calc
        (zeta - 1) * (zeta ^ 2 + zeta + 1) = zeta ^ 3 - 1 := by ring
        _ = 0 := by rw [hzeta.pow_eq_one]; ring
    rcases mul_eq_zero.mp hfactor with h | h
    · exact False.elim (hne (sub_eq_zero.mp h))
    · exact h
  unfold standardLowDegreeTestValue
  norm_num [Finset.sum_range_succ]
  have hfourth_add (x y : F) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
    calc
      (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
      _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [add_pow_char]
      _ = x ^ 4 + y ^ 4 := by rw [add_pow_char]; ring
  have hz4 : zeta ^ 4 = zeta := by
    calc
      zeta ^ 4 = zeta ^ 3 * zeta := by ring
      _ = zeta := by rw [hzeta.pow_eq_one]; ring
  have hz8 : zeta ^ 8 = zeta ^ 2 := by
    calc
      zeta ^ 8 = (zeta ^ 3) ^ 2 * zeta ^ 2 := by ring
      _ = zeta ^ 2 := by rw [hzeta.pow_eq_one]; ring
  have hz2four : (zeta ^ 2) ^ 4 = zeta ^ 2 := by
    rw [show (zeta ^ 2) ^ 4 = zeta ^ 8 by ring, hz8]
  simp_rw [hfourth_add, mul_pow]
  rw [hzeta.pow_eq_one, hz2four, hz4]
  simp only [one_pow, one_mul]
  have hu : (u 0) ^ 4 + (u 0) ^ 4 = 0 := CharTwo.add_self_eq_zero _
  have hv : zeta * (v 0) ^ 4 + zeta ^ 2 * (v 0) ^ 4 + (v 0) ^ 4 = 0 := by
    calc
      zeta * (v 0) ^ 4 + zeta ^ 2 * (v 0) ^ 4 + (v 0) ^ 4 =
          (zeta + zeta ^ 2 + 1) * (v 0) ^ 4 := by ring
      _ = 0 := by
        rw [show zeta + zeta ^ 2 + 1 = 0 by
          calc
            zeta + zeta ^ 2 + 1 = zeta ^ 2 + zeta + 1 := by ring
            _ = 0 := hsum, zero_mul]
  rw [show (u 0) ^ 4 +
      ((u 0) ^ 4 + zeta * (v 0) ^ 4 +
        ((u 0) ^ 4 + zeta ^ 2 * (v 0) ^ 4) +
          ((u 0) ^ 4 + (v 0) ^ 4)) =
      ((u 0) ^ 4 + (u 0) ^ 4) + ((u 0) ^ 4 + (u 0) ^ 4) +
        (zeta * (v 0) ^ 4 + zeta ^ 2 * (v 0) ^ 4 + (v 0) ^ 4) by ac_rfl,
    hu, hv]
  simp

/-- An additive query commutes with the intact `StdLDT` sample sum.  This is
the algebraic transport used by Algorithm 5's homogeneous-coordinate check. -/
theorem standardLowDegreeTestValue_map_addHom
    {K A B ι : Type*} [Semiring K] [AddCommMonoid A] [AddCommMonoid B]
    {c : ℕ} (zeta : K) (phi : A →+ B) (f : (ι → K) → A)
    (u v : ι → K) :
    phi (standardLowDegreeTestValue (c := c) zeta f u v) =
      standardLowDegreeTestValue (c := c) zeta (fun w => phi (f w)) u v := by
  unfold standardLowDegreeTestValue
  rw [map_add, map_sum]

/-- Lemma 3.3's honest syntactic check: a degree-`c` polynomial has zero
standard low-degree-test value. -/
theorem standardLowDegreeTestValue_mvPolynomial_eq_zero {ι : Type*} {c : ℕ} [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLowDegreeTestValue (c := c) zeta (fun w => MvPolynomial.eval w Q) u v = 0 := by
  unfold standardLowDegreeTestValue
  rw [← rootOfUnity_mvPolynomial_eval_eq_sum hc hzeta Q hQ u v]
  rw [← two_mul]
  exact mul_eq_zero_of_left (CharP.cast_eq_zero F 2) _

/-- The corrected randomized barycentric syntactic test has perfect
completeness for every total-degree-`c` multivariate polynomial. -/
theorem weightedLowDegreeTestValue_mvPolynomial_eq_zero {ι : Type*} {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    weightedLowDegreeTestValue alpha (fun w => MvPolynomial.eval w Q) u v = 0 := by
  apply weightedLowDegreeTestValue_eq_zero_of_line
    (p := affineLineRestriction Q u v)
  · exact (affineLineRestriction_natDegree_le_totalDegree Q u v).trans hQ
  · intro t
    exact (affineLineRestriction_eval Q u v t).symm

/-- Algorithm 5 line 3 for an honest polynomial after applying any additive
binary coordinate query to its field values. -/
theorem standardLowDegreeTestValue_map_addHom_mvPolynomial_eq_zero
    {ι : Type*} {c : ℕ} [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (phi : F →+ (ZMod 2))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLowDegreeTestValue (K := F) (A := (ZMod 2)) (c := c) zeta
      (fun w => phi (MvPolynomial.eval w Q)) u v = 0 := by
  calc
    standardLowDegreeTestValue (K := F) (A := (ZMod 2)) (c := c) zeta
        (fun w => phi (MvPolynomial.eval w Q)) u v =
        phi (standardLowDegreeTestValue (c := c) zeta
          (fun w => MvPolynomial.eval w Q) u v) :=
      (standardLowDegreeTestValue_map_addHom zeta phi
        (fun w => MvPolynomial.eval w Q) u v).symm
    _ = phi 0 := congrArg phi
      (standardLowDegreeTestValue_mvPolynomial_eq_zero hc hzeta Q hQ u v)
    _ = 0 := phi.map_zero

/-- Algorithm 5 line 3 for an honest degree-Hadamard table at an included
homogeneous query. -/
theorem standardLowDegreeTestValue_degreeHadamardEncode_homogeneous_eq_zero
    {ι : Type*} {t r c : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (L : HomogeneousHadamardQuery t) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLowDegreeTestValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
        (homogeneousHadamardDegreeQuery hr L)) u v = 0 := by
  simpa only [degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery] using
    standardLowDegreeTestValue_map_addHom_mvPolynomial_eq_zero hc hzeta
      (homogeneousHadamardFieldAddHom basis L) Q hQ u v

/-- Algorithm 5 line 3 has zero rejection probability for an honest
degree-Hadamard table, over its exact `(u, v, L)` sample space. -/
theorem standardLowDegreeTestValue_degreeHadamardEncode_homogeneous_reject_eventProb_eq_zero
    {ι : Type*} {t r c : ℕ} [DecidableEq ι] [Fintype ι] [Fintype F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) :
    Probability.eventProb (fun uvL : ((ι → F) × (ι → F)) × HomogeneousHadamardQuery t =>
      standardLowDegreeTestValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
          (homogeneousHadamardDegreeQuery hr uvL.2)) uvL.1.1 uvL.1.2 ≠ 0) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro uvL hbad
  exact hbad (standardLowDegreeTestValue_degreeHadamardEncode_homogeneous_eq_zero
    basis hr hc hzeta uvL.2 Q hQ uvL.1.1 uvL.1.2)

/-- Lemma 3.3 item 1: the syntactic low-degree test rejects an honest
degree-`c` polynomial with probability zero. -/
theorem standardLowDegreeTestValue_reject_eventProb_eq_zero {ι : Type*} {c : ℕ}
    [DecidableEq ι] [Fintype ι] [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) :
    Probability.eventProb (fun uv : (ι → F) × (ι → F) =>
      standardLowDegreeTestValue (c := c) zeta (fun w => MvPolynomial.eval w Q)
        uv.1 uv.2 ≠ 0) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro uv hbad
  exact hbad (standardLowDegreeTestValue_mvPolynomial_eq_zero hc hzeta Q hQ uv.1 uv.2)

/-- The exact local-correction expression in Lemma 3.4. -/
def standardLocalCorrectionValue {K A ι : Type*} [Semiring K] [AddCommMonoid A]
    {c : ℕ} (zeta : K) (f : (ι → K) → A) (u v : ι → K) : A :=
  ∑ i ∈ Finset.range (c + 1),
    f (fun j => u j + zeta ^ (i + 1) * v j)

/-- An additive query commutes with the intact local-correction sample sum. -/
theorem standardLocalCorrectionValue_map_addHom
    {K A B ι : Type*} [Semiring K] [AddCommMonoid A] [AddCommMonoid B]
    {c : ℕ} (zeta : K) (phi : A →+ B) (f : (ι → K) → A)
    (u v : ι → K) :
    phi (standardLocalCorrectionValue (c := c) zeta f u v) =
      standardLocalCorrectionValue (c := c) zeta (fun w => phi (f w)) u v := by
  unfold standardLocalCorrectionValue
  rw [map_sum]

/-- In the received-versus-corrected local-correction comparison, a binary
mismatch at the corrected target either reflects a field local-correction
mismatch or one of the retained root summands disagrees with its corrected
Hadamard value. -/
theorem standardLocalCorrectionValue_ne_or_exists_term_ne
    {ι : Type*} {t r c : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (zeta : F) (L : HomogeneousHadamardQuery t)
    (received : (ι → F) → ZMod 2) (corrected : (ι → F) → F)
    (u v : ι → F) (target : F) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        received u v ≠
      degreeHadamardEncode (basis.repr target)
        (homogeneousHadamardDegreeQuery hr L) →
      standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target ∨
        ∃ i ∈ Finset.range (c + 1),
          received (fun j => u j + zeta ^ (i + 1) * v j) ≠
            degreeHadamardEncode
              (basis.repr (corrected (fun j => u j + zeta ^ (i + 1) * v j)))
              (homogeneousHadamardDegreeQuery hr L) := by
  classical
  intro hbad
  by_cases hfield : standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target
  · exact Or.inl hfield
  · right
    have hfield_eq : standardLocalCorrectionValue (c := c) zeta corrected u v = target :=
      not_ne_iff.mp hfield
    by_contra hterms
    push Not at hterms
    apply hbad
    calc
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          received u v =
          ∑ i ∈ Finset.range (c + 1),
            degreeHadamardEncode
              (basis.repr (corrected (fun j => u j + zeta ^ (i + 1) * v j)))
              (homogeneousHadamardDegreeQuery hr L) := by
        unfold standardLocalCorrectionValue
        apply Finset.sum_congr rfl
        intro i hi
        exact hterms i hi
      _ = ∑ i ∈ Finset.range (c + 1),
          homogeneousHadamardFieldAddHom basis L
            (corrected (fun j => u j + zeta ^ (i + 1) * v j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery
          basis hr _ L
      _ = homogeneousHadamardFieldAddHom basis L
          (standardLocalCorrectionValue (c := c) zeta corrected u v) := by
        rw [standardLocalCorrectionValue, map_sum]
      _ = homogeneousHadamardFieldAddHom basis L target := by rw [hfield_eq]
      _ = degreeHadamardEncode (basis.repr target)
          (homogeneousHadamardDegreeQuery hr L) :=
        (degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery basis hr target L).symm

/-- Lemma 3.4 item 1: honest standard local correction returns the
degree-`c` polynomial value at the distinguished point. -/
theorem standardLocalCorrectionValue_mvPolynomial_eq {ι : Type*} {c : ℕ} [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLocalCorrectionValue (c := c) zeta
      (fun w => MvPolynomial.eval w Q) u v = MvPolynomial.eval u Q := by
  unfold standardLocalCorrectionValue
  exact (rootOfUnity_mvPolynomial_eval_eq_sum hc hzeta Q hQ u v).symm

/-- Algorithm 5 line 4 after applying an arbitrary additive binary query to
an honest degree-`c` polynomial. -/
theorem standardLocalCorrectionValue_map_addHom_mvPolynomial_eq
    {ι : Type*} {c : ℕ} [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (phi : F →+ (ZMod 2))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => phi (MvPolynomial.eval w Q)) u v =
        phi (MvPolynomial.eval u Q) := by
  calc
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => phi (MvPolynomial.eval w Q)) u v =
        phi (standardLocalCorrectionValue (c := c) zeta
          (fun w => MvPolynomial.eval w Q) u v) :=
      (standardLocalCorrectionValue_map_addHom zeta phi
        (fun w => MvPolynomial.eval w Q) u v).symm
    _ = phi (MvPolynomial.eval u Q) := congrArg phi
      (standardLocalCorrectionValue_mvPolynomial_eq hc hzeta Q hQ u v)

/-- Algorithm 5 line 4 for an honest degree-Hadamard table at an included
homogeneous query. -/
theorem standardLocalCorrectionValue_degreeHadamardEncode_homogeneous_eq
    {ι : Type*} {t r c : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (L : HomogeneousHadamardQuery t) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) (u v : ι → F) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
        (homogeneousHadamardDegreeQuery hr L)) u v =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval u Q))
        (homogeneousHadamardDegreeQuery hr L) := by
  calc
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
          (homogeneousHadamardDegreeQuery hr L)) u v =
        homogeneousHadamardFieldAddHom basis L (MvPolynomial.eval u Q) := by
      simpa only [degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery] using
        standardLocalCorrectionValue_map_addHom_mvPolynomial_eq hc hzeta
          (homogeneousHadamardFieldAddHom basis L) Q hQ u v
    _ = degreeHadamardEncode (basis.repr (MvPolynomial.eval u Q))
        (homogeneousHadamardDegreeQuery hr L) :=
      (degreeHadamardEncode_basis_homogeneousHadamardDegreeQuery basis hr
        (MvPolynomial.eval u Q) L).symm

/-- Algorithm 5 line 4 has zero rejection probability for an honest
degree-Hadamard table, over its exact `(u, v, L)` sample space. -/
theorem standardLocalCorrectionValue_degreeHadamardEncode_homogeneous_reject_eventProb_eq_zero
    {ι : Type*} {t r c : ℕ} [DecidableEq ι] [Fintype ι] [Fintype F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) :
    Probability.eventProb (fun uvL : ((ι → F) × (ι → F)) × HomogeneousHadamardQuery t =>
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
          (homogeneousHadamardDegreeQuery hr uvL.2)) uvL.1.1 uvL.1.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval uvL.1.1 Q))
          (homogeneousHadamardDegreeQuery hr uvL.2)) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro uvL hbad
  exact hbad (standardLocalCorrectionValue_degreeHadamardEncode_homogeneous_eq
    basis hr hc hzeta uvL.2 Q hQ uvL.1.1 uvL.1.2)

/-- Algorithm 5 line 4 for the honest set-multilinear encoding of an affine
line restriction, at the paper's physical point `Phi(lambda)`. -/
theorem standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    {m m1 c d t r : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) (lambda : F)
    (v : Fin c × Fin m1 → F) (L : HomogeneousHadamardQuery t) :
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P a b)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd))))
        (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c lambda) v =
      degreeHadamardEncode (basis.repr
        (MvPolynomial.eval (fun i => a i + lambda * b i) P))
        (homogeneousHadamardDegreeQuery hr L) := by
  let hline : (affineLineRestriction P a b).natDegree < m1 ^ c :=
    lt_of_le_of_lt ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd
  let Q := setMultilinearEncode m1 c hm1 (affineLineRestriction P a b) hline
  change standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
        (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c lambda) v =
      degreeHadamardEncode (basis.repr
        (MvPolynomial.eval (fun i => a i + lambda * b i) P))
        (homogeneousHadamardDegreeQuery hr L)
  calc
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q))
          (homogeneousHadamardDegreeQuery hr L))
        (setMultilinearPoint m1 c lambda) v =
        degreeHadamardEncode (basis.repr
          (MvPolynomial.eval (setMultilinearPoint m1 c lambda) Q))
          (homogeneousHadamardDegreeQuery hr L) :=
      standardLocalCorrectionValue_degreeHadamardEncode_homogeneous_eq
        basis hr hc hzeta L Q
        (setMultilinearEncode_totalDegree_le m1 c hm1 _ _)
        (setMultilinearPoint m1 c lambda) v
    _ = degreeHadamardEncode (basis.repr
        (MvPolynomial.eval (fun i => a i + lambda * b i) P))
        (homogeneousHadamardDegreeQuery hr L) := by
      rw [setMultilinearEncode_eval m1 c hm1 (affineLineRestriction P a b) hline lambda,
        affineLineRestriction_eval P a b lambda]

/-- Algorithm 5 line 4 has zero rejection probability for an honest encoded
  line over Algorithm 5's complete `(a, b, lambda, v, L)` sample space. -/
theorem standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_reject_eventProb_eq_zero
    {m m1 c d t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (fun s : ((Fin m → F) × (Fin m → F)) ×
        (Fˣ × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) =>
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P s.1.1 s.1.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P s.1.1 s.1.2).trans hP) hd))))
          (homogeneousHadamardDegreeQuery hr s.2.2.2))
        (setMultilinearPoint m1 c (s.2.1 : F)) s.2.2.1 ≠
        degreeHadamardEncode (basis.repr
          (MvPolynomial.eval (fun i => s.1.1 i + (s.2.1 : F) * s.1.2 i) P))
          (homogeneousHadamardDegreeQuery hr s.2.2.2)) = 0 := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro s hbad
  exact hbad (standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
    basis hr hc hzeta hm1 P s.1.1 s.1.2 hP hd (s.2.1 : F) s.2.2.1 s.2.2.2)

/-- Lemma 3.4 item 1 over the finite uniform choice of the correction
direction. -/
theorem standardLocalCorrectionValue_reject_eventProb_eq_zero {ι : Type*} {c : ℕ}
    [DecidableEq ι] [Fintype ι] [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (Q : MvPolynomial ι F)
    (hQ : Q.totalDegree ≤ c) (u : ι → F) :
    Probability.eventProb (fun v : ι → F =>
      standardLocalCorrectionValue (c := c) zeta (fun w => MvPolynomial.eval w Q)
        u v ≠ MvPolynomial.eval u Q) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro v hbad
  exact hbad (standardLocalCorrectionValue_mvPolynomial_eq hc hzeta Q hQ u v)

/-- Scaling by a nonzero field element followed by translation is a bijection
of the finite point sampler. -/
noncomputable def affineScaleEquiv {ι : Type*} (u : ι → F) (z : F) (hz : z ≠ 0) :
    (ι → F) ≃ (ι → F) where
  toFun v := u + z • v
  invFun w := z⁻¹ • (w - u)
  left_inv v := by
    funext i
    show z⁻¹ * (u i + z * v i - u i) = v i
    field_simp
    ring
  right_inv w := by
    funext i
    show u i + z * (z⁻¹ * (w i - u i)) = w i
    field_simp
    ring

/-- A nonzero affine scaling preserves the uniform event probability. -/
theorem eventProb_affineScale_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype F]
    (u : ι → F) (z : F) (hz : z ≠ 0) (P : (ι → F) → Prop) :
    Probability.eventProb (fun v : ι → F => P (u + z • v)) = Probability.eventProb P := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv (affineScaleEquiv u z hz) P

/-- Affine scaling of the first coordinate preserves the complete independent
pair sampler. -/
theorem eventProb_affineScale_first_eq {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Fintype F]
    [DecidableEq ι] [DecidableEq F]
    (u : ι → F) (z : F) (hz : z ≠ 0) (P : ((ι → F) × Ω) → Prop) :
    Probability.eventProb (fun hv : (ι → F) × Ω => P (u + z • hv.1, hv.2)) =
      Probability.eventProb P := by
  let e := Equiv.prodCongr (affineScaleEquiv u z hz) (Equiv.refl Ω)
  exact PCP.DFKRS.DHK.eventProb_comp_equiv e P

/-- The received binary local-correction error is bounded by the corrected
field local-correction error plus the exposed root-summand disagreements.
Each root summand is reindexed only after its index has been retained. -/
theorem standardLocalCorrectionValue_received_eventProb_le
    {ι : Type*} {t r c : ℕ} [Fintype ι] [DecidableEq ι] [Fintype F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (received : HomogeneousHadamardQuery t → (ι → F) → ZMod 2)
    (corrected : (ι → F) → F) (u : ι → F) (target : F) :
    Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (received p.2) u p.1 ≠
        degreeHadamardEncode (basis.repr target)
          (homogeneousHadamardDegreeQuery hr p.2)) ≤
      Probability.eventProb (fun v : ι → F =>
        standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target) +
        (c + 1 : ℝ) * Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
          received p.2 p.1 ≠ degreeHadamardEncode (basis.repr (corrected p.1))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
  classical
  let Bad : ((ι → F) × HomogeneousHadamardQuery t) → Prop := fun p =>
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (received p.2) u p.1 ≠
      degreeHadamardEncode (basis.repr target)
        (homogeneousHadamardDegreeQuery hr p.2)
  let Field : ((ι → F) × HomogeneousHadamardQuery t) → Prop := fun p =>
    standardLocalCorrectionValue (c := c) zeta corrected u p.1 ≠ target
  let Term : Fin (c + 1) → ((ι → F) × HomogeneousHadamardQuery t) → Prop :=
    fun i p => received p.2 (u + zeta ^ (i.1 + 1) • p.1) ≠
      degreeHadamardEncode (basis.repr (corrected (u + zeta ^ (i.1 + 1) • p.1)))
        (homogeneousHadamardDegreeQuery hr p.2)
  have hcover : ∀ p, Bad p → Field p ∨ ∃ i, Term i p := by
    intro p hp
    rcases standardLocalCorrectionValue_ne_or_exists_term_ne basis hr zeta p.2
      (received p.2) corrected u p.1 target hp with hfield | ⟨i, hi, hterm⟩
    · exact Or.inl hfield
    · exact Or.inr ⟨⟨i, Finset.mem_range.mp hi⟩, hterm⟩
  have hterms : ∀ i : Fin (c + 1),
      Probability.eventProb (Term i) ≤
        Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
          received p.2 p.1 ≠ degreeHadamardEncode (basis.repr (corrected p.1))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
    intro i
    have hzeta_ne_zero : zeta ≠ 0 :=
      hzeta.ne_zero (by omega)
    have hpow_ne_zero : zeta ^ (i.1 + 1) ≠ 0 := pow_ne_zero _ hzeta_ne_zero
    simpa only [Term] using
      (eventProb_affineScale_first_eq u (zeta ^ (i.1 + 1)) hpow_ne_zero
        (fun p : (ι → F) × HomogeneousHadamardQuery t =>
          received p.2 p.1 ≠ degreeHadamardEncode (basis.repr (corrected p.1))
            (homogeneousHadamardDegreeQuery hr p.2))).le
  calc
    Probability.eventProb Bad ≤ Probability.eventProb (fun p => Field p ∨ ∃ i, Term i p) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb Field + Probability.eventProb (fun p => ∃ i, Term i p) :=
      PCP.DFKRS.DHK.eventProb_or_le _ _
    _ ≤ Probability.eventProb (fun v : ι → F =>
        standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target) +
        (c + 1 : ℝ) * Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
          received p.2 p.1 ≠ degreeHadamardEncode (basis.repr (corrected p.1))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
      have hfield_prob : Probability.eventProb Field = Probability.eventProb (fun v : ι → F =>
          standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target) := by
        simpa only [Field] using (PCP.DFKRS.DHK.eventProb_fst
          (fun v : ι → F =>
            standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target))
      rw [hfield_prob]
      have hunion := PCP.DFKRS.DHK.eventProb_exists_le_card_mul Term hterms
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_comm] using
        add_le_add_left hunion
          (Probability.eventProb (fun v : ι → F =>
            standardLocalCorrectionValue (c := c) zeta corrected u v ≠ target))

/-- The finite address average of a two-coordinate event is the same as the
average over the joint space of addresses and first coordinates. This Fubini reindexing is used
for the received local-correction term of Lemma 4.7. -/
theorem avg_eventProb_pair_eq_avg_product_eventProb
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    (E : A → B → C → Prop) :
    Probability.avg (fun a : A => Probability.eventProb (fun p : B × C => E a p.1 p.2)) =
      Probability.avg (fun ab : A × B => Probability.eventProb (fun c : C => E ab.1 ab.2 c)) := by
  simp_rw [Probability.eventProb_prod_eq_avg_right]
  unfold Probability.avg Probability.eventProb
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  rw [Nat.cast_mul]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hC : (Fintype.card C : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hA, hB, hC]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    (Fintype.card B : ℝ) *
        ((∑ b, Probability.eventProb (fun c : C => E a b c)) *
          (Fintype.card B : ℝ)⁻¹) =
        ((Fintype.card B : ℝ) * (Fintype.card B : ℝ)⁻¹) *
          ∑ b, Probability.eventProb (fun c : C => E a b c) := by ring
    _ = ∑ b, Probability.eventProb (fun c : C => E a b c) := by
      rw [mul_inv_cancel₀ hB, one_mul]

/-- Affine scaling of the second coordinate, followed by swapping the two
coordinates, also preserves the complete independent pair sampler. -/
theorem eventProb_affineScale_second_swap_eq {ι : Type*} [Fintype ι] [Fintype F]
    [DecidableEq ι] [DecidableEq F]
    (u : ι → F) (z : F) (hz : z ≠ 0) (P : ((ι → F) × (ι → F)) → Prop) :
    Probability.eventProb (fun hv : (ι → F) × (ι → F) => P (u + z • hv.2, hv.1)) =
      Probability.eventProb P := by
  let e := (Equiv.prodComm (ι → F) (ι → F)).trans
    (Equiv.prodCongr (affineScaleEquiv u z hz) (Equiv.refl (ι → F)))
  exact PCP.DFKRS.DHK.eventProb_comp_equiv e P

/-- Add a scalar multiple of the second direction to the first direction. -/
noncomputable def affineShearFirstEquiv {ι : Type*} (z : F) :
    ((ι → F) × (ι → F)) ≃ ((ι → F) × (ι → F)) where
  toFun p := (p.1 + z • p.2, p.2)
  invFun p := (p.1 - z • p.2, p.2)
  left_inv p := by
    apply Prod.ext
    · funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl

/-- The affine shear of two independent directions preserves their complete
uniform sampler.  This is the direction reindexing used in RS96 Lemma 8. -/
theorem eventProb_affineShear_first_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype F]
    (z : F) (P : ((ι → F) × (ι → F)) → Prop) :
    Probability.eventProb (fun hv : (ι → F) × (ι → F) => P (hv.1 + z • hv.2, hv.2)) =
      Probability.eventProb P := by
  exact PCP.DFKRS.DHK.eventProb_comp_equiv (affineShearFirstEquiv z) P

/-- Applying the same nonzero root scale and independent translations to both
coordinates preserves the complete product sampler. -/
theorem eventProb_affineScale_both_eq {ι : Type*} [Fintype ι] [Fintype F]
    [DecidableEq ι] [DecidableEq F]
    (x h : ι → F) (z : F) (hz : z ≠ 0) (P : ((ι → F) × (ι → F)) → Prop) :
    Probability.eventProb (fun hv : (ι → F) × (ι → F) =>
      P (x + z • hv.1, h + z • hv.2)) = Probability.eventProb P := by
  let e := Equiv.prodCongr (affineScaleEquiv x z hz) (affineScaleEquiv h z hz)
  exact PCP.DFKRS.DHK.eventProb_comp_equiv e P

/-- A fixed fiber of a finite map is no larger than its plurality fiber, so
two independent samples collide no more often than one sample hits that
plurality value.  This is used directly in RS96 Lemma 7. -/
theorem eventProb_pair_eq_le_pluralityValue {Ω β : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq β] (g : Ω → β) :
    Probability.eventProb (fun xy : Ω × Ω => g xy.1 = g xy.2) ≤
      Probability.eventProb (fun x => g x = PCP.ALMSS.pluralityValue g) := by
  classical
  have avg_mono {a b : Ω → ℝ}
      (h : ∀ x, a x ≤ b x) : Probability.avg a ≤ Probability.avg b := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
  have hswap (x : Ω) : Probability.eventProb (fun y : Ω => g x = g y) =
      Probability.eventProb (fun y : Ω => g y = g x) := by
    congr 1
    funext y
    apply propext
    exact eq_comm
  rw [Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun x : Ω => Probability.eventProb (fun y : Ω => g x = g y)) ≤
        Probability.avg (fun _ : Ω => Probability.eventProb (fun x : Ω =>
          g x = PCP.ALMSS.pluralityValue g)) := by
      refine avg_mono fun x => ?_
      rw [hswap x, Probability.eventProb_eq_filter_card_div (fun y : Ω => g y = g x),
        Probability.eventProb_eq_filter_card_div
          (fun y : Ω => g y = PCP.ALMSS.pluralityValue g)]
      apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast (by
        convert PCP.ALMSS.fiber_card_le_pluralityValue g (g x) using 1
        · congr 1
          exact Finset.filter_congr_decidable _ _ _
        · congr 1
          exact Finset.filter_congr_decidable _ _ _)
    _ = Probability.eventProb (fun x : Ω => g x = PCP.ALMSS.pluralityValue g) := by
      simp [Probability.avg]

/-- Lemma 3.4 item 2: if a table is close to a degree-`c` polynomial, its
standard local correction at a fixed point fails with probability at most the
`c + 1` sampled disagreements. -/
theorem standardLocalCorrectionValue_failure_eventProb_le {ι : Type*} {c : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (f : (ι → F) → F)
    (Q : MvPolynomial ι F) (hQ : Q.totalDegree ≤ c) (u : ι → F) :
    Probability.eventProb (fun v : ι → F =>
      standardLocalCorrectionValue (c := c) zeta f u v ≠ MvPolynomial.eval u Q) ≤
      (c + 1 : ℝ) * Probability.eventProb (fun x : ι → F =>
        f x ≠ MvPolynomial.eval x Q) := by
  let Err : Fin (c + 1) → (ι → F) → Prop := fun i v =>
    f (u + zeta ^ (i.1 + 1) • v) ≠ MvPolynomial.eval (u + zeta ^ (i.1 + 1) • v) Q
  have hcover : ∀ v : ι → F,
      standardLocalCorrectionValue (c := c) zeta f u v ≠ MvPolynomial.eval u Q →
        ∃ i, Err i v := by
    intro v hbad
    by_contra hnone
    push Not at hnone
    apply hbad
    calc
      standardLocalCorrectionValue (c := c) zeta f u v =
          standardLocalCorrectionValue (c := c) zeta
            (fun w => MvPolynomial.eval w Q) u v := by
        unfold standardLocalCorrectionValue
        apply Finset.sum_congr rfl
        intro i hi
        exact not_ne_iff.mp (hnone ⟨i, Finset.mem_range.mp hi⟩)
      _ = MvPolynomial.eval u Q :=
        standardLocalCorrectionValue_mvPolynomial_eq hc hzeta Q hQ u v
  have hErr : ∀ i : Fin (c + 1), Probability.eventProb (Err i) ≤
      Probability.eventProb (fun x : ι → F => f x ≠ MvPolynomial.eval x Q) := by
    intro i
    have hpow : zeta ^ (i.1 + 1) ≠ 0 :=
      pow_ne_zero _ (hzeta.ne_zero (by omega))
    exact le_of_eq (by
      simpa [Err] using eventProb_affineScale_eq u (zeta ^ (i.1 + 1)) hpow
        (fun x => f x ≠ MvPolynomial.eval x Q))
  calc
    Probability.eventProb (fun v : ι → F =>
        standardLocalCorrectionValue (c := c) zeta f u v ≠ MvPolynomial.eval u Q) ≤
      Probability.eventProb (fun v : ι → F => ∃ i, Err i v) :=
        Probability.eventProb_mono hcover
    _ ≤ (Fintype.card (Fin (c + 1)) : ℝ) * Probability.eventProb (fun x : ι → F =>
        f x ≠ MvPolynomial.eval x Q) :=
      PCP.DFKRS.DHK.eventProb_exists_le_card_mul Err hErr
    _ = (c + 1 : ℝ) * Probability.eventProb (fun x : ι → F =>
        f x ≠ MvPolynomial.eval x Q) := by simp

/-- RS96's plurality correction: at each point, choose the most frequent
standard-local-correction value over all directions. -/
noncomputable def standardLowDegreePluralityCorrection {ι : Type*} [Fintype ι]
    [Fintype F] [DecidableEq ι] [DecidableEq F] {c : ℕ}
    (zeta : F) (f : (ι → F) → F) : (ι → F) → F :=
  fun u => PCP.ALMSS.pluralityValue
    (fun v : ι → F => standardLocalCorrectionValue (c := c) zeta f u v)

/-- RS96 Lemma 7's double-interpolation identity in the root presentation:
if all tests based at the two translated root samples accept, the two intact
local-correction sums at `u` coincide. -/
theorem standardLocalCorrectionValue_eq_of_root_tests_eq_zero
    {ι : Type*} [Fintype ι] [Fintype F] [CharP F 2] {c : ℕ} {zeta : F}
    (f : (ι → F) → F) (u h1 h2 : ι → F)
    (hA : ∀ i : Fin (c + 1),
      standardLowDegreeTestValue (c := c) zeta f
        (u + zeta ^ (i.1 + 1) • h1) h2 = 0)
    (hB : ∀ i : Fin (c + 1),
      standardLowDegreeTestValue (c := c) zeta f
        (u + zeta ^ (i.1 + 1) • h2) h1 = 0) :
    standardLocalCorrectionValue (c := c) zeta f u h1 =
      standardLocalCorrectionValue (c := c) zeta f u h2 := by
  have add_eq_zero_iff_eq {a b : F} : a + b = 0 ↔ b = a := by
    have htwo : a + a = 0 := by
      rw [← two_mul]
      exact mul_eq_zero_of_left (CharP.cast_eq_zero F 2) a
    constructor
    · intro h
      exact (eq_neg_of_add_eq_zero_right h).trans
        (eq_neg_of_add_eq_zero_left htwo).symm
    · intro h
      rw [h]
      exact htwo
  have hAeq : ∀ i : Fin (c + 1),
      standardLocalCorrectionValue (c := c) zeta f
        (u + zeta ^ (i.1 + 1) • h1) h2 =
        f (u + zeta ^ (i.1 + 1) • h1) := by
    intro i
    apply add_eq_zero_iff_eq.mp
    simpa only [standardLowDegreeTestValue, standardLocalCorrectionValue] using hA i
  have hBeq : ∀ i : Fin (c + 1),
      standardLocalCorrectionValue (c := c) zeta f
        (u + zeta ^ (i.1 + 1) • h2) h1 =
        f (u + zeta ^ (i.1 + 1) • h2) := by
    intro i
    apply add_eq_zero_iff_eq.mp
    simpa only [standardLowDegreeTestValue, standardLocalCorrectionValue] using hB i
  calc
    standardLocalCorrectionValue (c := c) zeta f u h1 =
        ∑ i ∈ Finset.range (c + 1),
          standardLocalCorrectionValue (c := c) zeta f
            (u + zeta ^ (i + 1) • h1) h2 := by
      unfold standardLocalCorrectionValue
      apply Finset.sum_congr rfl
      intro i hi
      exact (hAeq ⟨i, Finset.mem_range.mp hi⟩).symm
    _ = ∑ i ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (c + 1),
        f (fun k => u k + zeta ^ (i + 1) * h1 k + zeta ^ (j + 1) * h2 k) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold standardLocalCorrectionValue
      apply Finset.sum_congr rfl
      intro j hj
      exact rfl
    _ = ∑ j ∈ Finset.range (c + 1), ∑ i ∈ Finset.range (c + 1),
        f (fun k => u k + zeta ^ (i + 1) * h1 k + zeta ^ (j + 1) * h2 k) := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (c + 1),
          standardLocalCorrectionValue (c := c) zeta f
            (u + zeta ^ (j + 1) • h2) h1 := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold standardLocalCorrectionValue
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, pow_succ]
      ring
    _ = standardLocalCorrectionValue (c := c) zeta f u h2 := by
      unfold standardLocalCorrectionValue
      apply Finset.sum_congr rfl
      intro i hi
      exact hBeq ⟨i, Finset.mem_range.mp hi⟩

/-- RS96 Lemma 7's bad-pair bound: two directions can give different intact
local-correction values only if one of the two translated root-test families
rejects. -/
theorem standardLocalCorrectionValue_collision_eventProb_le
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (f : (ι → F) → F) (u : ι → F) :
    Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
      standardLocalCorrectionValue (c := c) zeta f u hh.1 ≠
        standardLocalCorrectionValue (c := c) zeta f u hh.2) ≤
      2 * (c + 1) * Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) := by
  let A : Fin (c + 1) → (ι → F) × (ι → F) → Prop := fun i hh =>
    standardLowDegreeTestValue (c := c) zeta f
      (u + zeta ^ (i.1 + 1) • hh.1) hh.2 ≠ 0
  let B : Fin (c + 1) → (ι → F) × (ι → F) → Prop := fun i hh =>
    standardLowDegreeTestValue (c := c) zeta f
      (u + zeta ^ (i.1 + 1) • hh.2) hh.1 ≠ 0
  let E : (Fin (c + 1) ⊕ Fin (c + 1)) → (ι → F) × (ι → F) → Prop :=
    fun q => match q with
    | .inl i => A i
    | .inr i => B i
  have hcover : ∀ hh : (ι → F) × (ι → F),
      standardLocalCorrectionValue (c := c) zeta f u hh.1 ≠
        standardLocalCorrectionValue (c := c) zeta f u hh.2 →
        ∃ q, E q hh := by
    intro hh hdiff
    by_contra hnone
    push Not at hnone
    apply hdiff
    apply standardLocalCorrectionValue_eq_of_root_tests_eq_zero f u hh.1 hh.2
    · intro i
      have hzero : ¬ A i hh := hnone (Sum.inl i)
      simpa only [A] using not_ne_iff.mp hzero
    · intro i
      have hzero : ¬ B i hh := hnone (Sum.inr i)
      simpa only [B] using not_ne_iff.mp hzero
  have hEprob : ∀ q : Fin (c + 1) ⊕ Fin (c + 1), Probability.eventProb (E q) =
      Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) := by
    intro q
    rcases q with i | i
    · have hpow : zeta ^ (i.1 + 1) ≠ 0 :=
        pow_ne_zero _ (hzeta.ne_zero (by omega))
      simpa [E, A] using eventProb_affineScale_first_eq u (zeta ^ (i.1 + 1)) hpow
        (fun hh => standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0)
    · have hpow : zeta ^ (i.1 + 1) ≠ 0 :=
        pow_ne_zero _ (hzeta.ne_zero (by omega))
      simpa [E, B] using eventProb_affineScale_second_swap_eq u (zeta ^ (i.1 + 1)) hpow
        (fun hh => standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0)
  calc
    Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
        standardLocalCorrectionValue (c := c) zeta f u hh.1 ≠
          standardLocalCorrectionValue (c := c) zeta f u hh.2) ≤
        Probability.eventProb (fun hh => ∃ q, E q hh) :=
      Probability.eventProb_mono hcover
    _ ≤ (Fintype.card (Fin (c + 1) ⊕ Fin (c + 1)) : ℝ) *
        Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
          standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) :=
      PCP.DFKRS.DHK.eventProb_exists_le_card_mul E (fun q => le_of_eq (hEprob q))
    _ = 2 * (c + 1) * Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) := by
      rw [Fintype.card_sum]
      simp only [Fintype.card_fin]
      push_cast
      ring

/-- RS96 Theorem 5, Lemma 7 in the characteristic-two root presentation:
at each fixed point, the plurality correction agrees with the intact local
correction on all but the translated-root-test rejection mass. -/
theorem standardLowDegreePluralityCorrection_eventProb_ge_one_sub_collision
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (f : (ι → F) → F) (u : ι → F) :
    1 - 2 * (c + 1) * Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
      standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) ≤
      Probability.eventProb (fun v : ι → F =>
        standardLowDegreePluralityCorrection (c := c) zeta f u =
          standardLocalCorrectionValue (c := c) zeta f u v) := by
  have hcollision := standardLocalCorrectionValue_collision_eventProb_le
    (c := c) (zeta := zeta) hzeta f u
  have hplurality := eventProb_pair_eq_le_pluralityValue
    (fun v : ι → F => standardLocalCorrectionValue (c := c) zeta f u v)
  have htarget : Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
      standardLocalCorrectionValue (c := c) zeta f u hh.1 =
        standardLocalCorrectionValue (c := c) zeta f u hh.2) ≤
      Probability.eventProb (fun v : ι → F =>
        standardLowDegreePluralityCorrection (c := c) zeta f u =
          standardLocalCorrectionValue (c := c) zeta f u v) := by
    calc
      Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
          standardLocalCorrectionValue (c := c) zeta f u hh.1 =
            standardLocalCorrectionValue (c := c) zeta f u hh.2) ≤
          Probability.eventProb (fun v : ι → F =>
            standardLocalCorrectionValue (c := c) zeta f u v =
              PCP.ALMSS.pluralityValue
                (fun v : ι → F => standardLocalCorrectionValue (c := c) zeta f u v)) :=
        hplurality
      _ = Probability.eventProb (fun v : ι → F =>
          standardLowDegreePluralityCorrection (c := c) zeta f u =
            standardLocalCorrectionValue (c := c) zeta f u v) := by
        congr 1
        funext v
        apply propext
        simp only [standardLowDegreePluralityCorrection, eq_comm]
  rw [Probability.eventProb_not_eq_one_sub
    (fun hh : (ι → F) × (ι → F) =>
      standardLocalCorrectionValue (c := c) zeta f u hh.1 =
        standardLocalCorrectionValue (c := c) zeta f u hh.2)] at hcollision
  linarith

/-- The complementary form of RS96 Lemma 7: at a fixed point, a random local
correction disagrees with the plurality correction by at most the collision
bound. -/
theorem standardLowDegreePluralityCorrection_failure_eventProb_le_collision
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (f : (ι → F) → F) (u : ι → F) :
    Probability.eventProb (fun v : ι → F =>
      standardLowDegreePluralityCorrection (c := c) zeta f u ≠
        standardLocalCorrectionValue (c := c) zeta f u v) ≤
      2 * (c + 1) * Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) := by
  have hagree := standardLowDegreePluralityCorrection_eventProb_ge_one_sub_collision
    (c := c) (zeta := zeta) hzeta f u
  rw [Probability.eventProb_not_eq_one_sub
    (fun v : ι → F => standardLowDegreePluralityCorrection (c := c) zeta f u =
      standardLocalCorrectionValue (c := c) zeta f u v)]
  linarith

/-- The deterministic cancellation in RS96 Lemma 8: compatible plurality
correction samples and translated accepting tests imply the root `StdLDT`
identity for the correction. -/
theorem standardLowDegreeTestValue_eq_zero_of_plurality_samples
    {ι : Type*} [Fintype ι] [Fintype F] [CharP F 2]
    {c : ℕ} (zeta : F) (f g : (ι → F) → F) (x h h1 h2 : ι → F)
    (hg0 : g x = standardLocalCorrectionValue (c := c) zeta f x h1)
    (hg : ∀ i : Fin (c + 1), g (x + zeta ^ (i.1 + 1) • h) =
      standardLocalCorrectionValue (c := c) zeta f (x + zeta ^ (i.1 + 1) • h)
        (h1 + zeta ^ (i.1 + 1) • h2))
    (htest : ∀ j : Fin (c + 1),
      standardLowDegreeTestValue (c := c) zeta f (x + zeta ^ (j.1 + 1) • h1)
        (h + zeta ^ (j.1 + 1) • h2) = 0) :
    standardLowDegreeTestValue (c := c) zeta g x h = 0 := by
  have hsumzero : ∑ j ∈ Finset.range (c + 1),
      standardLowDegreeTestValue (c := c) zeta f (x + zeta ^ (j + 1) • h1)
        (h + zeta ^ (j + 1) • h2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact htest ⟨j, Finset.mem_range.mp hj⟩
  calc
    standardLowDegreeTestValue (c := c) zeta g x h =
        standardLocalCorrectionValue (c := c) zeta f x h1 +
          ∑ i ∈ Finset.range (c + 1),
            standardLocalCorrectionValue (c := c) zeta f (x + zeta ^ (i + 1) • h)
              (h1 + zeta ^ (i + 1) • h2) := by
      unfold standardLowDegreeTestValue
      rw [hg0]
      apply congrArg (fun q => standardLocalCorrectionValue (c := c) zeta f x h1 + q)
      apply Finset.sum_congr rfl
      intro i hi
      exact hg ⟨i, Finset.mem_range.mp hi⟩
    _ = ∑ j ∈ Finset.range (c + 1), f (x + zeta ^ (j + 1) • h1) +
        ∑ i ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (c + 1),
          f (fun k => x k + zeta ^ (i + 1) * h k +
            zeta ^ (j + 1) * h1 k + zeta ^ (i + 1) * zeta ^ (j + 1) * h2 k) := by
      unfold standardLocalCorrectionValue
      apply congrArg (fun q =>
        (∑ j ∈ Finset.range (c + 1), f (x + zeta ^ (j + 1) • h1)) + q)
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, pow_succ]
      ring
    _ = ∑ j ∈ Finset.range (c + 1),
        standardLowDegreeTestValue (c := c) zeta f (x + zeta ^ (j + 1) • h1)
          (h + zeta ^ (j + 1) • h2) := by
      rw [Finset.sum_comm]
      unfold standardLowDegreeTestValue
      rw [Finset.sum_add_distrib]
      apply congrArg (fun q =>
        (∑ j ∈ Finset.range (c + 1), f (x + zeta ^ (j + 1) • h1)) + q)
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, pow_succ]
      ring
    _ = 0 := hsumzero

/-- RS96 Lemma 8's finite good-sample witness.  At the paper threshold, the
base correction, all sheared translated corrections, and all translated
original tests hold simultaneously for some pair of directions. -/
theorem exists_standardLowDegreePluralityCorrection_samples
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (f : (ι → F) → F)
    (hsmall : Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
      standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) ≤
        1 / (2 * ((c : ℝ) + 2) ^ 2))
    (x h : ι → F) :
    ∃ h1 h2 : ι → F,
      standardLowDegreePluralityCorrection (c := c) zeta f x =
        standardLocalCorrectionValue (c := c) zeta f x h1 ∧
      (∀ i : Fin (c + 1),
        standardLowDegreePluralityCorrection (c := c) zeta f
            (x + zeta ^ (i.1 + 1) • h) =
          standardLocalCorrectionValue (c := c) zeta f
            (x + zeta ^ (i.1 + 1) • h)
              (h1 + zeta ^ (i.1 + 1) • h2)) ∧
      ∀ j : Fin (c + 1),
        standardLowDegreeTestValue (c := c) zeta f
          (x + zeta ^ (j.1 + 1) • h1)
          (h + zeta ^ (j.1 + 1) • h2) = 0 := by
  classical
  let R : ℝ := Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
    standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0)
  let G0 : (ι → F) × (ι → F) → Prop := fun hh =>
    standardLowDegreePluralityCorrection (c := c) zeta f x ≠
      standardLocalCorrectionValue (c := c) zeta f x hh.1
  let G : Fin (c + 1) → (ι → F) × (ι → F) → Prop := fun i hh =>
    standardLowDegreePluralityCorrection (c := c) zeta f
        (x + zeta ^ (i.1 + 1) • h) ≠
      standardLocalCorrectionValue (c := c) zeta f
        (x + zeta ^ (i.1 + 1) • h)
          (hh.1 + zeta ^ (i.1 + 1) • hh.2)
  let T : Fin (c + 1) → (ι → F) × (ι → F) → Prop := fun j hh =>
    standardLowDegreeTestValue (c := c) zeta f
      (x + zeta ^ (j.1 + 1) • hh.1)
      (h + zeta ^ (j.1 + 1) • hh.2) ≠ 0
  let A : Fin (c + 2) → (ι → F) × (ι → F) → Prop := fun i =>
    Fin.cases G0 G i
  let Bad : (ι → F) × (ι → F) → Prop := fun hh =>
    (∃ i, A i hh) ∨ ∃ j, T j hh
  have hG0 : Probability.eventProb G0 ≤ 2 * (c + 1) * R := by
    calc
      Probability.eventProb G0 = Probability.eventProb (fun v : ι → F =>
          standardLowDegreePluralityCorrection (c := c) zeta f x ≠
            standardLocalCorrectionValue (c := c) zeta f x v) := by
        exact PCP.DFKRS.DHK.eventProb_fst (β := ι → F)
          (fun v : ι → F =>
            standardLowDegreePluralityCorrection (c := c) zeta f x ≠
              standardLocalCorrectionValue (c := c) zeta f x v)
      _ ≤ 2 * (c + 1) * R := by
        simpa only [R] using
          standardLowDegreePluralityCorrection_failure_eventProb_le_collision
            (c := c) (zeta := zeta) hzeta f x
  have hG : ∀ i : Fin (c + 1), Probability.eventProb (G i) ≤ 2 * (c + 1) * R := by
    intro i
    let p : ι → F := x + zeta ^ (i.1 + 1) • h
    calc
      Probability.eventProb (G i) = Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
          standardLowDegreePluralityCorrection (c := c) zeta f p ≠
            standardLocalCorrectionValue (c := c) zeta f p hh.1) := by
        simpa only [G, p] using eventProb_affineShear_first_eq
          (zeta ^ (i.1 + 1))
          (fun hh : (ι → F) × (ι → F) =>
            standardLowDegreePluralityCorrection (c := c) zeta f p ≠
              standardLocalCorrectionValue (c := c) zeta f p hh.1)
      _ = Probability.eventProb (fun v : ι → F =>
            standardLowDegreePluralityCorrection (c := c) zeta f p ≠
            standardLocalCorrectionValue (c := c) zeta f p v) := by
        simpa using PCP.DFKRS.DHK.eventProb_fst
          (fun v : ι → F =>
            standardLowDegreePluralityCorrection (c := c) zeta f p ≠
              standardLocalCorrectionValue (c := c) zeta f p v)
      _ ≤ 2 * (c + 1) * R := by
        simpa only [R, p] using
          standardLowDegreePluralityCorrection_failure_eventProb_le_collision
            (c := c) (zeta := zeta) hzeta f p
  have hT : ∀ j : Fin (c + 1), Probability.eventProb (T j) = R := by
    intro j
    have hpow : zeta ^ (j.1 + 1) ≠ 0 :=
      pow_ne_zero _ (hzeta.ne_zero (by omega))
    simpa only [T, R] using eventProb_affineScale_both_eq x h
      (zeta ^ (j.1 + 1)) hpow
      (fun hh : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0)
  have hA : ∀ i : Fin (c + 2), Probability.eventProb (A i) ≤ 2 * (c + 1) * R := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact hG0
    · intro j
      exact hG j
  have hBad : Probability.eventProb Bad ≤
      ((c : ℝ) + 1) * (2 * (c : ℝ) + 5) * R := by
    calc
      Probability.eventProb Bad ≤ Probability.eventProb (fun hh => ∃ i, A i hh) +
          Probability.eventProb (fun hh => ∃ j, T j hh) := by
        exact PCP.DFKRS.DHK.eventProb_or_le _ _
      _ ≤ (Fintype.card (Fin (c + 2)) : ℝ) * (2 * (c + 1) * R) +
          (Fintype.card (Fin (c + 1)) : ℝ) * R := by
        exact add_le_add
          (PCP.DFKRS.DHK.eventProb_exists_le_card_mul A hA)
          (PCP.DFKRS.DHK.eventProb_exists_le_card_mul T (fun j => le_of_eq (hT j)))
      _ = ((c : ℝ) + 1) * (2 * (c : ℝ) + 5) * R := by
        simp only [Fintype.card_fin]
        push_cast
        ring
  have hRsmall : R ≤ 1 / (2 * ((c : ℝ) + 2) ^ 2) := by
    simpa only [R] using hsmall
  have hBadlt : Probability.eventProb Bad < 1 := by
    calc
      Probability.eventProb Bad ≤ ((c : ℝ) + 1) * (2 * (c : ℝ) + 5) * R := hBad
      _ ≤ ((c : ℝ) + 1) * (2 * (c : ℝ) + 5) *
          (1 / (2 * ((c : ℝ) + 2) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hRsmall
        positivity
      _ < 1 := by
        have hpos : 0 < (2 : ℝ) * ((c : ℝ) + 2) ^ 2 := by positivity
        calc
          ((c : ℝ) + 1) * (2 * (c : ℝ) + 5) *
              (1 / (2 * ((c : ℝ) + 2) ^ 2)) =
              (((c : ℝ) + 1) * (2 * (c : ℝ) + 5)) /
                (2 * ((c : ℝ) + 2) ^ 2) := by ring
          _ < 1 := (div_lt_one₀ hpos).mpr (by
            nlinarith [sq_nonneg ((c : ℝ) + 2)])
  have hgood : ∃ hh : (ι → F) × (ι → F), ¬ Bad hh := by
    by_contra hnone
    push Not at hnone
    have hone : Probability.eventProb Bad = 1 := by
      unfold Probability.eventProb Probability.avg
      simp [hnone, Fintype.card_ne_zero]
    linarith
  rcases hgood with ⟨hh, hgood⟩
  refine ⟨hh.1, hh.2, ?_, ?_, ?_⟩
  · exact not_ne_iff.mp (fun h => hgood (Or.inl ⟨0, h⟩))
  · intro i
    exact not_ne_iff.mp (fun h => hgood (Or.inl ⟨i.succ, h⟩))
  · intro j
    exact not_ne_iff.mp (fun h => hgood (Or.inr ⟨j, h⟩))

/-- RS96 Theorem 5, Lemma 8: below the paper threshold, the plurality
correction satisfies the root `StdLDT` identity at every point and direction. -/
theorem standardLowDegreePluralityCorrection_test_eq_zero
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (f : (ι → F) → F)
    (hsmall : Probability.eventProb (fun hh : (ι → F) × (ι → F) =>
      standardLowDegreeTestValue (c := c) zeta f hh.1 hh.2 ≠ 0) ≤
        1 / (2 * ((c : ℝ) + 2) ^ 2))
    (x h : ι → F) :
    standardLowDegreeTestValue (c := c) zeta
      (standardLowDegreePluralityCorrection (c := c) zeta f) x h = 0 := by
  obtain ⟨h1, h2, hg0, hg, htest⟩ :=
    exists_standardLowDegreePluralityCorrection_samples
      (c := c) (zeta := zeta) hzeta f hsmall x h
  exact standardLowDegreeTestValue_eq_zero_of_plurality_samples zeta f
    (standardLowDegreePluralityCorrection (c := c) zeta f) x h h1 h2 hg0 hg htest

/-- RS96 Theorem 5, Lemma 6 in the characteristic-two root presentation: the
plurality correction is within twice the standard low-degree-test rejection
mass of the received table. -/
theorem standardLowDegreePluralityCorrection_eventProb_le_two_mul_reject
    {ι : Type*} [Fintype ι] [Fintype F] [DecidableEq ι] [DecidableEq F]
    [CharP F 2] {c : ℕ} (zeta : F) (f : (ι → F) → F) :
    Probability.eventProb (fun u : ι → F =>
      f u ≠ standardLowDegreePluralityCorrection (c := c) zeta f u) ≤
      2 * Probability.eventProb (fun uv : (ι → F) × (ι → F) =>
        standardLowDegreeTestValue (c := c) zeta f uv.1 uv.2 ≠ 0) := by
  classical
  have avg_const_mul (a : ℝ) (g : (ι → F) → ℝ) :
      Probability.avg (fun x => a * g x) = a * Probability.avg g := by
    unfold Probability.avg
    rw [← Finset.mul_sum, mul_div_assoc]
  have avg_mono {a b : (ι → F) → ℝ}
      (h : ∀ x, a x ≤ b x) : Probability.avg a ≤ Probability.avg b := by
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
  have add_eq_zero_iff_eq {a b : F} : a + b = 0 ↔ b = a := by
    have htwo : a + a = 0 := by
      rw [← two_mul]
      exact mul_eq_zero_of_left (CharP.cast_eq_zero F 2) a
    constructor
    · intro h
      exact (eq_neg_of_add_eq_zero_right h).trans
        (eq_neg_of_add_eq_zero_left htwo).symm
    · intro h
      rw [h]
      exact htwo
  set eta : (ι → F) → ℝ := fun u =>
    Probability.eventProb (fun v : ι → F =>
      standardLocalCorrectionValue (c := c) zeta f u v ≠ f u) with heta
  have hreject : Probability.eventProb (fun uv : (ι → F) × (ι → F) =>
      standardLowDegreeTestValue (c := c) zeta f uv.1 uv.2 ≠ 0) = Probability.avg eta := by
    rw [Probability.eventProb_prod_eq_avg_right]
    congr 1
    funext u
    rw [heta]
    congr 1
    funext v
    simp only [standardLowDegreeTestValue, standardLocalCorrectionValue]
    apply propext
    exact not_congr add_eq_zero_iff_eq
  set E : (ι → F) → Prop := fun u =>
    f u ≠ standardLowDegreePluralityCorrection (c := c) zeta f u
  have hEhalf : ∀ u, E u → (1 / 2 : ℝ) ≤ eta u := by
    intro u hu
    have hne : PCP.ALMSS.pluralityValue
        (fun v : ι → F => standardLocalCorrectionValue (c := c) zeta f u v) ≠ f u := by
      simpa [standardLowDegreePluralityCorrection] using (Ne.symm hu)
    have hhalf := PCP.ALMSS.eventProb_eq_le_half_of_pluralityValue_ne
      (fun v : ι → F => standardLocalCorrectionValue (c := c) zeta f u v) hne
    have hsplit : Probability.eventProb (fun v : ι → F =>
        standardLocalCorrectionValue (c := c) zeta f u v ≠ f u) =
        1 - Probability.eventProb (fun v : ι → F =>
          standardLocalCorrectionValue (c := c) zeta f u v = f u) :=
      Probability.eventProb_not_eq_one_sub _
    change (1 / 2 : ℝ) ≤ Probability.eventProb (fun v : ι → F =>
      standardLocalCorrectionValue (c := c) zeta f u v ≠ f u)
    rw [hsplit]
    linarith
  have hpoint : ∀ u, (if E u then (1 / 2 : ℝ) else 0) ≤ eta u := by
    intro u
    by_cases hu : E u
    · simp only [hu, ite_true]
      exact hEhalf u hu
    · simp only [hu, ite_false]
      exact Probability.eventProb_nonneg _
  have havg : Probability.avg (fun u => if E u then (1 / 2 : ℝ) else 0) =
      (1 / 2) * Probability.eventProb E := by
    unfold Probability.eventProb
    rw [← avg_const_mul]
    exact Probability.avg_eq_of_const (fun u => by by_cases hu : E u <;> simp [hu])
  have hmarkov : (1 / 2 : ℝ) * Probability.eventProb E ≤ Probability.avg eta := by
    rw [← havg]
    exact avg_mono hpoint
  rw [hreject]
  have hdist : Probability.eventProb (fun u : ι → F =>
      f u ≠ standardLowDegreePluralityCorrection (c := c) zeta f u) = Probability.eventProb E := rfl
  rw [hdist]
  linarith

/-- The finite disagreement count between a table and a bounded-degree
multivariate polynomial. -/
noncomputable def standardLowDegreeDisagreementCard {ι : Type*} [Fintype ι]
    [Fintype F] {c : ℕ} (f : (ι → F) → F)
    (Q : MvPolynomial.restrictTotalDegree ι F c) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => f x ≠ MvPolynomial.eval x Q.1).card

/-- The paper's degree-`c` polynomial closest to a received finite table,
chosen by its exact disagreement cardinality. -/
noncomputable def standardLowDegreeNearestPolynomial {ι : Type*} [Fintype ι]
    [Fintype F] (c : ℕ) (f : (ι → F) → F) :
    MvPolynomial.restrictTotalDegree ι F c :=
  let _ : Finite (MvPolynomial.restrictTotalDegree ι F c) := Module.finite_of_finite F
  Classical.choose (Finite.exists_min fun Q : MvPolynomial.restrictTotalDegree ι F c =>
    standardLowDegreeDisagreementCard f Q)

/-- The selected degree-`c` polynomial minimizes the paper's finite
disagreement count among all degree-`c` candidates. -/
theorem standardLowDegreeNearestPolynomial_card_le {ι : Type*} [Fintype ι]
    [Fintype F] (c : ℕ) (f : (ι → F) → F)
    (Q : MvPolynomial.restrictTotalDegree ι F c) :
    standardLowDegreeDisagreementCard f (standardLowDegreeNearestPolynomial c f) ≤
      standardLowDegreeDisagreementCard f Q := by
  let _ : Finite (MvPolynomial.restrictTotalDegree ι F c) := Module.finite_of_finite F
  exact Classical.choose_spec (Finite.exists_min fun R :
    MvPolynomial.restrictTotalDegree ι F c => standardLowDegreeDisagreementCard f R) Q

/-- The closest degree-`c` polynomial also minimizes normalized disagreement
probability among all degree-`c` candidates. -/
theorem standardLowDegreeNearestPolynomial_eventProb_le {ι : Type*} [Fintype ι]
    [Fintype F] (c : ℕ) (f : (ι → F) → F)
    (Q : MvPolynomial.restrictTotalDegree ι F c) :
    letI : DecidableEq ι := Classical.decEq _
    letI : DecidableEq F := Classical.decEq _
    Probability.eventProb (fun x : ι → F =>
      f x ≠ MvPolynomial.eval x (standardLowDegreeNearestPolynomial c f).1) ≤
      Probability.eventProb (fun x : ι → F => f x ≠ MvPolynomial.eval x Q.1) := by
  let _ : DecidableEq ι := Classical.decEq _
  let _ : DecidableEq F := Classical.decEq _
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  have hcard : (Finset.univ.filter fun x : ι → F =>
      f x ≠ MvPolynomial.eval x (standardLowDegreeNearestPolynomial c f).1).card ≤
      (Finset.univ.filter fun x : ι → F => f x ≠ MvPolynomial.eval x Q.1).card := by
    simpa only [standardLowDegreeDisagreementCard] using
      standardLowDegreeNearestPolynomial_card_le c f Q
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- The set-multilinear encoding of an honest affine-line restriction agrees
with the original polynomial at the corresponding line point. -/
theorem setMultilinearEncode_affineLineRestriction_eval {m m1 c : ℕ}
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (hline : (affineLineRestriction P a b).natDegree < m1 ^ c) (x : F) :
    MvPolynomial.eval (setMultilinearPoint m1 c x)
      (setMultilinearEncode m1 c hm1 (affineLineRestriction P a b) hline) =
      MvPolynomial.eval (fun i => a i + x * b i) P := by
  rw [setMultilinearEncode_eval m1 c hm1 (affineLineRestriction P a b) hline x]
  exact affineLineRestriction_eval P a b x

/-- Algorithm 4's honest encoded-line equality under the paper's total-degree
and encoding-parameter bounds. -/
theorem setMultilinearEncode_affineLineRestriction_eval_of_totalDegree_le
    {m m1 c d : ℕ} (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (a b : Fin m → F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) (x : F) :
    MvPolynomial.eval (setMultilinearPoint m1 c x)
      (setMultilinearEncode m1 c hm1 (affineLineRestriction P a b)
        (lt_of_le_of_lt
          ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd)) =
      MvPolynomial.eval (fun i => a i + x * b i) P := by
  exact setMultilinearEncode_affineLineRestriction_eval hm1 P a b
    (lt_of_le_of_lt
      ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd) x

/-- Algorithm 4's honest local correction of the encoded line at the paper's
possibly nonuniform point `Phi(x)`. -/
theorem standardLocalCorrectionValue_setMultilinearEncode_affineLineRestriction_eq
    {m m1 c d : ℕ} [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) (x : F)
    (v : Fin c × Fin m1 → F) :
    standardLocalCorrectionValue (c := c) zeta
      (fun w => MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P a b)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd)))
      (setMultilinearPoint m1 c x) v = MvPolynomial.eval (fun i => a i + x * b i) P := by
  let hline : (affineLineRestriction P a b).natDegree < m1 ^ c :=
    lt_of_le_of_lt ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd
  let Q := setMultilinearEncode m1 c hm1 (affineLineRestriction P a b) hline
  change standardLocalCorrectionValue (c := c) zeta (fun w => MvPolynomial.eval w Q)
    (setMultilinearPoint m1 c x) v = MvPolynomial.eval (fun i => a i + x * b i) P
  calc
    standardLocalCorrectionValue (c := c) zeta (fun w => MvPolynomial.eval w Q)
        (setMultilinearPoint m1 c x) v =
        MvPolynomial.eval (setMultilinearPoint m1 c x) Q :=
      standardLocalCorrectionValue_mvPolynomial_eq hc hzeta Q
        (setMultilinearEncode_totalDegree_le m1 c hm1 _ _) _ _
    _ = MvPolynomial.eval (fun i => a i + x * b i) P := by
      exact setMultilinearEncode_affineLineRestriction_eval hm1 P a b hline x

/-- Algorithm 4's honest encoded line local correction is rejected with
probability zero over the correction direction. -/
theorem standardLocalCorrectionValue_setMultilinearEncode_affineLineRestriction_reject_eventProb_eq_zero
    {m m1 c d : ℕ} [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (a b : Fin m → F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) (x : F) :
    Probability.eventProb (fun v : Fin c × Fin m1 → F =>
      standardLocalCorrectionValue (c := c) zeta
        (fun w => MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P a b)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd)))
        (setMultilinearPoint m1 c x) v ≠ MvPolynomial.eval (fun i => a i + x * b i) P) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro v hbad
  exact hbad
    (standardLocalCorrectionValue_setMultilinearEncode_affineLineRestriction_eq
      hc hzeta hm1 P a b hP hd x v)

/-- The Lemma 3.3 syntactic check accepts every set-multilinear encoding from
Definition 3.1. -/
theorem standardLowDegreeTestValue_setMultilinearEncode_eq_zero
    {m1 c : ℕ} [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (p : Polynomial F) (hdegree : p.natDegree < m1 ^ c)
    (u v : Fin c × Fin m1 → F) :
    standardLowDegreeTestValue (c := c) zeta
      (fun w => MvPolynomial.eval w (setMultilinearEncode m1 c hm1 p hdegree)) u v = 0 := by
  exact standardLowDegreeTestValue_mvPolynomial_eq_zero hc hzeta
    (setMultilinearEncode m1 c hm1 p hdegree)
    (setMultilinearEncode_totalDegree_le m1 c hm1 p hdegree) u v

/-- The syntactic test rejects an honest set-multilinear encoding with
probability zero. -/
theorem standardLowDegreeTestValue_setMultilinearEncode_reject_eventProb_eq_zero
    {m1 c : ℕ} [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (p : Polynomial F) (hdegree : p.natDegree < m1 ^ c) :
    Probability.eventProb (fun uv :
      (Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) =>
      standardLowDegreeTestValue (c := c) zeta
        (fun w => MvPolynomial.eval w (setMultilinearEncode m1 c hm1 p hdegree))
        uv.1 uv.2 ≠ 0) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  intro uv hbad
  exact hbad
    (standardLowDegreeTestValue_setMultilinearEncode_eq_zero
      hc hzeta hm1 p hdegree uv.1 uv.2)

/-- Algorithm 4's two reject conditions for one fixed sample tuple. -/
def warmupLowDegreeReject {m m1 c : ℕ} (zeta : F)
    (f : (Fin m → F) → F)
    (g : ((Fin m → F) × (Fin m → F)) → (Fin c × Fin m1 → F) → F)
    (a b : Fin m → F) (u v : Fin c × Fin m1 → F) (x : F) : Prop :=
  standardLowDegreeTestValue (c := c) zeta (g (a, b)) u v ≠ 0 ∨
    standardLocalCorrectionValue (c := c) zeta (g (a, b))
      (setMultilinearPoint m1 c x) v ≠ f (fun i => a i + x * b i)

/-- Algorithm 4 accepts every fixed sample tuple for the honest polynomial
and its encoded lines table. -/
theorem warmupLowDegreeReject_honest_not {m m1 c d : ℕ} [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hm1 : 2 ≤ m1) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a b : Fin m → F) (u v : Fin c × Fin m1 → F) (x : F) :
    ¬ warmupLowDegreeReject (c := c) zeta
      (fun y => MvPolynomial.eval y P)
      (fun ab w => MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))
      a b u v x := by
  unfold warmupLowDegreeReject
  rintro (hsyntactic | hcorrection)
  · exact hsyntactic
      (standardLowDegreeTestValue_setMultilinearEncode_eq_zero hc hzeta hm1
        (affineLineRestriction P a b)
        (lt_of_le_of_lt
          ((affineLineRestriction_natDegree_le_totalDegree P a b).trans hP) hd) u v)
  · exact hcorrection
      (standardLocalCorrectionValue_setMultilinearEncode_affineLineRestriction_eq
        hc hzeta hm1 P a b hP hd x v)

/-- Algorithm 4's honest reject event has probability zero over its complete
finite sample tuple, including the nonzero line parameter. -/
theorem warmupLowDegreeReject_honest_eventProb_eq_zero {m m1 c d : ℕ}
    [DecidableEq F] [Fintype F] [CharP F 2] (hc : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) :
    Probability.eventProb (fun sample :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) × Fˣ =>
      warmupLowDegreeReject (c := c) zeta
        (fun y => MvPolynomial.eval y P)
        (fun ab w => MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))
        sample.1.1 sample.1.2 sample.2.1.1 sample.2.1.2 sample.2.2) = 0 := by
  apply (Probability.eventProb_eq_zero_iff_forall_not _).mpr
  rintro ⟨⟨a, b⟩, ⟨⟨u, v⟩, x⟩⟩ hreject
  exact warmupLowDegreeReject_honest_not hc hzeta hm1 P hP hd a b u v x hreject

/-- The complete random sample of Algorithm 5, including the two independent
HadTest samples used by its first two checks. -/
structure NewLDTTestSample (m m1 c t r : ℕ) where
  a : Fin m → F
  b : Fin m → F
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  alpha : Fin (c + 2) ↪ F
  lambda : Fˣ
  L : HomogeneousHadamardQuery t
  baseHadamardSample : DegreeHadamardTestSample t r
  lineHadamardSample : DegreeHadamardTestSample t r

/-- The independent randomness left after exposing Algorithm 5's base point
and first HadTest sample. -/
abbrev NewLDTBaseHadamardRest (m m1 c t r : ℕ) : Type _ :=
  (Fin m → F) × (Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
    (Fin (c + 2) ↪ F) × Fˣ ×
    HomogeneousHadamardQuery t × DegreeHadamardTestSample t r

/-- An address in Algorithm 5's lines table: a line `(a, b)` in `F^m` together with a point of
`F^(c × m1)`. -/
abbrev NewLDTLineAddress (m m1 c : ℕ) : Type _ :=
  ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F)

/-- The independent randomness left after exposing an Algorithm 5 line-table
address and its line HadTest sample. -/
abbrev NewLDTLineHadamardRest (m1 c t r : ℕ) : Type _ :=
  (Fin c × Fin m1 → F) × (Fin (c + 2) ↪ F) × Fˣ ×
    HomogeneousHadamardQuery t × DegreeHadamardTestSample t r

/-- Reindex Algorithm 5's full sample by its base-HadTest marginal and the
independent remaining randomness. -/
def newLDTBaseHadamardSampleEquiv (m m1 c t r : ℕ) :
    NewLDTTestSample (F := F) m m1 c t r ≃
      ((Fin m → F) × DegreeHadamardTestSample t r) ×
        NewLDTBaseHadamardRest (F := F) m m1 c t r where
  toFun s := ((s.a, s.baseHadamardSample),
    (s.b, s.u, s.v, s.alpha, s.lambda, s.L, s.lineHadamardSample))
  invFun s := ⟨s.1.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
    s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.1.2, s.2.2.2.2.2.2.2⟩
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨a, baseHadamardSample⟩,
      ⟨b, u, v, alpha, lambda, L, lineHadamardSample⟩⟩
    rfl

/-- Reindex Algorithm 5's full sample by its line-table address and second
HadTest sample. -/
def newLDTLineHadamardSampleEquiv (m m1 c t r : ℕ) :
    NewLDTTestSample (F := F) m m1 c t r ≃
      (NewLDTLineAddress (F := F) m m1 c × DegreeHadamardTestSample t r) ×
        NewLDTLineHadamardRest (F := F) m1 c t r where
  toFun s := ((((s.a, s.b), s.u), s.lineHadamardSample),
    (s.v, s.alpha, s.lambda, s.L, s.baseHadamardSample))
  invFun s := ⟨s.1.1.1.1, s.1.1.1.2, s.1.1.2, s.2.1, s.2.2.1,
    s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, s.1.2⟩
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨⟨a, b⟩, u⟩, lineHadamardSample⟩,
      ⟨v, alpha, lambda, L, baseHadamardSample⟩⟩
    rfl

/-- Reindex Algorithm 5's complete sample by the four variables of Lemma
4.7's first summand and its independent unused coordinates. -/
def newLDTFirstSummandSampleEquiv (m m1 c t r : ℕ) :
    NewLDTTestSample (F := F) m m1 c t r ≃
      (((Fin m → F) × ((Fin m → F) × Fˣ)) × HomogeneousHadamardQuery t) ×
        ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
          ((Fin (c + 2) ↪ F) ×
            (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) where
  toFun s := (((s.a, (s.b, s.lambda)), s.L),
    (s.u, (s.v, (s.alpha, (s.baseHadamardSample, s.lineHadamardSample)))))
  invFun s := ⟨s.1.1.1, s.1.1.2.1, s.2.1, s.2.2.1, s.2.2.2.1,
    s.1.1.2.2, s.1.2, s.2.2.2.2.1, s.2.2.2.2.2⟩
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨⟨a, ⟨b, lambda⟩⟩, L⟩,
      ⟨u, ⟨v, ⟨alpha, ⟨baseHadamardSample, lineHadamardSample⟩⟩⟩⟩⟩
    rfl

/-- Reindex Algorithm 5's full sample by the exact variables of Lemma 4.7's
third summand and the independent coordinates unused by that event. -/
def newLDTThirdSummandSampleEquiv (m m1 c t r : ℕ) :
    NewLDTTestSample (F := F) m m1 c t r ≃
      (Fˣ × (((Fin m → F) × (Fin m → F)) ×
        ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t))) ×
        ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
          (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) where
  toFun s := ((s.lambda, ((s.a, s.b), (s.v, s.L))),
    (s.u, (s.alpha, (s.baseHadamardSample, s.lineHadamardSample))))
  invFun s := ⟨s.1.2.1.1, s.1.2.1.2, s.2.1, s.1.2.2.1, s.2.2.1,
    s.1.1, s.1.2.2.2, s.2.2.2.1, s.2.2.2.2⟩
  left_inv := by
    intro s
    cases s
    rfl
  right_inv := by
    intro s
    rcases s with ⟨⟨lambda, ⟨⟨a, b⟩, ⟨v, L⟩⟩⟩,
      ⟨u, ⟨alpha, ⟨baseHadamardSample, lineHadamardSample⟩⟩⟩⟩
    rfl

/-- The product enumeration of Algorithm 5's complete sampler. -/
@[instance_reducible] noncomputable def newLDTTestSampleFintype (m m1 c t r : ℕ)
    [Fintype F] [Fintype Fˣ] : Fintype (NewLDTTestSample (F := F) m m1 c t r) := by
  let e : NewLDTTestSample (F := F) m m1 c t r ≃
      (Fin m → F) × ((Fin m → F) × ((Fin c × Fin m1 → F) ×
        ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
          (Fˣ × (HomogeneousHadamardQuery t ×
            (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))))))) :=
    {
    toFun := fun s => ⟨s.a, s.b, s.u, s.v, s.alpha, s.lambda, s.L,
      s.baseHadamardSample, s.lineHadamardSample⟩
    invFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
      s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
      s.2.2.2.2.2.2.2.2⟩
    left_inv := by
      intro s
      cases s
      rfl
    right_inv := by
      intro s
      rcases s with ⟨a, b, u, v, alpha, lambda, L, baseHadamardSample,
        lineHadamardSample⟩
      rfl
    }
  exact Fintype.ofEquiv _ e.symm

/-- Algorithm 5's four reject conditions on one complete sample. -/
def newLDTReject {m m1 c t r : ℕ} (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r) : Prop :=
  ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample ∨
    ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample ∨
    standardLowDegreeTestValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
      s.u s.v ≠ 0 ∨
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
      (setMultilinearPoint m1 c s.lambda) s.v ≠
        f (fun i => s.a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr s.L)

/-- Algorithm 5 with the corrected randomized barycentric syntactic branch.
The root-based local correction is intentionally unchanged. -/
def weightedNewLDTReject {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r) : Prop :=
  ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample ∨
    ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample ∨
    weightedLowDegreeBinaryTestValue basis hr s.alpha
      (fun w => g (s.a, s.b) w) s.u s.v s.L ≠ 0 ∨
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
      (setMultilinearPoint m1 c s.lambda) s.v ≠
        f (fun i => s.a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr s.L)

/-- The random choices of corrected Algorithm 6 after its evaluation point
and homogeneous query have been fixed. -/
structure WeightedNewLCTestSample (m m1 c t r : ℕ) where
  b : Fin m → F
  u : Fin c × Fin m1 → F
  v : Fin c × Fin m1 → F
  alpha : Fin (c + 2) ↪ F
  lambda : Fˣ
  lineHadamardSample : DegreeHadamardTestSample t r

/-- The product enumeration of the corrected Algorithm 6 sampler. -/
@[instance_reducible] noncomputable def weightedNewLCTestSampleFintype (m m1 c t r : ℕ)
    [Fintype F] [Fintype Fˣ] : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) := by
  let e : WeightedNewLCTestSample (F := F) m m1 c t r ≃
      (Fin m → F) × ((Fin c × Fin m1 → F) × ((Fin c × Fin m1 → F) ×
        ((Fin (c + 2) ↪ F) × (Fˣ × DegreeHadamardTestSample t r)))) :=
    {
      toFun := fun s => ⟨s.b, s.u, s.v, s.alpha, s.lambda, s.lineHadamardSample⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        rcases s with ⟨b, u, v, alpha, lambda, lineHadamardSample⟩
        rfl
    }
  exact Fintype.ofEquiv _ e.symm

/-- The three rejection branches of corrected Algorithm 6.  Its syntactic
branch is the randomized barycentric test; the root local-correction branch
is used only to evaluate a table already certified by that test. -/
def weightedNewLCReject {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) : Prop :=
  ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample ∨
    weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
      s.u s.v L ≠ 0 ∨
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
      (setMultilinearPoint m1 c s.lambda) s.v ≠
        f (fun i => a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr L)

/-- The line Hadamard-test rejection is an exact marginal of corrected
Algorithm 6's rejection event at its fixed basepoint and query. -/
theorem weightedNewLC_lineHadReject_eventProb_le_weightedNewLCReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inl hs

/-- The weighted barycentric syntactic rejection is an exact marginal of
corrected Algorithm 6's rejection event at its fixed basepoint and query. -/
theorem weightedNewLC_syntaxReject_eventProb_le_weightedNewLCReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
        s.u s.v L ≠ 0) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inr (Or.inl hs)

/-- Reindexing the corrected Algorithm 6 sampler at fixed `a` identifies its
line-HadTest branch with the average of the corresponding line fibers. -/
theorem weightedNewLC_lineHadRejectProb_avg_eq_marginal
    {m m1 c t r : ℕ} [Fintype F]
    (hroom : c + 1 < Fintype.card F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) =
      Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
        ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let e : WeightedNewLCTestSample (F := F) m m1 c t r ≃
      (((Fin m → F) × (Fin c × Fin m1 → F)) × DegreeHadamardTestSample t r) ×
        ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) × Fˣ)) :=
    { toFun := fun s => (((s.b, s.u), s.lineHadamardSample), (s.v, (s.alpha, s.lambda)))
      invFun := fun p => ⟨p.1.1.1, p.1.1.2, p.2.1, p.2.2.1, p.2.2.2, p.1.2⟩
      left_inv := by intro s; cases s; rfl
      right_inv := by
        rintro ⟨⟨⟨b, u⟩, h⟩, ⟨v, alpha, lambda⟩⟩
        rfl }
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) × Fˣ)) :=
    ⟨(0, (alpha0, 1))⟩
  let E : ((Fin m → F) × (Fin c × Fin m1 → F)) ×
      DegreeHadamardTestSample t r → Prop := fun p =>
    ¬ degreeHadamardTestAccept hr (g (a, p.1.1) p.1.2) p.2
  have hevent : (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample) =
      fun s => E (e s).1 := by
    funext s
    rfl
  have havg : Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) = Probability.eventProb E := by
    exact (Probability.eventProb_prod_eq_avg_right E).symm
  calc
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) = Probability.eventProb E := havg
    _ = Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
        ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample) := by
      rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
      exact (PCP.DFKRS.DHK.eventProb_fst E).symm

/-- At a fixed basepoint, the average line-HadTest fiber rejection mass is
bounded by the complete corrected Algorithm 6 rejection probability. -/
theorem weightedNewLC_lineHadRejectProb_avg_le_weightedNewLCReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  calc
    Probability.avg (fun bw : (Fin m → F) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun h : DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr (g (a, bw.1) bw.2) h)) =
        Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
          ¬ degreeHadamardTestAccept hr (g (a, s.b) s.u) s.lineHadamardSample) :=
      weightedNewLC_lineHadRejectProb_avg_eq_marginal hroom hr g a
    _ ≤ Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) :=
      weightedNewLC_lineHadReject_eventProb_le_weightedNewLCReject
        basis zeta hr f g a L

/-- Reindexing the corrected Algorithm 6 sampler at fixed `a` identifies its
weighted syntax branch with the average of the barycentric line fibers. -/
theorem weightedNewLC_syntaxRejectProb_avg_eq_marginal
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F) =>
        weightedLowDegreeBinaryTestValue basis hr p.2 (fun w => g (a, b) w)
          p.1.1 p.1.2 L ≠ 0)) =
      Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
        weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
          s.u s.v L ≠ 0) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let e : WeightedNewLCTestSample (F := F) m m1 c t r ≃
      ((Fin m → F) × (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F))) × (Fˣ × DegreeHadamardTestSample t r) :=
    { toFun := fun s => ((s.b, ((s.u, s.v), s.alpha)), (s.lambda, s.lineHadamardSample))
      invFun := fun p => ⟨p.1.1, p.1.2.1.1, p.1.2.1.2, p.1.2.2, p.2.1, p.2.2⟩
      left_inv := by intro s; cases s; rfl
      right_inv := by
        rintro ⟨⟨b, ⟨⟨u, v⟩, alpha⟩⟩, ⟨lambda, h⟩⟩
        rfl }
  let : Nonempty (Fˣ × DegreeHadamardTestSample t r) := ⟨(1, default)⟩
  let E : (Fin m → F) × (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
      (Fin (c + 2) ↪ F)) → Prop := fun p =>
    weightedLowDegreeBinaryTestValue basis hr p.2.2 (fun w => g (a, p.1) w)
      p.2.1.1 p.2.1.2 L ≠ 0
  have hevent : (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
        s.u s.v L ≠ 0) = fun s => E (e s).1 := by
    funext s
    rfl
  have havg : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F) =>
        weightedLowDegreeBinaryTestValue basis hr p.2 (fun w => g (a, b) w)
          p.1.1 p.1.2 L ≠ 0)) = Probability.eventProb E := by
    exact (Probability.eventProb_prod_eq_avg_right E).symm
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F) =>
          weightedLowDegreeBinaryTestValue basis hr p.2 (fun w => g (a, b) w)
            p.1.1 p.1.2 L ≠ 0)) = Probability.eventProb E := havg
    _ = Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
        weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
          s.u s.v L ≠ 0) := by
      rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
      exact (PCP.DFKRS.DHK.eventProb_fst E).symm

/-- At a fixed basepoint and query, the average weighted barycentric syntax
mass is bounded by the complete corrected Algorithm 6 rejection probability. -/
theorem weightedNewLC_syntaxRejectProb_avg_le_weightedNewLCReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F) =>
        weightedLowDegreeBinaryTestValue basis hr p.2 (fun w => g (a, b) w)
          p.1.1 p.1.2 L ≠ 0)) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F) =>
          weightedLowDegreeBinaryTestValue basis hr p.2 (fun w => g (a, b) w)
            p.1.1 p.1.2 L ≠ 0)) =
        Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
          weightedLowDegreeBinaryTestValue basis hr s.alpha (fun w => g (a, s.b) w)
            s.u s.v L ≠ 0) :=
      weightedNewLC_syntaxRejectProb_avg_eq_marginal basis hr g a L
    _ ≤ Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) :=
      weightedNewLC_syntaxReject_eventProb_le_weightedNewLCReject
        basis zeta hr f g a L

/-- Corrected Algorithm 6's returned bit when none of its rejection branches
fires. -/
def weightedNewLCValue {m m1 c t r : ℕ} [Algebra (ZMod 2) F]
    (zeta : F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) : ZMod 2 :=
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
    (fun w => g (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
    (setMultilinearPoint m1 c 0) s.v

/-- Corrected Algorithm 6 has perfect completeness: for every fixed sample,
it accepts the honest tables and returns the requested degree-one Hadamard
value at its fixed physical point. -/
theorem weightedNewLC_honest_not_and_value {m m1 c d t r : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) m m1 c t r) :
    ¬ weightedNewLCReject (c := c) basis zeta hr
      (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
      (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
      a L s ∧
    weightedNewLCValue (c := c) zeta hr
      (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
      a L s =
      degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
        (homogeneousHadamardDegreeQuery hr L) := by
  let Q : MvPolynomial (Fin c × Fin m1) F :=
    setMultilinearEncode m1 c hm1 (affineLineRestriction P a s.b)
      (lt_of_le_of_lt
        ((affineLineRestriction_natDegree_le_totalDegree P a s.b).trans hP) hd)
  have hQ : Q.totalDegree ≤ c :=
    setMultilinearEncode_totalDegree_le m1 c hm1 _ _
  have hQzero : weightedLowDegreeTestValue s.alpha
      (fun w => MvPolynomial.eval w Q) s.u s.v = 0 :=
    weightedLowDegreeTestValue_mvPolynomial_eq_zero s.alpha Q hQ s.u s.v
  constructor
  · unfold weightedNewLCReject
    rintro (hline | hsyntactic | hcorrection)
    · exact hline (degreeHadamardSyntactic_hadTestAccept hr
        (degreeHadamardEncode_syntactic (basis.repr (MvPolynomial.eval s.u Q)))
        s.lineHadamardSample)
    · apply hsyntactic
      change weightedLowDegreeBinaryTestValue basis hr s.alpha
        (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q)))
        s.u s.v L = 0
      exact weightedLowDegreeBinaryTestValue_eq_zero_of_field_eq_zero
        basis hr s.alpha (fun w => MvPolynomial.eval w Q) s.u s.v L hQzero
    · exact hcorrection
        (standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
          basis hr hc hzeta hm1 P a s.b hP hd (s.lambda : F) s.v L)
  · unfold weightedNewLCValue
    simpa using
      (standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
        basis hr hc hzeta hm1 P a s.b hP hd (0 : F) s.v L)

/-- The corrected Algorithm 6 completeness conclusion on its complete sample
space: it never rejects and its returned value is always the requested
degree-one Hadamard encoding. -/
theorem weightedNewLC_honest_eventProb_eq_zero_and_value {m m1 c d t r : ℕ}
    [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun s =>
      weightedNewLCReject (c := c) basis zeta hr
        (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
        (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
        a L s) = 0 ∧
      Probability.eventProb (fun s =>
        weightedNewLCValue (c := c) zeta hr
          (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
            (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
              (lt_of_le_of_lt
                ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
          a L s ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (homogeneousHadamardDegreeQuery hr L)) = 0 := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  classical
  constructor
  · let E : WeightedNewLCTestSample (F := F) m m1 c t r → Prop := fun s =>
      weightedNewLCReject (c := c) basis zeta hr
        (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
        (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
        a L s
    change Probability.eventProb E = 0
    unfold Probability.eventProb Probability.avg
    have hsum : (∑ s : WeightedNewLCTestSample (F := F) m m1 c t r,
        if E s then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [E, (weightedNewLC_honest_not_and_value basis hr hc hzeta hm1 P hP hd a L s).1]
    rw [hsum]
    simp
  · let E : WeightedNewLCTestSample (F := F) m m1 c t r → Prop := fun s =>
      weightedNewLCValue (c := c) zeta hr
        (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
        a L s ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
          (homogeneousHadamardDegreeQuery hr L)
    change Probability.eventProb E = 0
    unfold Probability.eventProb Probability.avg
    rw [div_eq_zero_iff]
    exact Or.inl (by
      apply Finset.sum_eq_zero
      intro s _
      simp [E, (weightedNewLC_honest_not_and_value basis hr hc hzeta hm1 P hP hd a L s).2])

/-- The complete Algorithm 5 verifier accepts every fixed sample for the
honest base polynomial and honest encoded-lines table. -/
theorem newLDTReject_honest_not {m m1 c d t r : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (s : NewLDTTestSample (F := F) m m1 c t r) :
    ¬ newLDTReject (c := c) zeta hr
      (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
      (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
      s := by
  unfold newLDTReject
  rintro (hbase | hline | hsyntactic | hcorrection)
  · exact hbase (degreeHadamardSyntactic_hadTestAccept hr
      (degreeHadamardEncode_syntactic (basis.repr (MvPolynomial.eval s.a P)))
      s.baseHadamardSample)
  · exact hline (degreeHadamardSyntactic_hadTestAccept hr
      (degreeHadamardEncode_syntactic (basis.repr (MvPolynomial.eval s.u
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P s.a s.b)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P s.a s.b).trans hP) hd)))))
      s.lineHadamardSample)
  · exact hsyntactic
      (standardLowDegreeTestValue_degreeHadamardEncode_homogeneous_eq_zero
        basis hr hc hzeta s.L
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P s.a s.b)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P s.a s.b).trans hP) hd))
        (setMultilinearEncode_totalDegree_le m1 c hm1 _ _) s.u s.v)
  · exact hcorrection
      (standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
        basis hr hc hzeta hm1 P s.a s.b hP hd s.lambda s.v s.L)

/-- The complete Algorithm 5 reject event has probability zero for the honest
base polynomial and honest encoded-lines table. -/
theorem newLDTReject_honest_eventProb_eq_zero {m m1 c d t r : ℕ}
    [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s =>
      newLDTReject (c := c) zeta hr
        (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
        (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
        s) = 0 := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  classical
  unfold Probability.eventProb Probability.avg
  have hsum : (∑ s : NewLDTTestSample (F := F) m m1 c t r,
      if newLDTReject (c := c) zeta hr
          (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
          (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
            (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
              (lt_of_le_of_lt
                ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
          s then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [newLDTReject_honest_not basis hr hc hzeta hm1 P hP hd s]
  rw [hsum]
  simp

/-- The corrected Algorithm 5 verifier accepts every fixed sample for the
honest base polynomial and honest encoded-lines table. -/
theorem weightedNewLDTReject_honest_not {m m1 c d t r : ℕ}
    [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c)
    (s : NewLDTTestSample (F := F) m m1 c t r) :
    ¬ weightedNewLDTReject (c := c) basis zeta hr
      (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
      (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
        (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
          (lt_of_le_of_lt
            ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
      s := by
  let Q : MvPolynomial (Fin c × Fin m1) F :=
    setMultilinearEncode m1 c hm1 (affineLineRestriction P s.a s.b)
      (lt_of_le_of_lt
        ((affineLineRestriction_natDegree_le_totalDegree P s.a s.b).trans hP) hd)
  have hQ : Q.totalDegree ≤ c :=
    setMultilinearEncode_totalDegree_le m1 c hm1 _ _
  have hQzero : weightedLowDegreeTestValue s.alpha
      (fun w => MvPolynomial.eval w Q) s.u s.v = 0 :=
    weightedLowDegreeTestValue_mvPolynomial_eq_zero s.alpha Q hQ s.u s.v
  unfold weightedNewLDTReject
  rintro (hbase | hline | hsyntactic | hcorrection)
  · exact hbase (degreeHadamardSyntactic_hadTestAccept hr
      (degreeHadamardEncode_syntactic (basis.repr (MvPolynomial.eval s.a P)))
      s.baseHadamardSample)
  · exact hline (degreeHadamardSyntactic_hadTestAccept hr
      (degreeHadamardEncode_syntactic (basis.repr (MvPolynomial.eval s.u Q)))
      s.lineHadamardSample)
  · apply hsyntactic
    change weightedLowDegreeBinaryTestValue basis hr s.alpha
      (fun w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w Q)))
      s.u s.v s.L = 0
    exact weightedLowDegreeBinaryTestValue_eq_zero_of_field_eq_zero
      basis hr s.alpha (fun w => MvPolynomial.eval w Q) s.u s.v s.L hQzero
  · exact hcorrection
      (standardLocalCorrectionValue_degreeHadamardEncode_encodedLine_eq
        basis hr hc hzeta hm1 P s.a s.b hP hd s.lambda s.v s.L)

/-- The corrected complete Algorithm 5 reject event has probability zero for
the honest base polynomial and honest encoded-lines table. -/
theorem weightedNewLDTReject_honest_eventProb_eq_zero {m m1 c d t r : ℕ}
    [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r) (hc : Even c)
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hd : d < m1 ^ c) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s =>
      weightedNewLDTReject (c := c) basis zeta hr
        (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
        (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
          (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
            (lt_of_le_of_lt
              ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
        s) = 0 := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  classical
  unfold Probability.eventProb Probability.avg
  have hsum : (∑ s : NewLDTTestSample (F := F) m m1 c t r,
      if weightedNewLDTReject (c := c) basis zeta hr
          (fun y => degreeHadamardEncode (basis.repr (MvPolynomial.eval y P)))
          (fun ab w => degreeHadamardEncode (basis.repr (MvPolynomial.eval w
            (setMultilinearEncode m1 c hm1 (affineLineRestriction P ab.1 ab.2)
              (lt_of_le_of_lt
                ((affineLineRestriction_natDegree_le_totalDegree P ab.1 ab.2).trans hP) hd)))))
          s then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [weightedNewLDTReject_honest_not basis hr hc hzeta hm1 P hP hd s]
  rw [hsum]
  simp

/-- Claim 4.6's base-oracle correction: decode the nearest degree-Hadamard
coordinate vector through the fixed binary basis. -/
noncomputable def newLDTBaseCorrection {ι : Type*} {t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι) : F :=
  basis.equivFun.symm (degreeHadamardNearestPoint (f a))

/-- The field-valued nearest degree-Hadamard correction of one entry in
Algorithm 5's lines table. -/
noncomputable def newLDTLineCorrection {m m1 t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) (w : Fin c × Fin m1 → F) : F :=
  newLDTBaseCorrection basis (fun p :
    ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F) => g p.1 p.2) (ab, w)

/-- The encoded line correction is exactly the nearest degree-Hadamard
codeword of the received line-table word. -/
theorem degreeHadamardEncode_newLDTLineCorrection {m m1 c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) (w : Fin c × Fin m1 → F) :
    degreeHadamardEncode (r := r) (basis.repr (newLDTLineCorrection basis g ab w)) =
      degreeHadamardEncode (r := r) (degreeHadamardNearestPoint (g ab w)) := by
  funext Q
  congr
  funext i
  change basis.equivFun
      (basis.equivFun.symm (degreeHadamardNearestPoint (g ab w))) i =
    degreeHadamardNearestPoint (g ab w) i
  exact congrFun (basis.equivFun.apply_symm_apply _) i

/-- Averaging the corrected weighted syntax transport over line-table
addresses bounds the field test of the decoded line table by the received
binary syntax event and its ordinary line-table disagreement mass. -/
theorem newLDTLineCorrection_weightedFieldReject_half_le_binaryAdd_lineError_eventProb
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (hroom : c + 1 < Fintype.card F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) ×
          (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) =>
        weightedLowDegreeTestValue p.2.2 (newLDTLineCorrection basis g p.1)
          p.2.1.1 p.2.1.2 ≠ 0) ≤
      Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) ×
          ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) =>
        weightedLowDegreeBinaryTestValue basis hr p.2.1.2
          (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0) +
        (c + 2 : ℝ) * Probability.eventProb (fun p :
          ((Fin m → F) × (Fin m → F)) ×
            ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) =>
          g p.1 p.2.1 (homogeneousHadamardDegreeQuery hr p.2.2) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g p.1 p.2.1))
              (homogeneousHadamardDegreeQuery hr p.2.2)) := by
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty (Fin (c + 2) ↪ F) := ⟨alpha0⟩
  let : Nonempty (HomogeneousHadamardQuery t) := ⟨0⟩
  rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right,
    Probability.eventProb_prod_eq_avg_right]
  rw [← Probability.avg_mul_left]
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        (1 / 2 : ℝ) * Probability.eventProb (fun p :
          ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g ab) p.1.1 p.1.2 ≠ 0)) ≤
        Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p :
            (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
              (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr p.1.2
              (fun w => g ab w) p.1.1.1 p.1.1.2 p.2 ≠ 0) +
            (c + 2 : ℝ) * Probability.eventProb (fun p :
              (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
              g ab p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
                degreeHadamardEncode
                  (basis.repr (newLDTLineCorrection basis g ab p.1))
                  (homogeneousHadamardDegreeQuery hr p.2))) := by
      apply Probability.avg_le_avg
      intro ab
      exact weightedLowDegreeFieldReject_half_le_binaryAdd_lineError_eventProb
        (ι := Fin c × Fin m1) (c := c) basis hr
          (fun w => g ab w) (newLDTLineCorrection basis g ab)
    _ = Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p :
            (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
              (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr p.1.2
              (fun w => g ab w) p.1.1.1 p.1.1.2 p.2 ≠ 0)) +
        (c + 2 : ℝ) * Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p :
            (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            g ab p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g ab p.1))
                (homogeneousHadamardDegreeQuery hr p.2))) := by
      rw [Probability.avg_add, Probability.avg_mul_left]

/-- The corrected weighted syntax branch has the same marginal on the full
Algorithm 5 sampler, and is therefore bounded by its complete rejection
event. -/
theorem weightedNewLDTSyntaxReject_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) ×
          ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) =>
        weightedLowDegreeBinaryTestValue basis hr p.2.1.2
          (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let e : NewLDTTestSample (F := F) m m1 c t r ≃
      (((Fin m → F) × (Fin m → F)) ×
        ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t)) ×
        (Fˣ × (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r)) :=
    {
    toFun s := (((s.a, s.b), (((s.u, s.v), s.alpha), s.L)),
      (s.lambda, (s.baseHadamardSample, s.lineHadamardSample)))
    invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1.1.1, p.1.2.1.1.2, p.1.2.1.2,
      p.2.1, p.1.2.2, p.2.2.1, p.2.2.2⟩
    left_inv s := by cases s; rfl
    right_inv p := by cases p; rfl }
  let E : ((Fin m → F) × (Fin m → F)) ×
      ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) → Prop :=
    fun p => weightedLowDegreeBinaryTestValue basis hr p.2.1.2
      (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0
  have hsyntactic :
      Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        weightedLowDegreeBinaryTestValue basis hr s.alpha
          (fun w => g (s.a, s.b) w) s.u s.v s.L ≠ 0) = Probability.eventProb E := by
    have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        weightedLowDegreeBinaryTestValue basis hr s.alpha
          (fun w => g (s.a, s.b) w) s.u s.v s.L ≠ 0) = fun s => E (e s).1 := by
      funext s
      rfl
    rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
    exact PCP.DFKRS.DHK.eventProb_fst E
  calc
    Probability.eventProb (fun p :
        ((Fin m → F) × (Fin m → F)) ×
          ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) =>
        weightedLowDegreeBinaryTestValue basis hr p.2.1.2
          (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0) =
        Probability.eventProb E := rfl
    _ = Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        weightedLowDegreeBinaryTestValue basis hr s.alpha
          (fun w => g (s.a, s.b) w) s.u s.v s.L ≠ 0) := hsyntactic.symm
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
      apply Probability.eventProb_mono
      intro s hs
      exact Or.inr (Or.inr (Or.inl hs))

/-- The weighted field test of the corrected line table has the displayed
Algorithm 5 marginal. The soundness theorem below is stated for this field-test event. -/
theorem newLDTLineCorrection_weightedFieldReject_eventProb_eq_full_marginal
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
        (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F)) =>
        weightedLowDegreeTestValue p.2.2 (newLDTLineCorrection basis g p.1)
          p.2.1.1 p.2.1.2 ≠ 0) =
      Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        weightedLowDegreeTestValue s.alpha (newLDTLineCorrection basis g (s.a, s.b))
          s.u s.v ≠ 0) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let e : NewLDTTestSample (F := F) m m1 c t r ≃
      (((Fin m → F) × (Fin m → F)) ×
        (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F))) ×
        (Fˣ × HomogeneousHadamardQuery t ×
          (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r)) :=
    { toFun s := (((s.a, s.b), ((s.u, s.v), s.alpha)),
        (s.lambda, s.L, (s.baseHadamardSample, s.lineHadamardSample)))
      invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1.1, p.1.2.1.2, p.1.2.2,
        p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv s := by cases s; rfl
      right_inv p := by cases p; rfl }
  let : Nonempty (Fˣ × HomogeneousHadamardQuery t ×
      (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r)) :=
    ⟨(1, 0, default, default)⟩
  let E : ((Fin m → F) × (Fin m → F)) ×
      (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
        (Fin (c + 2) ↪ F)) → Prop := fun p =>
    weightedLowDegreeTestValue p.2.2 (newLDTLineCorrection basis g p.1)
      p.2.1.1 p.2.1.2 ≠ 0
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      weightedLowDegreeTestValue s.alpha (newLDTLineCorrection basis g (s.a, s.b))
        s.u s.v ≠ 0) = fun s => E (e s).1 := by
    funext s
    rfl
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
  exact (PCP.DFKRS.DHK.eventProb_fst E).symm

/-- The basis-decoded correction has exactly the nearest degree-Hadamard
evaluation table. -/
theorem degreeHadamardEncode_newLDTBaseCorrection {ι : Type*} {t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι) :
    degreeHadamardEncode (r := r) (basis.repr (newLDTBaseCorrection basis f a)) =
      degreeHadamardEncode (r := r) (degreeHadamardNearestPoint (f a)) := by
  funext Q
  congr
  funext i
  change basis.equivFun
      (basis.equivFun.symm (degreeHadamardNearestPoint (f a))) i =
    degreeHadamardNearestPoint (f a) i
  exact congrFun (basis.equivFun.apply_symm_apply _) i

/-- Claim 4.6's correction is no farther than any field-valued honest
degree-Hadamard table on a fixed base fiber. -/
theorem newLDTBaseCorrection_disagreement_card_le {ι : Type*} {t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι) (x : F) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Fintype.card {Q : DegreeHadamardQuery t r //
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q} ≤
      Fintype.card {Q : DegreeHadamardQuery t r //
        f a Q ≠ degreeHadamardEncode (basis.repr x) Q} := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  rw [degreeHadamardEncode_newLDTBaseCorrection]
  exact degreeHadamardNearestPoint_card_le (f a) (basis.repr x)

/-- The nearest-codeword comparison for Claim 4.6 after normalizing both
finite disagreement counts by the common query-space cardinality. -/
theorem newLDTBaseCorrection_disagreement_eventProb_le {ι : Type*} {t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι) (x : F) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q) ≤
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr x) Q) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  classical
  let _ : Fintype {Q : DegreeHadamardQuery t r //
    f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q} :=
    Subtype.fintype _
  let _ : Fintype {Q : DegreeHadamardQuery t r //
    f a Q ≠ degreeHadamardEncode (basis.repr x) Q} := Subtype.fintype _
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast newLDTBaseCorrection_disagreement_card_le basis f a x)
    (Nat.cast_nonneg _)

/-- Claim 4.6's HadTest rejection mass on one base-oracle fiber. -/
def newLDTBaseHadRejectProb {ι : Type*} {t r : ℕ} (hr : 1 ≤ r)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι) : ℝ :=
  Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
    ¬ degreeHadamardTestAccept hr (f a) s)

/-- On a Claim 4.6 good base fiber, the closest corrected table is no farther
than the fiber's HadTest rejection mass. -/
theorem newLDTBaseCorrection_disagreement_eventProb_le_rejectProb_of_lt_one_twentieth
    {ι : Type*} {t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) (a : ι)
    (hgood : newLDTBaseHadRejectProb hr f a < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q) ≤
      newLDTBaseHadRejectProb hr f a := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  obtain ⟨x, hx⟩ := degreeHadamardTest_soundness hr (f a) hgood
  let z : F := basis.equivFun.symm x
  have hencode : degreeHadamardEncode (r := r) (basis.repr z) =
      degreeHadamardEncode (r := r) x := by
    funext Q
    congr
    funext i
    change basis.equivFun z i = x i
    exact congrFun (basis.equivFun.apply_symm_apply x) i
  calc
    Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q) ≤
        Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
          f a Q ≠ degreeHadamardEncode (basis.repr z) Q) :=
      newLDTBaseCorrection_disagreement_eventProb_le basis f a z
    _ = Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
          f a Q ≠ degreeHadamardEncode x Q) := by rw [hencode]
    _ ≤ newLDTBaseHadRejectProb hr f a := hx

/-- On a good base fiber, the full-nearest correction is the common Lemma
3.10 witness, so its degree-one disagreement retains the lemma's factor three
bound. -/
theorem newLDTBaseCorrection_degreeOne_eventProb_le_three_mul_rejectProb_of_lt_one_twentieth
    {ι : Type*} {t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hr : 1 ≤ r) (f : ι → DegreeHadamardQuery t r → ZMod 2)
    (a : ι) (hgood : newLDTBaseHadRejectProb hr f a < 1 / 20) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      f a (degreeHadamardQueryLift hr L) ≠
        degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
          (degreeHadamardQueryLift hr L)) ≤
      3 * newLDTBaseHadRejectProb hr f a := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  obtain ⟨x, hfull, hdegree⟩ := degreeHadamardTest_joint_soundness hr (f a) hgood
  have hsmall : Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode x Q) < 1 / 4 := by
    dsimp [newLDTBaseHadRejectProb] at hgood
    linarith
  have hnearest : degreeHadamardNearestPoint (f a) = x :=
    degreeHadamardNearestPoint_eq_of_eventProb_lt_one_fourth hr (f a) x hsmall
  have hencode : degreeHadamardEncode (r := r)
      (basis.repr (newLDTBaseCorrection basis f a)) =
      degreeHadamardEncode (r := r) x := by
    rw [degreeHadamardEncode_newLDTBaseCorrection, hnearest]
  rw [hencode]
  exact hdegree

/-- Claim 4.6's good/bad fiber split for the corrected base table.  Good
fibers use Lemma 3.10, while a bad fiber contributes at most one query
disagreement. -/
theorem newLDTBaseCorrection_disagreement_avg_le_avg_reject_add_bad
    {ι : Type*} {t r : ℕ} [Fintype ι] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.avg (fun a : ι => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
      Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.eventProb (fun a : ι =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  classical
  have hreject_nonneg : ∀ a, 0 ≤ newLDTBaseHadRejectProb hr f a := by
    intro a
    exact Probability.eventProb_nonneg _
  have hdisagree_le_one : ∀ a : ι,
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q) ≤ 1 := by
    intro a
    let _ : Nonempty (DegreeHadamardQuery t r) := ⟨0⟩
    calc
      Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
          f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q) ≤
          Probability.eventProb (fun _ : DegreeHadamardQuery t r => True) :=
        Probability.eventProb_mono (fun _ _ => True.intro)
      _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
  calc
    Probability.avg (fun a : ι => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
        Probability.avg (fun a => newLDTBaseHadRejectProb hr f a +
          if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) := by
      apply Probability.avg_le_avg
      intro a
      by_cases hbad : (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a
      · rw [ite_eq_left hbad]
        exact hdisagree_le_one a |>.trans (by linarith [hreject_nonneg a])
      · rw [ite_eq_right hbad]
        have hgood : newLDTBaseHadRejectProb hr f a < 1 / 20 := lt_of_not_ge hbad
        simpa using
          newLDTBaseCorrection_disagreement_eventProb_le_rejectProb_of_lt_one_twentieth
            basis hr f a hgood
    _ = Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.avg (fun a => if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) :=
      Probability.avg_add _ _
    _ = Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.eventProb (fun a : ι =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) := by
      rfl

/-- Claim 4.6's corresponding good/bad fiber split on degree-one lifted
queries.  The good-fiber contribution keeps Lemma 3.10's factor three. -/
theorem newLDTBaseCorrection_degreeOne_avg_le_three_mul_avg_reject_add_bad
    {ι : Type*} {t r : ℕ} [Fintype ι] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.avg (fun a : ι => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      f a (degreeHadamardQueryLift hr L) ≠
        degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
          (degreeHadamardQueryLift hr L))) ≤
      3 * Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.eventProb (fun a : ι =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) := by
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  classical
  have hreject_nonneg : ∀ a, 0 ≤ newLDTBaseHadRejectProb hr f a := by
    intro a
    exact Probability.eventProb_nonneg _
  have hdisagree_le_one : ∀ a : ι,
      Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr L)) ≤ 1 := by
    intro a
    let _ : Nonempty (DegreeHadamardQuery t 1) := ⟨0⟩
    calc
      Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
          f a (degreeHadamardQueryLift hr L) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
              (degreeHadamardQueryLift hr L)) ≤
          Probability.eventProb (fun _ : DegreeHadamardQuery t 1 => True) :=
        Probability.eventProb_mono (fun _ _ => True.intro)
      _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
  calc
    Probability.avg (fun a : ι => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr L))) ≤
        Probability.avg (fun a => 3 * newLDTBaseHadRejectProb hr f a +
          if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) := by
      apply Probability.avg_le_avg
      intro a
      by_cases hbad : (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a
      · rw [ite_eq_left hbad]
        exact hdisagree_le_one a |>.trans (by nlinarith [hreject_nonneg a])
      · rw [ite_eq_right hbad]
        have hgood : newLDTBaseHadRejectProb hr f a < 1 / 20 := lt_of_not_ge hbad
        simpa using
          newLDTBaseCorrection_degreeOne_eventProb_le_three_mul_rejectProb_of_lt_one_twentieth
            basis hr f a hgood
    _ = 3 * Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.avg (fun a => if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
    _ = 3 * Probability.avg (newLDTBaseHadRejectProb hr f) +
        Probability.eventProb (fun a : ι =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) := by
      rfl

/-- Claim 4.6 on the Algorithm 5 line-table address: homogeneous
query disagreement of the nearest corrected line table is controlled by the
line HadTest good/bad-fiber split. -/
theorem newLDTLineCorrection_homogeneousDisagreement_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    Probability.avg (fun aw : ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F) =>
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
            (homogeneousHadamardDegreeQuery hr L))) ≤
      2 * (3 * Probability.avg (newLDTBaseHadRejectProb hr
        (fun aw : ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F) =>
          g aw.1 aw.2)) +
        Probability.eventProb (fun aw : ((Fin m → F) × (Fin m → F)) ×
          (Fin c × Fin m1 → F) =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr (fun bw => g bw.1 bw.2) aw)) := by
  let h : ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F) →
      DegreeHadamardQuery t r → ZMod 2 := fun aw => g aw.1 aw.2
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  calc
    Probability.avg (fun aw : ((Fin m → F) × (Fin m → F)) × (Fin c × Fin m1 → F) =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          h aw (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis h aw))
              (homogeneousHadamardDegreeQuery hr L))) ≤
        Probability.avg (fun aw => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
          h aw (degreeHadamardQueryLift hr Q) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h aw))
              (degreeHadamardQueryLift hr Q))) := by
      apply Probability.avg_le_avg
      intro aw
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
        (fun Q => h aw Q ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h aw)) Q)
    _ = 2 * Probability.avg (fun aw => Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
          h aw (degreeHadamardQueryLift hr Q) ≠
            degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis h aw))
              (degreeHadamardQueryLift hr Q))) := by
      rw [Probability.avg_mul_left]
    _ ≤ 2 * (3 * Probability.avg (newLDTBaseHadRejectProb hr h) +
        Probability.eventProb (fun aw =>
          (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr h aw)) := by
      exact mul_le_mul_of_nonneg_left
        (newLDTBaseCorrection_degreeOne_avg_le_three_mul_avg_reject_add_bad
          basis hr h) (by norm_num)

omit [Field F] in
/-- The average of the paper's fiber rejection masses is the joint base-point
and HadTest-sample rejection probability. -/
theorem newLDTBaseHadRejectProb_avg_eq {t r : ℕ} [Fintype F]
    {ι : Type*} [Fintype ι] (hr : 1 ≤ r)
    (f : ι → DegreeHadamardQuery t r → ZMod 2) :
    Probability.avg (newLDTBaseHadRejectProb hr f) =
      Probability.eventProb (fun p : ι × DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (f p.1) p.2) := by
  unfold newLDTBaseHadRejectProb
  exact (Probability.eventProb_prod_eq_avg_right
    (A := ι) (B := DegreeHadamardTestSample t r)
    (fun p => ¬ degreeHadamardTestAccept hr (f p.1) p.2)).symm

/-- The line-table HadTest fiber average is the corresponding marginal of the
complete Algorithm 5 sampler. -/
def newLDTLineHadRejectProb {m m1 c t r : ℕ} (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (aw : NewLDTLineAddress (F := F) m m1 c) : ℝ :=
  Probability.eventProb (fun s : DegreeHadamardTestSample t r =>
    ¬ degreeHadamardTestAccept hr (g aw.1 aw.2) s)

theorem newLDTLineHadRejectProb_avg_eq_marginal {m m1 c t r : ℕ}
    [Fintype F] (hroom : c + 1 < Fintype.card F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (NewLDTLineHadamardRest (F := F) m1 c t r) :=
      Fintype.ofFinite _
    Probability.avg (newLDTLineHadRejectProb hr g) =
      Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (NewLDTLineHadamardRest (F := F) m1 c t r) :=
    Fintype.ofFinite _
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty (NewLDTLineHadamardRest (F := F) m1 c t r) :=
    ⟨(0, alpha0, 1, 0, default)⟩
  let e := newLDTLineHadamardSampleEquiv (F := F) m m1 c t r
  let E : NewLDTLineAddress (F := F) m m1 c ×
      DegreeHadamardTestSample t r → Prop := fun p =>
    ¬ degreeHadamardTestAccept hr (g p.1.1 p.1.2) p.2
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample) =
      fun s => E (e s).1 := by
    funext s
    rfl
  have havg : Probability.avg (newLDTLineHadRejectProb hr g) = Probability.eventProb E := by
    change Probability.avg (newLDTBaseHadRejectProb hr
        (fun aw : NewLDTLineAddress (F := F) m m1 c => g aw.1 aw.2)) =
      Probability.eventProb (fun p : NewLDTLineAddress (F := F) m m1 c ×
        DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (g p.1.1 p.1.2) p.2)
    exact newLDTBaseHadRejectProb_avg_eq (F := F)
      (ι := NewLDTLineAddress (F := F) m m1 c) hr (fun aw => g aw.1 aw.2)
  calc
    Probability.avg (newLDTLineHadRejectProb hr g) = Probability.eventProb E := havg
    _ = Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample) := by
      rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
      exact (PCP.DFKRS.DHK.eventProb_fst
        (β := NewLDTLineHadamardRest (F := F) m1 c t r) E).symm

/-- The second HadTest rejection event is a disjunct of the corrected
Algorithm 5 verifier. -/
theorem newLDTLineHadReject_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inr (Or.inl hs)

/-- The average line-table HadTest rejection mass is bounded by the complete
corrected Algorithm 5 rejection probability. -/
theorem newLDTLineHadRejectProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (newLDTLineHadRejectProb hr g) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  calc
    Probability.avg (newLDTLineHadRejectProb hr g) =
        Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
          ¬ degreeHadamardTestAccept hr (g (s.a, s.b) s.u) s.lineHadamardSample) :=
      newLDTLineHadRejectProb_avg_eq_marginal hroom hr g
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) :=
      newLDTLineHadReject_eventProb_le_weightedNewLDTReject basis zeta hr f g

/-- Markov's bad-fiber estimate for the line-table instance of Claim 4.6. -/
theorem newLDTLineHadRejectBad_eventProb_le_weightedNewLDTReject_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun aw : NewLDTLineAddress (F := F) m m1 c =>
      (1 / 20 : ℝ) ≤ newLDTLineHadRejectProb hr g aw) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  have hnonneg : ∀ aw, 0 ≤ newLDTLineHadRejectProb hr g aw := by
    intro aw
    exact Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun aw : NewLDTLineAddress (F := F) m m1 c =>
        (1 / 20 : ℝ) ≤ newLDTLineHadRejectProb hr g aw) =
        Probability.avg (fun aw =>
          if (1 / 20 : ℝ) ≤ newLDTLineHadRejectProb hr g aw then 1 else 0) := by
      rfl
    _ ≤ Probability.avg (newLDTLineHadRejectProb hr g) / (1 / 20 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg (newLDTLineHadRejectProb hr g) hnonneg
        (1 / 20) (by norm_num)
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
          (1 / 20 : ℝ) :=
      div_le_div_of_nonneg_right
        (newLDTLineHadRejectProb_avg_le_weightedNewLDTReject
          hroom basis zeta hr f g) (by norm_num)

/-- Claim 4.6 for the line table: its homogeneous-query corrected-table
disagreement is controlled by the complete corrected Algorithm 5 rejection
probability. -/
theorem newLDTLineCorrection_homogeneousDisagreement_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
            (homogeneousHadamardDegreeQuery hr L))) ≤
      2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  calc
    Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
              (homogeneousHadamardDegreeQuery hr L))) ≤
        2 * (3 * Probability.avg (newLDTLineHadRejectProb hr g) +
          Probability.eventProb (fun aw : NewLDTLineAddress (F := F) m m1 c =>
            (1 / 20 : ℝ) ≤ newLDTLineHadRejectProb hr g aw)) :=
      newLDTLineCorrection_homogeneousDisagreement_avg_le basis hr g
    _ ≤ 2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
          Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
            (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (newLDTLineHadRejectProb_avg_le_weightedNewLDTReject
              hroom basis zeta hr f g) (by norm_num))
          (newLDTLineHadRejectBad_eventProb_le_weightedNewLDTReject_div
            hroom basis zeta hr f g)) (by norm_num)

/-- Lemma 4.7's bound for the corrected line table, before the weighted low-degree soundness
theorem is applied to its field rejection event. -/
theorem newLDTLineCorrection_weightedFieldReject_half_le_weightedNewLDTReject_add
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    (1 / 2 : ℝ) * Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      weightedLowDegreeTestValue s.alpha (newLDTLineCorrection basis g (s.a, s.b))
        s.u s.v ≠ 0) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        (c + 2 : ℝ) *
          (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let e : ((Fin m → F) × (Fin m → F)) ×
      ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) ≃
      (NewLDTLineAddress (F := F) m m1 c × HomogeneousHadamardQuery t) :=
    { toFun p := ((p.1, p.2.1), p.2.2)
      invFun p := (p.1.1, (p.1.2, p.2))
      left_inv p := by cases p; rfl
      right_inv p := by cases p; rfl }
  let E : NewLDTLineAddress (F := F) m m1 c × HomogeneousHadamardQuery t → Prop :=
    fun p => g p.1.1 p.1.2 (homogeneousHadamardDegreeQuery hr p.2) ≠
      degreeHadamardEncode
        (basis.repr (newLDTLineCorrection basis g p.1.1 p.1.2))
        (homogeneousHadamardDegreeQuery hr p.2)
  have hline : Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
      ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) =>
      g p.1 p.2.1 (homogeneousHadamardDegreeQuery hr p.2.2) ≠
        degreeHadamardEncode
          (basis.repr (newLDTLineCorrection basis g p.1 p.2.1))
          (homogeneousHadamardDegreeQuery hr p.2.2)) =
      Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
              (homogeneousHadamardDegreeQuery hr L))) := by
    have hevent : (fun p : ((Fin m → F) × (Fin m → F)) ×
        ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) =>
        g p.1 p.2.1 (homogeneousHadamardDegreeQuery hr p.2.2) ≠
          degreeHadamardEncode
            (basis.repr (newLDTLineCorrection basis g p.1 p.2.1))
            (homogeneousHadamardDegreeQuery hr p.2.2)) = fun p => E (e p) := by
      funext p
      rfl
    rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e E,
      Probability.eventProb_prod_eq_avg_right]
  calc
    (1 / 2 : ℝ) * Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        weightedLowDegreeTestValue s.alpha (newLDTLineCorrection basis g (s.a, s.b))
          s.u s.v ≠ 0) =
        (1 / 2 : ℝ) * Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
          (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) =>
          weightedLowDegreeTestValue p.2.2 (newLDTLineCorrection basis g p.1)
            p.2.1.1 p.2.1.2 ≠ 0) := by
      rw [newLDTLineCorrection_weightedFieldReject_eventProb_eq_full_marginal basis g]
    _ ≤ Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
          ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) =>
          weightedLowDegreeBinaryTestValue basis hr p.2.1.2
            (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0) +
        (c + 2 : ℝ) * Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
          ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) =>
          g p.1 p.2.1 (homogeneousHadamardDegreeQuery hr p.2.2) ≠
            degreeHadamardEncode
              (basis.repr (newLDTLineCorrection basis g p.1 p.2.1))
              (homogeneousHadamardDegreeQuery hr p.2.2)) :=
      newLDTLineCorrection_weightedFieldReject_half_le_binaryAdd_lineError_eventProb
        basis hr hroom g
    _ = Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
          ((((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
            (Fin (c + 2) ↪ F)) × HomogeneousHadamardQuery t) =>
          weightedLowDegreeBinaryTestValue basis hr p.2.1.2
            (fun w => g p.1 w) p.2.1.1.1 p.2.1.1.2 p.2.2 ≠ 0) +
        (c + 2 : ℝ) * Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
                (homogeneousHadamardDegreeQuery hr L))) := by
      rw [hline]
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        (c + 2 : ℝ) *
          (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ))) :=
      add_le_add
        (weightedNewLDTSyntaxReject_eventProb_le_weightedNewLDTReject
          basis zeta hr f g)
        (mul_le_mul_of_nonneg_left
          (newLDTLineCorrection_homogeneousDisagreement_avg_le_weightedNewLDTReject
            hroom basis zeta hr f g) (by positivity))

/-- The fixed-line randomized barycentric rejection mass used in Lemma 4.3. -/
noncomputable def newLDTLineWeightedRejectProb {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) : ℝ :=
  Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
    (Fin (c + 2) ↪ F) =>
    weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g ab) p.1.1 p.1.2 ≠ 0)

/-- Fubini identifies the average fixed-line field rejection mass with the
line-table field-test term in Lemma 4.7. -/
theorem newLDTLineWeightedRejectProb_avg_eq {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    Probability.avg (newLDTLineWeightedRejectProb basis g) =
      Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
        (((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F)) =>
        weightedLowDegreeTestValue p.2.2 (newLDTLineCorrection basis g p.1)
          p.2.1.1 p.2.1.2 ≠ 0) := by
  unfold newLDTLineWeightedRejectProb
  rw [Probability.eventProb_prod_eq_avg_right]

/-- The averaged fixed-line field rejection mass is bounded by the completed
corrected Lemma 4.7 expression. -/
theorem newLDTLineWeightedRejectProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (newLDTLineWeightedRejectProb basis g) ≤
      2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        (c + 2 : ℝ) *
          (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ)))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  rw [newLDTLineWeightedRejectProb_avg_eq]
  have h := newLDTLineCorrection_weightedFieldReject_half_le_weightedNewLDTReject_add
    hroom basis zeta hr f g
  rw [← newLDTLineCorrection_weightedFieldReject_eventProb_eq_full_marginal basis g] at h
  nlinarith

/-- The corrected line-table word, expressed in the `Fin (c * m1)` coordinate
system used by the low-degree soundness theorem. -/
noncomputable def newLDTLineCorrectionFin {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) : (Fin (c * m1) → F) → F :=
  fun x => newLDTLineCorrection basis g ab (coordinateFunctionEquiv finProdFinEquiv x)

/-- The finite-coordinate correction has exactly the fixed-line rejection mass
from Lemma 4.3. -/
theorem newLDTLineCorrectionFin_weightedRejectProb_eq {m m1 c t r : ℕ}
    [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) :
    Probability.eventProb (fun p : ((Fin (c * m1) → F) × (Fin (c * m1) → F)) ×
      (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2 (newLDTLineCorrectionFin basis g ab) p.1.1 p.1.2 ≠ 0) =
      newLDTLineWeightedRejectProb basis g ab := by
  unfold newLDTLineCorrectionFin newLDTLineWeightedRejectProb
  let eCoord : Fin c × Fin m1 ≃ Fin (c * m1) := finProdFinEquiv
  let ePoint : (Fin (c * m1) → F) ≃ (Fin c × Fin m1 → F) :=
    coordinateFunctionEquiv (F := F) eCoord
  let eSample := (ePoint.prodCongr ePoint).prodCongr (Equiv.refl (Fin (c + 2) ↪ F))
  let E : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
      (Fin (c + 2) ↪ F) → Prop := fun p =>
    weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g ab) p.1.1 p.1.2 ≠ 0
  have hevent : (fun p : ((Fin (c * m1) → F) × (Fin (c * m1) → F)) ×
      (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2
        (fun x : Fin (c * m1) → F =>
          newLDTLineCorrection basis g ab (ePoint x))
        p.1.1 p.1.2 ≠ 0) =
      fun p => E (eSample p) := by
    funext p
    change (weightedLowDegreeTestValue p.2
      (fun x : Fin (c * m1) → F =>
        newLDTLineCorrection basis g ab (ePoint x))
      p.1.1 p.1.2 ≠ 0) =
      (weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g ab)
        (ePoint p.1.1) (ePoint p.1.2) ≠ 0)
    rw [show weightedLowDegreeTestValue p.2
        (fun x : Fin (c * m1) → F =>
          newLDTLineCorrection basis g ab (ePoint x))
        p.1.1 p.1.2 =
        weightedLowDegreeTestValue p.2 (newLDTLineCorrection basis g ab)
          (ePoint p.1.1) (ePoint p.1.2) by
          unfold weightedLowDegreeTestValue ePoint
          congr 3]
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv eSample E]

/-- Corrected Lemma 3.3 on one line-table fiber, after the paper's coordinate
reindexing to `Fin (c * m1)`. -/
theorem newLDTLineCorrectionFin_soundness_of_small {m m1 c t r : ℕ}
    [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F))
    (hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab ≤ 1 / 100000) :
    ∃ Q : MvPolynomial (Fin (c * m1)) F,
      Q.totalDegree ≤ c ∧
        Probability.eventProb (fun x : Fin (c * m1) → F =>
          newLDTLineCorrectionFin basis g ab x ≠ MvPolynomial.eval x Q) ≤
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            newLDTLineWeightedRejectProb basis g ab := by
  obtain ⟨Q, hQdegree, hQdist⟩ := weightedLowDegreeTest_soundness (F := F)
    (m := c * m1) (c := c) (newLDTLineCorrectionFin basis g ab) hroom hfield (by
      rw [newLDTLineCorrectionFin_weightedRejectProb_eq basis g ab]
      exact hsmall)
  refine ⟨Q, hQdegree, ?_⟩
  rw [← newLDTLineCorrectionFin_weightedRejectProb_eq basis g ab]
  exact hQdist

/-- The paper's degree-`c` polynomial for one corrected line-table fiber.
On fibers meeting the weighted-test threshold it is the soundness witness;
on the exceptional fibers it is the degree-zero polynomial. -/
noncomputable def newLDTLinePolynomial {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) : MvPolynomial (Fin c × Fin m1) F :=
  if hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab ≤ 1 / 100000 then
    MvPolynomial.rename finProdFinEquiv.symm
      (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
        hroom hfield basis g ab hsmall))
  else 0

/-- Every chosen line polynomial has the paper's degree bound, including on
the exceptional fibers where it is zero. -/
theorem newLDTLinePolynomial_totalDegree_le {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) :
    (newLDTLinePolynomial hroom hfield basis g ab).totalDegree ≤ c := by
  classical
  unfold newLDTLinePolynomial
  split_ifs with hsmall
  · rw [show (MvPolynomial.rename finProdFinEquiv.symm
        (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
          hroom hfield basis g ab hsmall))).totalDegree =
        (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
          hroom hfield basis g ab hsmall)).totalDegree by
        simpa only [MvPolynomial.renameEquiv_apply] using
          MvPolynomial.totalDegree_renameEquiv finProdFinEquiv.symm
            (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
              hroom hfield basis g ab hsmall))]
    exact (Classical.choose_spec (newLDTLineCorrectionFin_soundness_of_small
      hroom hfield basis g ab hsmall)).1
  · simp

/-- Definition 4.5's line-table polynomial: compose the selected degree-`c`
fiber polynomial with the paper's power curve `Phi`. -/
noncomputable def newLDTLineComposedPolynomial {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) : Polynomial F :=
  setMultilinearCompose m1 c (newLDTLinePolynomial hroom hfield basis g ab)

/-- Every Definition 4.5 line polynomial has the paper's composition degree
bound. -/
theorem newLDTLineComposedPolynomial_natDegree_le {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) :
    (newLDTLineComposedPolynomial hroom hfield basis g ab).natDegree ≤
      c * ((m1 - 1) * m1 ^ (c - 1)) := by
  unfold newLDTLineComposedPolynomial
  calc
    (setMultilinearCompose m1 c
        (newLDTLinePolynomial hroom hfield basis g ab)).natDegree ≤
        (newLDTLinePolynomial hroom hfield basis g ab).totalDegree *
          ((m1 - 1) * m1 ^ (c - 1)) :=
      setMultilinearCompose_natDegree_le m1 c _
    _ ≤ c * ((m1 - 1) * m1 ^ (c - 1)) :=
      Nat.mul_le_mul_right _
        (newLDTLinePolynomial_totalDegree_le hroom hfield basis g ab)

/-- If the exponent is no larger than the positive base, increasing that base
by one costs at most a factor four.  This is the elementary parameter estimate
used in the paper's `d' = 4*c*d` degree calculation. -/
theorem one_add_pow_le_four_mul_pow (x k : ℕ) (hx : 0 < x) (hk : k ≤ x) :
    (x + 1) ^ k ≤ 4 * x ^ k := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hbase : (1 : ℝ) ≤ 1 + (x : ℝ)⁻¹ := by
    have hinv : 0 ≤ (x : ℝ)⁻¹ := inv_nonneg.mpr hxR.le
    linarith
  have hratio : (1 + (x : ℝ)⁻¹) ^ k ≤ 4 := by
    calc
      (1 + (x : ℝ)⁻¹) ^ k ≤ (1 + (x : ℝ)⁻¹) ^ x :=
        pow_le_pow_right₀ hbase hk
      _ ≤ Real.exp 1 := by exact Real.one_add_inv_pow_le_exp
      _ ≤ 4 := by linarith [Real.exp_one_lt_three]
  have hreal : ((x + 1 : ℕ) : ℝ) ^ k ≤ 4 * (x : ℝ) ^ k := by
    calc
      ((x + 1 : ℕ) : ℝ) ^ k = (1 + (x : ℝ)⁻¹) ^ k * (x : ℝ) ^ k := by
        rw [Nat.cast_add, Nat.cast_one, ← mul_pow]
        congr 1
        field_simp
      _ ≤ 4 * (x : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hratio (pow_nonneg (Nat.cast_nonneg x) _)
  exact_mod_cast hreal

/-- The paper's set-multilinear composition degree is at most `4*c*d` under
the stated choices of `m1`, `c`, and `d`. -/
theorem newLDTComposedDegree_le_four_mul (m1 c d : ℕ) (hc : 2 ≤ c)
    (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d) :
    c * ((m1 - 1) * m1 ^ (c - 1)) ≤ 4 * c * d := by
  have hm1 : 2 ≤ m1 := hc.trans hcm
  have hx : 0 < m1 - 1 := by omega
  have hk : c - 1 ≤ m1 - 1 := by omega
  have hpow : m1 ^ (c - 1) ≤ 4 * (m1 - 1) ^ (c - 1) := by
    convert one_add_pow_le_four_mul_pow (m1 - 1) (c - 1) hx hk using 1
    rw [Nat.sub_add_cancel]
    omega
  have hmain : (m1 - 1) * m1 ^ (c - 1) ≤ 4 * (m1 - 1) ^ c := by
    calc
      (m1 - 1) * m1 ^ (c - 1) ≤
          (m1 - 1) * (4 * (m1 - 1) ^ (c - 1)) :=
        Nat.mul_le_mul_left _ hpow
      _ = 4 * (m1 - 1) ^ c := by
        conv_rhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ]
        ring
  calc
    c * ((m1 - 1) * m1 ^ (c - 1)) ≤ c * (4 * (m1 - 1) ^ c) :=
      Nat.mul_le_mul_left _ hmain
    _ = 4 * c * (m1 - 1) ^ c := by ring
    _ ≤ 4 * c * d := Nat.mul_le_mul_left _ hd

/-- The line-table polynomial in Definition 4.5 has the paper's advertised
degree bound once the set-multilinear parameters satisfy Theorem 4.1. -/
theorem newLDTLineComposedPolynomial_natDegree_le_four_mul
    {m m1 c d t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (ab : (Fin m → F) × (Fin m → F)) :
    (newLDTLineComposedPolynomial hroom hfield basis g ab).natDegree ≤ 4 * c * d := by
  exact (newLDTLineComposedPolynomial_natDegree_le hroom hfield basis g ab).trans
    (newLDTComposedDegree_le_four_mul m1 c d hc hcm hd)

/-- Evaluation of the Definition 4.5 line table at `lambda` is evaluation of
the selected fiber polynomial at the verifier's physical point `Phi(lambda)`. -/
theorem newLDTLineComposedPolynomial_eval {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) (lambda : F) :
    (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda =
      MvPolynomial.eval (setMultilinearPoint m1 c lambda)
        (newLDTLinePolynomial hroom hfield basis g ab) := by
  exact setMultilinearCompose_eval m1 c
    (newLDTLinePolynomial hroom hfield basis g ab) lambda

/-- Lemma 3.4 at the physical point used by Definition 4.5.  The local
correction of a corrected line fiber is compared directly with `F(a,b)`. -/
theorem newLDTLineLocalCorrection_eventProb_le_composedPolynomial
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F)) (lambda : F) :
    Probability.eventProb (fun v : Fin c × Fin m1 → F =>
      standardLocalCorrectionValue (c := c) zeta
        (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
          (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda) ≤
      (c + 1 : ℝ) * Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab)) := by
  rw [newLDTLineComposedPolynomial_eval hroom hfield basis g ab lambda]
  exact standardLocalCorrectionValue_failure_eventProb_le hc hzeta
    (newLDTLineCorrection basis g ab) (newLDTLinePolynomial hroom hfield basis g ab)
    (newLDTLinePolynomial_totalDegree_le hroom hfield basis g ab)
    (setMultilinearPoint m1 c lambda)

/-- Averaging the physical-point Lemma 3.4 comparison over line addresses
retains its exact `(c + 1)` factor. -/
theorem newLDTLineLocalCorrection_eventProb_avg_le_composedPolynomial
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (lambda : F) :
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun v : Fin c × Fin m1 → F =>
        standardLocalCorrectionValue (c := c) zeta
          (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
            (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) ≤
      (c + 1 : ℝ) * Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) := by
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun v : Fin c × Fin m1 → F =>
          standardLocalCorrectionValue (c := c) zeta
            (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) ≤
        Probability.avg (fun ab => (c + 1 : ℝ) *
          Probability.eventProb (fun w : Fin c × Fin m1 → F =>
            newLDTLineCorrection basis g ab w ≠
              MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) := by
      apply Probability.avg_le_avg
      intro ab
      exact newLDTLineLocalCorrection_eventProb_le_composedPolynomial hc hzeta
        hroom hfield basis g ab lambda
    _ = (c + 1 : ℝ) * Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
              MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) := by
      rw [Probability.avg_mul_left]

/-- Lemma 4.7's received local-correction term, before its two global rejection estimates are
substituted. The union over root summands stays inside the address average until the
`(address, point, query)` Fubini reindexing. -/
theorem newLDTLineReceivedLocalCorrection_eventProb_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (lambda : F) :
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
            (setMultilinearPoint m1 c lambda) p.1 ≠
          degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda))
            (homogeneousHadamardDegreeQuery hr p.2))) ≤
      Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun v : Fin c × Fin m1 → F =>
          standardLocalCorrectionValue (c := c) zeta
              (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
            (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) +
        (c + 1 : ℝ) * Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
                (homogeneousHadamardDegreeQuery hr L))) := by
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
              (setMultilinearPoint m1 c lambda) p.1 ≠
            degreeHadamardEncode
              (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda))
              (homogeneousHadamardDegreeQuery hr p.2))) ≤
        Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda) +
            (c + 1 : ℝ) * Probability.eventProb
              (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
                g ab p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
                  degreeHadamardEncode (basis.repr (newLDTLineCorrection basis g ab p.1))
                    (homogeneousHadamardDegreeQuery hr p.2))) := by
      apply Probability.avg_le_avg
      intro ab
      exact standardLocalCorrectionValue_received_eventProb_le basis hr hzeta
        (fun L w => g ab w (homogeneousHadamardDegreeQuery hr L))
        (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda)
        ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)
    _ = Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) +
        (c + 1 : ℝ) * Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            g ab p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
              degreeHadamardEncode (basis.repr (newLDTLineCorrection basis g ab p.1))
                (homogeneousHadamardDegreeQuery hr p.2))) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
    _ = Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) +
        (c + 1 : ℝ) * Probability.avg (fun aw : NewLDTLineAddress (F := F) m m1 c =>
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            g aw.1 aw.2 (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode
                (basis.repr (newLDTLineCorrection basis g aw.1 aw.2))
                (homogeneousHadamardDegreeQuery hr L))) := by
      exact congrArg (fun x : ℝ =>
        Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun v : Fin c × Fin m1 → F =>
            standardLocalCorrectionValue (c := c) zeta
                (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
              (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) +
          (c + 1 : ℝ) * x)
        (avg_eventProb_pair_eq_avg_product_eventProb (fun ab w L =>
          g ab w (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode (basis.repr (newLDTLineCorrection basis g ab w))
              (homogeneousHadamardDegreeQuery hr L)))

/-- On a good line fiber, the chosen polynomial has exactly the proximity
guarantee supplied by corrected Lemma 3.3. -/
theorem newLDTLinePolynomial_eventProb_le_of_small {m m1 c t r : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (ab : (Fin m → F) × (Fin m → F))
    (hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab ≤ 1 / 100000) :
    Probability.eventProb (fun w : Fin c × Fin m1 → F =>
      newLDTLineCorrection basis g ab w ≠
        MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab)) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab := by
  classical
  rw [newLDTLinePolynomial, dite_eq_left hsmall]
  calc
    Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (MvPolynomial.rename finProdFinEquiv.symm
            (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
              hroom hfield basis g ab hsmall)))) =
        Probability.eventProb (fun x : Fin (c * m1) → F =>
          newLDTLineCorrectionFin basis g ab x ≠ MvPolynomial.eval x
            (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
              hroom hfield basis g ab hsmall))) := by
          symm
          simpa only [newLDTLineCorrectionFin] using
            (coordinatePolynomial_eventProb_reindex finProdFinEquiv
              (newLDTLineCorrection basis g ab)
              (Classical.choose (newLDTLineCorrectionFin_soundness_of_small
                hroom hfield basis g ab hsmall)))
    _ ≤ 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab :=
      (Classical.choose_spec (newLDTLineCorrectionFin_soundness_of_small
        hroom hfield basis g ab hsmall)).2

/-- Lemma 4.3's good/bad split for the line-table polynomial.  A good address
uses the weighted low-degree proximity bound; a bad address contributes at
most one to the disagreement probability. -/
theorem newLDTLinePolynomial_eventProb_avg_le_weightedReject_add_bad
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.avg (newLDTLineWeightedRejectProb basis g) +
        Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
          (1 / 100000 : ℝ) ≤
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              newLDTLineWeightedRejectProb basis g ab) := by
  classical
  have hreject_nonneg : ∀ ab, 0 ≤ newLDTLineWeightedRejectProb basis g ab := by
    intro ab
    exact Probability.eventProb_nonneg _
  have hdisagree_le_one : ∀ ab : (Fin m → F) × (Fin m → F),
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab)) ≤ 1 := by
    intro ab
    let _ : Nonempty (Fin c × Fin m1 → F) := ⟨fun _ => 0⟩
    calc
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab)) ≤
          Probability.eventProb (fun _ : Fin c × Fin m1 → F => True) :=
        Probability.eventProb_mono (fun _ _ => True.intro)
      _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
        Probability.avg (fun ab =>
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              newLDTLineWeightedRejectProb basis g ab +
            if (1 / 100000 : ℝ) ≤
                (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
                  newLDTLineWeightedRejectProb basis g ab then 1 else 0) := by
      apply Probability.avg_le_avg
      intro ab
      by_cases hbad : (1 / 100000 : ℝ) ≤
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            newLDTLineWeightedRejectProb basis g ab
      · rw [ite_eq_left hbad]
        exact hdisagree_le_one ab |>.trans (by
          have hfactor_nonneg : 0 ≤
              2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
                (Fintype.card F : ℝ)) := by positivity
          nlinarith [hreject_nonneg ab])
      · rw [ite_eq_right hbad]
        simpa using newLDTLinePolynomial_eventProb_le_of_small hroom hfield basis g ab
          (le_of_lt (lt_of_not_ge hbad))
    _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) +
        Probability.avg (fun ab =>
          if (1 / 100000 : ℝ) ≤
              (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
                newLDTLineWeightedRejectProb basis g ab then 1 else 0) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
    _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) +
        Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
          (1 / 100000 : ℝ) ≤
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              newLDTLineWeightedRejectProb basis g ab) := by
      rfl

/-- Markov's inequality for the weighted low-degree bad-line event in Lemma
4.3.  The threshold is precisely the soundness threshold used above. -/
theorem newLDTLineWeightedRejectBad_eventProb_le_div_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
      (1 / 100000 : ℝ) ≤
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          newLDTLineWeightedRejectProb basis g ab) ≤
      (Probability.avg (fun ab =>
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          newLDTLineWeightedRejectProb basis g ab)) / (1 / 100000 : ℝ) := by
  have hnonneg : ∀ ab, 0 ≤
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        newLDTLineWeightedRejectProb basis g ab := by
    intro ab
    apply mul_nonneg
    · exact div_nonneg (by positivity) (by positivity)
    · exact Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
        (1 / 100000 : ℝ) ≤
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            newLDTLineWeightedRejectProb basis g ab) =
        Probability.avg (fun ab =>
          if (1 / 100000 : ℝ) ≤
              (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
                newLDTLineWeightedRejectProb basis g ab then 1 else 0) := by
      rfl
    _ ≤ (Probability.avg (fun ab =>
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          newLDTLineWeightedRejectProb basis g ab)) / (1 / 100000 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg _ hnonneg (1 / 100000) (by norm_num)

/-- Lemma 4.3 after its Markov split: the average line-polynomial error is
controlled solely by the average intact weighted field rejection. -/
theorem newLDTLinePolynomial_eventProb_avg_le_weightedReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) / (1 / 100000 : ℝ) := by
  have hsplit := newLDTLinePolynomial_eventProb_avg_le_weightedReject_add_bad
    hroom hfield basis g
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
        2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.avg (newLDTLineWeightedRejectProb basis g) +
          Probability.eventProb (fun ab : (Fin m → F) × (Fin m → F) =>
            (1 / 100000 : ℝ) ≤
              (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
                newLDTLineWeightedRejectProb basis g ab) := hsplit
    _ ≤ 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.avg (newLDTLineWeightedRejectProb basis g) +
          (Probability.avg (fun ab =>
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              newLDTLineWeightedRejectProb basis g ab)) / (1 / 100000 : ℝ) := by
        nlinarith [newLDTLineWeightedRejectBad_eventProb_le_div_avg basis g]
    _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.avg (newLDTLineWeightedRejectProb basis g) / (1 / 100000 : ℝ) := by
      rw [Probability.avg_mul_left]

/-- Lemma 4.3 with the completed Lemma 4.7 field-rejection average
substituted.  This is the polynomial-disagreement input for composition with
the set-multilinear map. -/
theorem newLDTLinePolynomial_eventProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun w : Fin c × Fin m1 → F =>
        newLDTLineCorrection basis g ab w ≠
          MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
      2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) / (1 / 100000 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  have hfieldReject := newLDTLineWeightedRejectProb_avg_le_weightedNewLDTReject
    hroom basis zeta hr f g
  have hline := newLDTLinePolynomial_eventProb_avg_le_weightedReject
    hroom hfield basis g
  have hrho_nonneg : 0 ≤
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    exact div_nonneg (by positivity) (by positivity)
  calc
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          newLDTLineCorrection basis g ab w ≠
            MvPolynomial.eval w (newLDTLinePolynomial hroom hfield basis g ab))) ≤
        2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.avg (newLDTLineWeightedRejectProb basis g) +
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.avg (newLDTLineWeightedRejectProb basis g) / (1 / 100000 : ℝ) := hline
    _ ≤ 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) / (1 / 100000 : ℝ) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hfieldReject (by positivity)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfieldReject hrho_nonneg) (by norm_num)

/-- The averaged physical-point local-correction error is bounded directly by
the completed corrected-verifier rejection expression. -/
theorem newLDTLineLocalCorrection_eventProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (lambda : F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun v : Fin c × Fin m1 → F =>
        standardLocalCorrectionValue (c := c) zeta
          (newLDTLineCorrection basis g ab) (setMultilinearPoint m1 c lambda) v ≠
            (newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda)) ≤
      (c + 1 : ℝ) *
        (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) +
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  exact (newLDTLineLocalCorrection_eventProb_avg_le_composedPolynomial hc hzeta
    hroom hfield basis g lambda).trans
    (mul_le_mul_of_nonneg_left
      (newLDTLinePolynomial_eventProb_avg_le_weightedNewLDTReject
        hroom hfield basis zeta hr f g) (by positivity))

/-- Lemma 4.7's fixed-physical-parameter third summand after substituting
both completed corrected-verifier rejection bounds. -/
theorem newLDTLineReceivedLocalCorrection_eventProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (lambda : F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
            (setMultilinearPoint m1 c lambda) p.1 ≠
          degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval lambda))
            (homogeneousHadamardDegreeQuery hr p.2))) ≤
      (c + 1 : ℝ) *
        (2 * rho *
          (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
          rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
            (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) *
          (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  dsimp
  exact (newLDTLineReceivedLocalCorrection_eventProb_avg_le hzeta hroom hfield
    basis hr g lambda).trans
    (add_le_add
      (newLDTLineLocalCorrection_eventProb_avg_le_weightedNewLDTReject hc hzeta
        hroom hfield basis hr f g lambda)
      (mul_le_mul_of_nonneg_left
        (newLDTLineCorrection_homogeneousDisagreement_avg_le_weightedNewLDTReject
          hroom basis zeta hr f g) (by positivity)))

/-- Adjoining the paper's uniform nonzero physical parameter to the completed
fixed-parameter third-summand bound keeps the corrected Algorithm 5 rejection
probability as its bound. -/
theorem newLDTLineReceivedLocalCorrection_eventProb_lambda_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    Probability.avg (fun lambda : Fˣ =>
      Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
              (setMultilinearPoint m1 c (lambda : F)) p.1 ≠
            degreeHadamardEncode
              (basis.repr
                ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval (lambda : F)))
              (homogeneousHadamardDegreeQuery hr p.2)))) ≤
      (c + 1 : ℝ) *
        (2 * rho *
          (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
          rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
            (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  dsimp
  calc
    Probability.avg (fun lambda : Fˣ =>
        Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
                (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
                (setMultilinearPoint m1 c (lambda : F)) p.1 ≠
              degreeHadamardEncode
                (basis.repr
                  ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval (lambda : F)))
                (homogeneousHadamardDegreeQuery hr p.2)))) ≤
        Probability.avg (fun _ : Fˣ =>
          (c + 1 : ℝ) *
            (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                (c + 2 : ℝ) *
                  (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                    Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                      (1 / 20 : ℝ))))) +
              (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
                (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                  (c + 2 : ℝ) *
                    (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                        (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) +
            (c + 1 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ)))) := by
      apply Probability.avg_le_avg
      intro lambda
      exact newLDTLineReceivedLocalCorrection_eventProb_avg_le_weightedNewLDTReject
        hc hzeta hroom hfield basis hr f g lambda
    _ = (c + 1 : ℝ) *
          (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              (c + 2 : ℝ) *
                (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                  Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                    (1 / 20 : ℝ))))) +
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                (c + 2 : ℝ) *
                  (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                    Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                      (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) *
          (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ))) := by
      rw [Probability.avg_const]

/-- The third-summand variables `(lambda, a, b, v, L)` are an exact marginal
of Algorithm 5's complete uniform sampler.  This is the probability reindex
used by Lemma 4.7 before its received/corrected local-correction comparison. -/
theorem newLDTThirdSummand_eventProb_eq_lambda_avg
    {m m1 c t r : ℕ} [Fintype F]
    (hroom : c + 1 < Fintype.card F)
    (E : Fˣ → ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → HomogeneousHadamardQuery t → Prop) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      E s.lambda (s.a, s.b) s.v s.L) =
      Probability.avg (fun lambda : Fˣ =>
        Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            E lambda ab p.1 p.2))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let : Fintype ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
      (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) := Fintype.ofFinite _
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
      (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) :=
    ⟨(0, alpha0, default, default)⟩
  let e := newLDTThirdSummandSampleEquiv (F := F) m m1 c t r
  let E' : Fˣ × (((Fin m → F) × (Fin m → F)) ×
      ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) → Prop :=
    fun p => E p.1 p.2.1 p.2.2.1 p.2.2.2
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      E s.lambda (s.a, s.b) s.v s.L) = fun s => E' (e s).1 := by
    funext s
    rfl
  calc
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        E s.lambda (s.a, s.b) s.v s.L) =
        Probability.eventProb (fun p :
          (Fˣ × (((Fin m → F) × (Fin m → F)) ×
            ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t))) ×
            ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) ×
              (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) =>
          E' p.1) := by
      rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E' p.1)]
    _ = Probability.eventProb E' := PCP.DFKRS.DHK.eventProb_fst E'
    _ = Probability.avg (fun lambda : Fˣ =>
          Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
            ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) => E' (lambda, p))) := by
      rw [Probability.eventProb_prod_eq_avg_right]
    _ = Probability.avg (fun lambda : Fˣ =>
          Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
            Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
              E' (lambda, (ab, p))))) := by
      apply congrArg Probability.avg
      funext lambda
      rw [Probability.eventProb_prod_eq_avg_right]

/-- The `(a,b,lambda,L)` variables of Lemma 4.7's first summand are the exact
marginal of Algorithm 5's complete sampler. -/
theorem newLDTFirstSummand_eventProb_eq_marginal
    {m m1 c t r : ℕ} [Fintype F]
    (hroom : c + 1 < Fintype.card F)
    (E : ((Fin m → F) × ((Fin m → F) × Fˣ)) →
      HomogeneousHadamardQuery t → Prop) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      E (s.a, (s.b, s.lambda)) s.L) =
      Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
        HomogeneousHadamardQuery t => E p.1 p.2) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let : Fintype ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
      ((Fin (c + 2) ↪ F) ×
        (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) := Fintype.ofFinite _
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
      ((Fin (c + 2) ↪ F) ×
        (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) :=
    ⟨(0, 0, alpha0, default, default)⟩
  let e := newLDTFirstSummandSampleEquiv (F := F) m m1 c t r
  let E' : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t → Prop := fun p => E p.1 p.2
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      E (s.a, (s.b, s.lambda)) s.L) = fun s => E' (e s).1 := by
    funext s
    rfl
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E' p.1)]
  exact PCP.DFKRS.DHK.eventProb_fst E'

/-- Lemma 4.7's received-versus-corrected local-correction third event on a
complete Algorithm 5 sample. -/
def newLDTThirdSummandBad {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    {zeta : F} (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r) : Prop :=
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
      (setMultilinearPoint m1 c s.lambda) s.v ≠
    degreeHadamardEncode
      (basis.repr
        ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
      (homogeneousHadamardDegreeQuery hr s.L)

/-- Lemma 4.7's complete-sampler third event is bounded by the completed
received local-correction rejection expression. -/
theorem newLDTThirdSummand_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    Probability.eventProb (newLDTThirdSummandBad (zeta := zeta) hroom hfield basis hr g) ≤
      (c + 1 : ℝ) *
        (2 * rho *
          (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
          rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
            (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  dsimp
  calc
    Probability.eventProb (newLDTThirdSummandBad (zeta := zeta) hroom hfield basis hr g) =
        Probability.avg (fun lambda : Fˣ =>
          Probability.avg (fun ab : (Fin m → F) × (Fin m → F) =>
            Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
              standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
                  (fun w => g ab w (homogeneousHadamardDegreeQuery hr p.2))
                  (setMultilinearPoint m1 c (lambda : F)) p.1 ≠
                degreeHadamardEncode
                  (basis.repr
                    ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval (lambda : F)))
                  (homogeneousHadamardDegreeQuery hr p.2)))) := by
      exact newLDTThirdSummand_eventProb_eq_lambda_avg hroom
        (fun lambda ab v L =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g ab w (homogeneousHadamardDegreeQuery hr L))
              (setMultilinearPoint m1 c (lambda : F)) v ≠
            degreeHadamardEncode
              (basis.repr
                ((newLDTLineComposedPolynomial hroom hfield basis g ab).eval (lambda : F)))
              (homogeneousHadamardDegreeQuery hr L))
    _ ≤ (c + 1 : ℝ) *
          (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              (c + 2 : ℝ) *
                (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                  Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                    (1 / 20 : ℝ))))) +
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                (c + 2 : ℝ) *
                  (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                    Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                      (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) *
            (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                (1 / 20 : ℝ))) :=
      newLDTLineReceivedLocalCorrection_eventProb_lambda_avg_le_weightedNewLDTReject
        hc hzeta hroom hfield basis hr f g

/-- The first HadTest rejection event in Algorithm 5 has exactly its
`(a, HadTestSample)` marginal probability. -/
theorem newLDTBaseHadReject_eventProb_eq_marginal {m m1 c t r : ℕ}
    [Fintype F] (hroom : c + 1 < Fintype.card F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (NewLDTBaseHadamardRest (F := F) m m1 c t r) :=
      Fintype.ofFinite _
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) =
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardTestSample t r =>
        ¬ degreeHadamardTestAccept hr (f p.1) p.2) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (NewLDTBaseHadamardRest (F := F) m m1 c t r) :=
    Fintype.ofFinite _
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty (NewLDTBaseHadamardRest (F := F) m m1 c t r) :=
    ⟨(0, 0, 0, alpha0, 1, 0, default)⟩
  let e := newLDTBaseHadamardSampleEquiv (F := F) m m1 c t r
  let E : (Fin m → F) × DegreeHadamardTestSample t r → Prop :=
    fun p => ¬ degreeHadamardTestAccept hr (f p.1) p.2
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) =
      fun s => E (e s).1 := by
    funext s
    rfl
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- Algorithm 5's first HadTest rejection is one of the disjuncts of its
complete reject predicate. -/
theorem newLDTBaseHadReject_eventProb_le_newLDTReject
    {m m1 c t r : ℕ} [Fintype F] (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) ≤
      Probability.eventProb (newLDTReject (c := c) zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inl hs

/-- The first HadTest rejection remains a disjunct of the corrected Algorithm
5 verifier.  The fresh barycentric nodes are independent residual randomness
for this marginal. -/
theorem newLDTBaseHadReject_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inl hs

/-- Lemma 4.7's second summand is exactly Algorithm 5's fourth rejection
condition, with the inequality oriented as in the paper. -/
theorem newLDTLocalCorrectionMismatch_eventProb_le_newLDTReject
    {m m1 c t r : ℕ} [Fintype F] (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      f (fun i => s.a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr s.L) ≠
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
          (setMultilinearPoint m1 c s.lambda) s.v) ≤
      Probability.eventProb (newLDTReject (c := c) zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inr (Or.inr (Or.inr hs.symm))

/-- Lemma 4.7's middle event is also the fourth disjunct of the corrected
Algorithm 5 verifier. -/
theorem newLDTLocalCorrectionMismatch_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      f (fun i => s.a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr s.L) ≠
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
          (setMultilinearPoint m1 c s.lambda) s.v) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  apply Probability.eventProb_mono
  intro s hs
  exact Or.inr (Or.inr (Or.inr hs.symm))

/-- Claim 4.6's first sampler event is at most Algorithm 5's complete
rejection probability.  This keeps the HadTest fiber rejection mass intact
until the subsequent Markov split. -/
theorem newLDTBaseHadRejectProb_avg_le_newLDTReject
    {m m1 c t r : ℕ} [Fintype F] (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (newLDTBaseHadRejectProb hr f) ≤
      Probability.eventProb (newLDTReject (c := c) zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  calc
    Probability.avg (newLDTBaseHadRejectProb hr f) =
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr (f p.1) p.2) :=
      newLDTBaseHadRejectProb_avg_eq (F := F) (ι := Fin m → F) hr f
    _ = Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
          ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) :=
      (newLDTBaseHadReject_eventProb_eq_marginal hroom hr f).symm
    _ ≤ Probability.eventProb (newLDTReject (c := c) zeta hr f g) :=
      newLDTBaseHadReject_eventProb_le_newLDTReject zeta hr f g

/-- Claim 4.6's base-fiber rejection mass is bounded by the corrected
Algorithm 5 rejection probability. -/
theorem newLDTBaseHadRejectProb_avg_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.avg (newLDTBaseHadRejectProb hr f) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  calc
    Probability.avg (newLDTBaseHadRejectProb hr f) =
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardTestSample t r =>
          ¬ degreeHadamardTestAccept hr (f p.1) p.2) :=
      newLDTBaseHadRejectProb_avg_eq (F := F) (ι := Fin m → F) hr f
    _ =
        Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
          ¬ degreeHadamardTestAccept hr (f s.a) s.baseHadamardSample) :=
      (newLDTBaseHadReject_eventProb_eq_marginal hroom hr f).symm
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) :=
      newLDTBaseHadReject_eventProb_le_weightedNewLDTReject basis zeta hr f g

/-- Claim 4.6's bad-base-fiber Markov bound with the corrected Algorithm 5
rejection probability.  Only the common base HadTest disjunct is used. -/
theorem newLDTBaseHadRejectBad_eventProb_le_weightedNewLDTReject_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun a : Fin m → F =>
      (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  have hnonneg : ∀ a, 0 ≤ newLDTBaseHadRejectProb hr f a := by
    intro a
    exact Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun a : Fin m → F =>
        (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) =
        Probability.avg (fun a => if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) := by
      rfl
    _ ≤ Probability.avg (newLDTBaseHadRejectProb hr f) / (1 / 20 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg (newLDTBaseHadRejectProb hr f) hnonneg
        (1 / 20) (by norm_num)
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) :=
      div_le_div_of_nonneg_right
        (newLDTBaseHadRejectProb_avg_le_weightedNewLDTReject hroom basis zeta hr f g)
        (by norm_num)

/-- Claim 4.6's Markov step at Lemma 3.10's `1 / 20` threshold.  A bad base
fiber is one whose intact HadTest rejection mass cannot yet invoke the
conditional Hadamard soundness theorem. -/
theorem newLDTBaseHadRejectBad_eventProb_le_newLDTReject_div
    {m m1 c t r : ℕ} [Fintype F] (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun a : Fin m → F =>
      (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) ≤
      Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  have hnonneg : ∀ a, 0 ≤ newLDTBaseHadRejectProb hr f a := by
    intro a
    exact Probability.eventProb_nonneg _
  calc
    Probability.eventProb (fun a : Fin m → F =>
        (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) =
        Probability.avg (fun a => if (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a then 1 else 0) := by
      rfl
    _ ≤ Probability.avg (newLDTBaseHadRejectProb hr f) / (1 / 20 : ℝ) :=
      Probability.avg_indicator_ge_le_div_avg (newLDTBaseHadRejectProb hr f) hnonneg
        (1 / 20) (by norm_num)
    _ ≤ Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) :=
      div_le_div_of_nonneg_right
        (newLDTBaseHadRejectProb_avg_le_newLDTReject hroom zeta hr f g) (by norm_num)

/-- Claim 4.6's full-query correction bound, expressed directly in the exact
Algorithm 5 rejection probability before the theorem's global error parameter
is substituted. -/
theorem newLDTBaseCorrection_disagreement_avg_le_newLDTReject_add_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
      Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  calc
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
        Probability.avg (newLDTBaseHadRejectProb hr f) +
          Probability.eventProb (fun a : Fin m → F =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) :=
      newLDTBaseCorrection_disagreement_avg_le_avg_reject_add_bad basis hr f
    _ ≤ Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) :=
      add_le_add (newLDTBaseHadRejectProb_avg_le_newLDTReject hroom zeta hr f g)
        (newLDTBaseHadRejectBad_eventProb_le_newLDTReject_div hroom zeta hr f g)

/-- Claim 4.6's full-query correction bound in terms of the corrected
Algorithm 5 rejection probability. -/
theorem newLDTBaseCorrection_disagreement_avg_le_weightedNewLDTReject_add_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
      f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  calc
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t r =>
        f a Q ≠ degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a)) Q)) ≤
        Probability.avg (newLDTBaseHadRejectProb hr f) +
          Probability.eventProb (fun a : Fin m → F =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) :=
      newLDTBaseCorrection_disagreement_avg_le_avg_reject_add_bad basis hr f
    _ ≤ Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) :=
      add_le_add
        (newLDTBaseHadRejectProb_avg_le_weightedNewLDTReject hroom basis zeta hr f g)
        (newLDTBaseHadRejectBad_eventProb_le_weightedNewLDTReject_div
          hroom basis zeta hr f g)

/-- Claim 4.6's degree-one correction bound, before the global Algorithm 5
rejection parameter is substituted. -/
theorem newLDTBaseCorrection_degreeOne_avg_le_three_mul_newLDTReject_add_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      f a (degreeHadamardQueryLift hr L) ≠
        degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
          (degreeHadamardQueryLift hr L))) ≤
      3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  calc
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr L))) ≤
        3 * Probability.avg (newLDTBaseHadRejectProb hr f) +
          Probability.eventProb (fun a : Fin m → F =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) :=
      newLDTBaseCorrection_degreeOne_avg_le_three_mul_avg_reject_add_bad basis hr f
    _ ≤ 3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (newLDTBaseHadRejectProb_avg_le_newLDTReject hroom zeta hr f g) (by norm_num))
        (newLDTBaseHadRejectBad_eventProb_le_newLDTReject_div hroom zeta hr f g)

/-- Claim 4.6's degree-one base correction bound in terms of the corrected
Algorithm 5 rejection probability. -/
theorem newLDTBaseCorrection_degreeOne_avg_le_three_mul_weightedNewLDTReject_add_div
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
      f a (degreeHadamardQueryLift hr L) ≠
        degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
          (degreeHadamardQueryLift hr L))) ≤
      3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  calc
    Probability.avg (fun a : Fin m → F => Probability.eventProb (fun L : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr L))) ≤
        3 * Probability.avg (newLDTBaseHadRejectProb hr f) +
          Probability.eventProb (fun a : Fin m → F =>
            (1 / 20 : ℝ) ≤ newLDTBaseHadRejectProb hr f a) :=
      newLDTBaseCorrection_degreeOne_avg_le_three_mul_avg_reject_add_bad basis hr f
    _ ≤ 3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (newLDTBaseHadRejectProb_avg_le_weightedNewLDTReject hroom basis zeta hr f g)
          (by norm_num))
        (newLDTBaseHadRejectBad_eventProb_le_weightedNewLDTReject_div
          hroom basis zeta hr f g)

/-- Uniformly translating the base point of an affine sample preserves the
joint base-point and homogeneous-query event probability.  This is the
affine-sampler reindex in the first summand of Lemma 4.7. -/
theorem affinePoint_homogeneousHadamard_eventProb_eq_avg {m t : ℕ} [Fintype F]
    (E : (Fin m → F) → HomogeneousHadamardQuery t → Prop) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t =>
      E (p.1.1 + (p.1.2.2 : F) • p.1.2.1) p.2) =
      Probability.avg (fun a : Fin m → F => Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        E a L)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  classical
  rw [Probability.eventProb_prod_eq_avg_left]
  have hreindex : (fun L : HomogeneousHadamardQuery t => Probability.eventProb (fun p :
      (Fin m → F) × ((Fin m → F) × Fˣ) => E (p.1 + (p.2.2 : F) • p.2.1) L)) =
      (fun L : HomogeneousHadamardQuery t => Probability.eventProb (fun a : Fin m → F => E a L)) := by
    funext L
    exact PCP.DFKRS.DHK.eventProb_add_shift_eq
      (fun q : (Fin m → F) × Fˣ => (q.2 : F) • q.1) (fun a => E a L)
  rw [hreindex]
  change Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.avg (fun a : Fin m → F => if E a L then 1 else 0)) =
      Probability.avg (fun a : Fin m → F =>
        Probability.avg (fun L : HomogeneousHadamardQuery t => if E a L then 1 else 0))
  rw [Probability.avg_avg_comm]

/-- Lemma 4.7's first union-bound summand: after affine reindexing, the
corrected base Hadamard table disagrees with the base oracle on homogeneous
queries only at twice its Claim 4.6 degree-one disagreement mass. -/
theorem newLDTBaseCorrection_homogeneous_affine_eventProb_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t =>
      f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f
            (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤
      2 * (3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let E : (Fin m → F) → HomogeneousHadamardQuery t → Prop :=
    fun a L => f a (homogeneousHadamardDegreeQuery hr L) ≠
      degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
        (homogeneousHadamardDegreeQuery hr L)
  change Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t =>
      E (p.1.1 + (p.1.2.2 : F) • p.1.2.1) p.2) ≤ _
  calc
    Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
        HomogeneousHadamardQuery t =>
        E (p.1.1 + (p.1.2.2 : F) • p.1.2.1) p.2) =
        Probability.avg (fun a : Fin m → F => Probability.eventProb (E a)) :=
      affinePoint_homogeneousHadamard_eventProb_eq_avg E
    _ ≤ Probability.avg (fun a : Fin m → F => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr Q))) := by
      refine Probability.avg_le_avg fun a => ?_
      change Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        f a (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (homogeneousHadamardDegreeQuery hr L)) ≤ _
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
        (fun Q => f a Q ≠ degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f a)) Q)
    _ = 2 * Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr Q))) := by
      rw [Probability.avg_mul_left]
    _ ≤ 2 * (3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (newLDTBaseCorrection_degreeOne_avg_le_three_mul_newLDTReject_add_div
          basis hroom zeta hr f g) (by norm_num)

/-- Lemma 4.7's first homogeneous-query summand, bounded in terms of the
corrected Algorithm 5 rejection probability. -/
theorem newLDTBaseCorrection_homogeneous_affine_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t =>
      f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f
            (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤
      2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  let E : (Fin m → F) → HomogeneousHadamardQuery t → Prop :=
    fun a L => f a (homogeneousHadamardDegreeQuery hr L) ≠
      degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
        (homogeneousHadamardDegreeQuery hr L)
  change Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
      HomogeneousHadamardQuery t =>
      E (p.1.1 + (p.1.2.2 : F) • p.1.2.1) p.2) ≤ _
  calc
    Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
        HomogeneousHadamardQuery t =>
        E (p.1.1 + (p.1.2.2 : F) • p.1.2.1) p.2) =
        Probability.avg (fun a : Fin m → F => Probability.eventProb (E a)) :=
      affinePoint_homogeneousHadamard_eventProb_eq_avg E
    _ ≤ Probability.avg (fun a : Fin m → F => 2 * Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr Q))) := by
      refine Probability.avg_le_avg fun a => ?_
      change Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        f a (homogeneousHadamardDegreeQuery hr L) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (homogeneousHadamardDegreeQuery hr L)) ≤ _
      exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
        (fun Q => f a Q ≠ degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f a)) Q)
    _ = 2 * Probability.avg (fun a : Fin m → F => Probability.eventProb (fun Q : DegreeHadamardQuery t 1 =>
        f a (degreeHadamardQueryLift hr Q) ≠
          degreeHadamardEncode (basis.repr (newLDTBaseCorrection basis f a))
            (degreeHadamardQueryLift hr Q))) := by
      rw [Probability.avg_mul_left]
    _ ≤ 2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) / (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (newLDTBaseCorrection_degreeOne_avg_le_three_mul_weightedNewLDTReject_add_div
          basis hroom zeta hr f g) (by norm_num)

/-- The first Lemma 4.7 event has the same probability after adjoining
Algorithm 5's independent line and HadTest randomness. -/
theorem newLDTBaseCorrection_homogeneous_eventProb_eq_full_marginal
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
        degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
          (homogeneousHadamardDegreeQuery hr s.L)) =
      Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
        HomogeneousHadamardQuery t =>
        f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (newLDTBaseCorrection basis f
              (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
      ((Fin (c + 2) ↪ F) ×
        (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) := Fintype.ofFinite _
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F) ×
      ((Fin (c + 2) ↪ F) ×
        (DegreeHadamardTestSample t r × DegreeHadamardTestSample t r))) :=
    ⟨(0, 0, alpha0, default, default)⟩
  let e := newLDTFirstSummandSampleEquiv (F := F) m m1 c t r
  let E : ((Fin m → F) × ((Fin m → F) × Fˣ)) × HomogeneousHadamardQuery t → Prop :=
    fun p => f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
      degreeHadamardEncode
        (basis.repr (newLDTBaseCorrection basis f (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
        (homogeneousHadamardDegreeQuery hr p.2)
  have hevent : (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
        degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
          (homogeneousHadamardDegreeQuery hr s.L)) = fun s => E (e s).1 := by
    funext s
    rfl
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
  exact PCP.DFKRS.DHK.eventProb_fst E

/-- Lemma 4.7's first summand on the complete Algorithm 5 sample space. -/
theorem newLDTBaseCorrection_homogeneous_full_eventProb_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hroom : c + 1 < Fintype.card F)
    (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
        degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
          (homogeneousHadamardDegreeQuery hr s.L)) ≤
      2 * (3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  calc
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
          degreeHadamardEncode
            (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
            (homogeneousHadamardDegreeQuery hr s.L)) =
        Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
          HomogeneousHadamardQuery t =>
          f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis f
                (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
              (homogeneousHadamardDegreeQuery hr p.2)) :=
      newLDTBaseCorrection_homogeneous_eventProb_eq_full_marginal basis hroom hr f
    _ ≤ 2 * (3 * Probability.eventProb (newLDTReject (c := c) zeta hr f g) +
        Probability.eventProb (newLDTReject (c := c) zeta hr f g) / (1 / 20 : ℝ)) :=
      newLDTBaseCorrection_homogeneous_affine_eventProb_le basis hroom zeta hr f g

/-- Lemma 4.7's three-event union on Algorithm 5's complete sampler. -/
theorem newLDTBaseCorrection_lineComposed_eventProb_le_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
          (homogeneousHadamardDegreeQuery hr s.L) ≠
        degreeHadamardEncode
          (basis.repr
            ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
          (homogeneousHadamardDegreeQuery hr s.L)) ≤
      2 * (3 * R + R / (1 / 20 : ℝ)) + R +
        (c + 1 : ℝ) *
          (2 * rho *
            (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
            rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
              (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  dsimp
  let A : NewLDTTestSample (F := F) m m1 c t r → Prop := fun s =>
    degreeHadamardEncode
        (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
        (homogeneousHadamardDegreeQuery hr s.L) ≠
      f (fun i => s.a i + s.lambda * s.b i)
        (homogeneousHadamardDegreeQuery hr s.L)
  let B : NewLDTTestSample (F := F) m m1 c t r → Prop := fun s =>
    f (fun i => s.a i + s.lambda * s.b i)
        (homogeneousHadamardDegreeQuery hr s.L) ≠
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
        (setMultilinearPoint m1 c s.lambda) s.v
  let C : NewLDTTestSample (F := F) m m1 c t r → Prop :=
    newLDTThirdSummandBad (zeta := zeta) hroom hfield basis hr g
  have hA : Probability.eventProb A ≤
      2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
          (1 / 20 : ℝ)) := by
    calc
      Probability.eventProb A = Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
          f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
              (homogeneousHadamardDegreeQuery hr s.L)) := by
        rw [show A = (fun s : NewLDTTestSample (F := F) m m1 c t r =>
          f (s.a + (s.lambda : F) • s.b) (homogeneousHadamardDegreeQuery hr s.L) ≠
            degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
              (homogeneousHadamardDegreeQuery hr s.L)) by
          funext s
          exact propext ne_comm]
      _ = Probability.eventProb (fun p : ((Fin m → F) × ((Fin m → F) × Fˣ)) ×
          HomogeneousHadamardQuery t =>
          f (p.1.1 + (p.1.2.2 : F) • p.1.2.1) (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis f
                (p.1.1 + (p.1.2.2 : F) • p.1.2.1)))
              (homogeneousHadamardDegreeQuery hr p.2)) :=
        newLDTBaseCorrection_homogeneous_eventProb_eq_full_marginal basis hroom hr f
      _ ≤ 2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
          Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
            (1 / 20 : ℝ)) :=
        newLDTBaseCorrection_homogeneous_affine_eventProb_le_weightedNewLDTReject
          basis hroom zeta hr f g
  have hB : Probability.eventProb B ≤
      Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) :=
    newLDTLocalCorrectionMismatch_eventProb_le_weightedNewLDTReject
      basis zeta hr f g
  have hC : Probability.eventProb C ≤
      (c + 1 : ℝ) *
        (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            (c + 2 : ℝ) *
              (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                  (1 / 20 : ℝ))))) +
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              (c + 2 : ℝ) *
                (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                  Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                    (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) *
          (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
            Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ))) :=
    newLDTThirdSummand_eventProb_le_weightedNewLDTReject
      hc hzeta hroom hfield basis hr f g
  calc
    Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        degreeHadamardEncode
            (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
            (homogeneousHadamardDegreeQuery hr s.L) ≠
          degreeHadamardEncode
            (basis.repr
              ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
            (homogeneousHadamardDegreeQuery hr s.L)) ≤
        Probability.eventProb A + Probability.eventProb B + Probability.eventProb C := by
      apply Probability.eventProb_union3_le
      intro s hs
      by_cases hA' : A s
      · exact Or.inl hA'
      by_cases hB' : B s
      · exact Or.inr (Or.inl hB')
      exact Or.inr (Or.inr (by
        intro hC'
        apply hs
        calc
          degreeHadamardEncode
              (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
              (homogeneousHadamardDegreeQuery hr s.L) =
            f (fun i => s.a i + s.lambda * s.b i)
                (homogeneousHadamardDegreeQuery hr s.L) := not_ne_iff.mp hA'
          _ = standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
                (fun w => g (s.a, s.b) w (homogeneousHadamardDegreeQuery hr s.L))
                (setMultilinearPoint m1 c s.lambda) s.v := not_ne_iff.mp hB'
          _ = degreeHadamardEncode
                (basis.repr
                  ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
                (homogeneousHadamardDegreeQuery hr s.L) := hC'))
    _ ≤ 2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
          Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
            (1 / 20 : ℝ)) +
        Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
        (c + 1 : ℝ) *
          (2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              (c + 2 : ℝ) *
                (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                  Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                    (1 / 20 : ℝ))))) +
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              (2 * (Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                (c + 2 : ℝ) *
                  (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
                    Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
                      (1 / 20 : ℝ))))) / (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) *
            (2 * (3 * Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) +
              Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g) /
              (1 / 20 : ℝ))) := by
      linarith [hA, hB, hC]

/-- Algorithm 1's TabLDT rejection event on its parameterized nonzero-point
sampler. The table is indexed by its sampled `(a,b)` representation; the soundness proof below
uses all representations of a geometric line simultaneously rather than one fixed shift. -/
def tabLDTReject {m : ℕ}
    (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (s : ((Fin m → F) × (Fin m → F)) × Fˣ) : Prop :=
  f (s.1.1 + (s.2 : F) • s.1.2) ≠ (B s.1).eval (s.2 : F)

/-- On a fixed geometric line through `x` in direction `h`, the row indexed by
`s` is the parameterized table entry based at `x - s*h`, transported back to
the common line coordinate.  Its off-diagonal evaluations are exactly the
TabLDT checks. -/
def tabLDTLineRow {m : ℕ}
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (x h : Fin m → F) (s : F) : Polynomial F :=
  (B (PCP.ALMSS.lineMap x h (-s), h)).comp (Polynomial.X + Polynomial.C s)

/-- A transported table row evaluates at `t` as its original entry at the
nonzero-test coordinate `t + s`. -/
theorem tabLDTLineRow_eval {m : ℕ}
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (x h : Fin m → F) (s t : F) :
    (tabLDTLineRow B x h s).eval t =
      (B (PCP.ALMSS.lineMap x h (-s), h)).eval (t + s) := by
  simp [tabLDTLineRow]

/-- The transported rows preserve the table's univariate degree bound. -/
theorem tabLDTLineRow_natDegree_le {m d : ℕ}
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (hB : ∀ ab, (B ab).natDegree ≤ d)
    (x h : Fin m → F) (s : F) :
    (tabLDTLineRow B x h s).natDegree ≤ d := by
  rw [tabLDTLineRow, PCP.ALMSS.natDegree_comp_X_add_C]
  exact hB _

/-- Away from the omitted diagonal `t + s = 0`, a transported row disagreement
is exactly the original TabLDT rejection at that nonzero parameter. -/
theorem tabLDTLineRow_offDiagonal_iff {m : ℕ}
    (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (x h : Fin m → F) (s t : F) (hne : t + s ≠ 0) :
    (tabLDTLineRow B x h s).eval t ≠ f (PCP.ALMSS.lineMap x h t)
      ↔ tabLDTReject f B
        ((PCP.ALMSS.lineMap x h (-s), h), Units.mk0 (t + s) hne) := by
  have hline :
      PCP.ALMSS.lineMap (PCP.ALMSS.lineMap x h (-s)) h (t + s) =
        PCP.ALMSS.lineMap x h t := by
    funext i
    simp [PCP.ALMSS.lineMap]
    ring
  rw [tabLDTLineRow_eval]
  simp only [tabLDTReject, Units.val_mk0]
  have hpoint :
      PCP.ALMSS.lineMap x h (-s) + (t + s) • h =
        PCP.ALMSS.lineMap (PCP.ALMSS.lineMap x h (-s)) h (t + s) := by
    funext i
    simp [PCP.ALMSS.lineMap]
  rw [hpoint, hline]
  constructor <;> exact Ne.symm

/-- Number of off-diagonal disagreements in one transported row.  The diagonal
coordinate is the only evaluation of this row not tested by TabLDT. -/
def tabLDTLineRowErrorCount [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F) (s : F) : ℕ :=
  (Finset.univ.filter (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t)).card

/-- Total off-diagonal disagreement count of a family of transported rows. -/
def tabLDTOffDiagonalErrorCount [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F) : ℕ :=
  (Finset.univ.filter
    (fun st : F × F => st.1 ≠ st.2 ∧ (R st.1).eval st.2 ≠ A st.2)).card

/-- Double-counting the off-diagonal disagreement cells by their row. -/
theorem tabLDTOffDiagonalErrorCount_eq_sum_rowErrors [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F) :
    tabLDTOffDiagonalErrorCount R A = ∑ s : F, tabLDTLineRowErrorCount R A s := by
  unfold tabLDTOffDiagonalErrorCount tabLDTLineRowErrorCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  change (∑ s : F, ∑ t : F,
      if s ≠ t ∧ (R s).eval t ≠ A t then 1 else 0) =
    ∑ s : F, (Finset.univ.filter
      (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t)).card
  congr 1
  funext s
  rw [Finset.card_filter]

/-- Some row has off-diagonal error count at most the row average. -/
theorem exists_tabLDTLineRowErrorCount_mul_card_le [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F) :
    ∃ s : F, Fintype.card F * tabLDTLineRowErrorCount R A s ≤
      tabLDTOffDiagonalErrorCount R A := by
  obtain ⟨s, _hsmem, hs⟩ := Finset.exists_min_image (Finset.univ : Finset F)
    (tabLDTLineRowErrorCount R A) ⟨0, Finset.mem_univ _⟩
  refine ⟨s, ?_⟩
  calc
    Fintype.card F * tabLDTLineRowErrorCount R A s =
        ∑ _x : F, tabLDTLineRowErrorCount R A s := by simp
    _ ≤ ∑ x : F, tabLDTLineRowErrorCount R A x := by
      exact Finset.sum_le_sum (fun x _ => hs x (Finset.mem_univ _))
    _ = tabLDTOffDiagonalErrorCount R A :=
      (tabLDTOffDiagonalErrorCount_eq_sum_rowErrors R A).symm

/-- If fewer than `|F|-1` off-diagonal cells fail, two distinct rows have no
off-diagonal failures. -/
theorem exists_two_tabLDTLineRows_errorCount_zero [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F)
    (hsmall : tabLDTOffDiagonalErrorCount R A < Fintype.card F - 1) :
    ∃ s₀ s₁ : F, s₀ ≠ s₁ ∧ tabLDTLineRowErrorCount R A s₀ = 0 ∧
      tabLDTLineRowErrorCount R A s₁ = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_tabLDTLineRowErrorCount_mul_card_le R A
  have hzero : tabLDTLineRowErrorCount R A s₀ = 0 := by
    by_contra hne
    have hone : 1 ≤ tabLDTLineRowErrorCount R A s₀ :=
      Nat.one_le_iff_ne_zero.mpr hne
    have hmul : Fintype.card F ≤ Fintype.card F * tabLDTLineRowErrorCount R A s₀ := by
      simpa using Nat.mul_le_mul_left (Fintype.card F) hone
    have hle : Fintype.card F ≤ tabLDTOffDiagonalErrorCount R A := hmul.trans hs₀
    omega
  have hsecond : ∃ s₁ : F, s₀ ≠ s₁ ∧ tabLDTLineRowErrorCount R A s₁ = 0 := by
    by_contra h
    push Not at h
    have hper : ∀ s ∈ (Finset.univ.erase s₀ : Finset F),
        1 ≤ tabLDTLineRowErrorCount R A s := by
      intro s hs
      exact Nat.one_le_iff_ne_zero.mpr
        (h s (by simpa [eq_comm] using (Finset.mem_erase.mp hs).1))
    have hsum : Fintype.card F - 1 ≤ ∑ s : F, tabLDTLineRowErrorCount R A s := by
      calc
        Fintype.card F - 1 = (Finset.univ.erase s₀ : Finset F).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ = ∑ _s ∈ (Finset.univ.erase s₀ : Finset F), 1 := by simp
        _ ≤ ∑ s ∈ (Finset.univ.erase s₀ : Finset F), tabLDTLineRowErrorCount R A s :=
          Finset.sum_le_sum hper
        _ ≤ ∑ s : F, tabLDTLineRowErrorCount R A s := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
    rw [← tabLDTOffDiagonalErrorCount_eq_sum_rowErrors] at hsum
    omega
  obtain ⟨s₁, hs₀s₁, hs₁⟩ := hsecond
  exact ⟨s₀, s₁, hs₀s₁, hzero, hs₁⟩

/-- A zero off-diagonal row can disagree with the point table only at its
omitted diagonal coordinate. -/
theorem tabLDTLineRow_fullErrorCount_le_one_of_errorCount_zero [Fintype F]
    [DecidableEq F] (R : F → Polynomial F) (A : F → F) (s : F)
    (hzero : tabLDTLineRowErrorCount R A s = 0) :
    (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card ≤ 1 := by
  change (Finset.univ.filter (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t)).card = 0 at hzero
  calc
    (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card ≤ ({s} : Finset F).card := by
      apply Finset.card_le_card
      intro t ht
      have htbad := Finset.mem_filter.mp ht
      rw [Finset.mem_singleton]
      by_contra hts
      have hbad : t ∈ Finset.univ.filter
          (fun u : F => s ≠ u ∧ (R s).eval u ≠ A u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eq_comm] using hts, htbad.2⟩
      have hempty : Finset.univ.filter
          (fun u : F => s ≠ u ∧ (R s).eval u ≠ A u) = ∅ :=
        Finset.card_eq_zero.mp hzero
      rw [hempty] at hbad
      simp at hbad
    _ = 1 := by simp

/-- A row has at most one more full-line error than its off-diagonal error
count. -/
theorem tabLDTLineRow_fullErrorCount_le_errorCount_add_one [Fintype F]
    [DecidableEq F] (R : F → Polynomial F) (A : F → F) (s : F) :
    (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card ≤
      tabLDTLineRowErrorCount R A s + 1 := by
  unfold tabLDTLineRowErrorCount
  calc
    (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card
        ≤ ((Finset.univ.filter (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t) ∪ {s}).card) := by
          apply Finset.card_le_card
          intro t ht
          have htbad := Finset.mem_filter.mp ht
          rw [Finset.mem_union]
          by_cases hst : s = t
          · right
            simp [hst]
          · left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, htbad.2⟩
    _ ≤ (Finset.univ.filter (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t)).card +
        ({s} : Finset F).card := Finset.card_union_le _ _
    _ = (Finset.univ.filter (fun t : F => s ≠ t ∧ (R s).eval t ≠ A t)).card + 1 := by simp

/-- Two distinct zero-error rows are equal by univariate root uniqueness, and
their complementary omitted coordinates therefore recover a fully correct
row. -/
theorem tabLDTLineRow_fullErrorCount_zero_of_two_errorCounts_zero [Fintype F]
    [DecidableEq F] (R : F → Polynomial F) (A : F → F) (d : ℕ)
    (hdegree : ∀ s, (R s).natDegree ≤ d)
    (hfield : d + 2 < Fintype.card F) {s₀ s₁ : F} (hs : s₀ ≠ s₁)
    (hzero₀ : tabLDTLineRowErrorCount R A s₀ = 0)
    (hzero₁ : tabLDTLineRowErrorCount R A s₁ = 0) :
    (Finset.univ.filter (fun t : F => (R s₀).eval t ≠ A t)).card = 0 := by
  have hfull₀ := tabLDTLineRow_fullErrorCount_le_one_of_errorCount_zero R A s₀ hzero₀
  have hfull₁ := tabLDTLineRow_fullErrorCount_le_one_of_errorCount_zero R A s₁ hzero₁
  have hrows : R s₀ = R s₁ := by
    apply PCP.ALMSS.eq_of_close_to_common d (R s₀) (R s₁) A 1 1
    · exact hdegree s₀
    · exact hdegree s₁
    · exact hfull₀
    · exact hfull₁
    · omega
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨t, ht⟩
  have htbad := Finset.mem_filter.mp ht
  by_cases ht₀ : t = s₀
  · have hnot : s₁ ≠ t := by simpa [ht₀] using hs.symm
    have hbad : t ∈ Finset.univ.filter
        (fun u : F => s₁ ≠ u ∧ (R s₁).eval u ≠ A u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, by simpa [hrows, ht₀] using htbad.2⟩
    have hempty : Finset.univ.filter
        (fun u : F => s₁ ≠ u ∧ (R s₁).eval u ≠ A u) = ∅ := by
      apply Finset.card_eq_zero.mp
      exact hzero₁
    rw [hempty] at hbad
    simp at hbad
  · have hbad : t ∈ Finset.univ.filter
        (fun u : F => s₀ ≠ u ∧ (R s₀).eval u ≠ A u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eq_comm] using ht₀, htbad.2⟩
    have hempty : Finset.univ.filter
        (fun u : F => s₀ ≠ u ∧ (R s₀).eval u ≠ A u) = ∅ := by
      apply Finset.card_eq_zero.mp
      exact hzero₀
    rw [hempty] at hbad
    simp at hbad

/-- On every field line, one degree-bounded transported row has full error
count at most twice the total off-diagonal count after normalizing by
`|F|-1`.  This is the diagonal-recovery step of TabLDT soundness. -/
theorem exists_tabLDTLineRow_fullErrorCount_mul_card_sub_one_le_two_mul_offDiagonal
    [Fintype F] [DecidableEq F] (R : F → Polynomial F) (A : F → F) (d : ℕ)
    (hdegree : ∀ s, (R s).natDegree ≤ d)
    (hfield : d + 2 < Fintype.card F) :
    ∃ s : F,
      (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card * (Fintype.card F - 1)
        ≤ 2 * tabLDTOffDiagonalErrorCount R A := by
  by_cases hsmall : tabLDTOffDiagonalErrorCount R A < Fintype.card F - 1
  · obtain ⟨s₀, s₁, hs, hzero₀, hzero₁⟩ :=
      exists_two_tabLDTLineRows_errorCount_zero R A hsmall
    refine ⟨s₀, ?_⟩
    rw [tabLDTLineRow_fullErrorCount_zero_of_two_errorCounts_zero
      R A d hdegree hfield hs hzero₀ hzero₁]
    simp
  · obtain ⟨s, hs⟩ := exists_tabLDTLineRowErrorCount_mul_card_le R A
    refine ⟨s, ?_⟩
    have hlarge : Fintype.card F - 1 ≤ tabLDTOffDiagonalErrorCount R A := by omega
    have hrow : (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card ≤
        tabLDTLineRowErrorCount R A s + 1 :=
      tabLDTLineRow_fullErrorCount_le_errorCount_add_one R A s
    have hmain : tabLDTLineRowErrorCount R A s * (Fintype.card F - 1) ≤
        tabLDTOffDiagonalErrorCount R A := by
      calc
        tabLDTLineRowErrorCount R A s * (Fintype.card F - 1) ≤
            tabLDTLineRowErrorCount R A s * Fintype.card F :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = Fintype.card F * tabLDTLineRowErrorCount R A s := by ring
        _ ≤ tabLDTOffDiagonalErrorCount R A := hs
    calc
      (Finset.univ.filter (fun t : F => (R s).eval t ≠ A t)).card * (Fintype.card F - 1) ≤
          (tabLDTLineRowErrorCount R A s + 1) * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ hrow
      _ = tabLDTLineRowErrorCount R A s * (Fintype.card F - 1) +
          (Fintype.card F - 1) := by ring
      _ ≤ tabLDTOffDiagonalErrorCount R A + tabLDTOffDiagonalErrorCount R A :=
        Nat.add_le_add hmain hlarge
      _ = 2 * tabLDTOffDiagonalErrorCount R A := by ring

/-- Reindex an ordered pair of distinct field elements by its first coordinate
and its nonzero difference. -/
def tabLDTDistinctPairEquiv [DecidableEq F] :
    {st : F × F // st.1 ≠ st.2} ≃ F × Fˣ where
  toFun := fun st =>
    (st.1.1, Units.mk0 (st.1.2 - st.1.1) (sub_ne_zero.mpr (Ne.symm st.2)))
  invFun := fun p => ⟨(p.1, p.1 + (p.2 : F)), by
    intro h
    apply p.2.ne_zero
    have hu : p.1 = p.1 + (p.2 : F) := h
    calc
      (p.2 : F) = (p.1 + (p.2 : F)) - p.1 := by ring
      _ = p.1 - p.1 := by rw [← hu]
      _ = 0 := sub_self _⟩
  left_inv := by
    rintro ⟨⟨s, t⟩, hst⟩
    apply Subtype.ext
    simp only [Units.val_mk0]
    apply Prod.ext <;> simp
  right_inv := by
    rintro ⟨s, u⟩
    apply Prod.ext
    · rfl
    · apply Units.ext
      simp

/-- The off-diagonal ordered-pair space has cardinality `|F|(|F|-1)`. -/
theorem tabLDTDistinctPair_card [Fintype F] [DecidableEq F] :
    letI : Fintype {st : F × F // st.1 ≠ st.2} := by
      classical
      exact Subtype.fintype _
    Fintype.card {st : F × F // st.1 ≠ st.2} = Fintype.card F * (Fintype.card F - 1) := by
  classical
  let _ : Fintype {st : F × F // st.1 ≠ st.2} := Subtype.fintype _
  rw [Fintype.card_congr (tabLDTDistinctPairEquiv (F := F)), Fintype.card_prod]
  congr 1
  exact Fintype.card_units F

/-- Filtering the off-diagonal subtype by row disagreement gives the same
cardinality as filtering the ambient pair space by both predicates. -/
theorem tabLDTDistinctPair_errorCount_eq [Fintype F] [DecidableEq F]
    (R : F → Polynomial F) (A : F → F) :
    letI : Fintype {st : F × F // st.1 ≠ st.2} := by
      classical
      exact Subtype.fintype _
    (Finset.univ.filter (fun st : {st : F × F // st.1 ≠ st.2} =>
      (R st.1.1).eval st.1.2 ≠ A st.1.2)).card =
      tabLDTOffDiagonalErrorCount R A := by
  classical
  let _ : Fintype {st : F × F // st.1 ≠ st.2} := Subtype.fintype _
  let E : {st : F × F // st.1 ≠ st.2} → Prop := fun st =>
    (R st.1.1).eval st.1.2 ≠ A st.1.2
  let P : F × F → Prop := fun st => st.1 ≠ st.2 ∧ (R st.1).eval st.2 ≠ A st.2
  let _ : Fintype {st : {st : F × F // st.1 ≠ st.2} // E st} := Subtype.fintype _
  let _ : Fintype {st : F × F // P st} := Subtype.fintype _
  change (Finset.univ.filter E).card = (Finset.univ.filter P).card
  rw [← Fintype.card_subtype E, ← Fintype.card_subtype P]
  exact Fintype.card_congr
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro p; apply Subtype.ext; rfl }

/-- Normalize the fixed-line count inequality by the full and off-diagonal
sample-space cardinalities. -/
theorem tabLDT_normalized_count_le {C D q : ℕ} (hq : 0 < q) (hqm : 0 < q - 1)
    (hcount : C * (q - 1) ≤ 2 * D) :
    (C : ℝ) / (q : ℝ) ≤
      2 * ((D : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqmR : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hqm
  have hcountR : (C : ℝ) * ((q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) * (D : ℝ) := by
    exact_mod_cast hcount
  calc
    (C : ℝ) / (q : ℝ) =
        ((C : ℝ) * ((q - 1 : ℕ) : ℝ)) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
      field_simp
    _ ≤ (2 * (D : ℝ)) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right hcountR (le_of_lt (mul_pos hqR hqmR))
    _ = 2 * ((D : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) := by ring

/-- The diagonal-recovery count bound, normalized as a fixed-line probability
statement. -/
theorem exists_tabLDTLineRow_eventProb_le_two_mul_offDiagonal [Fintype F]
    [DecidableEq F] (R : F → Polynomial F) (A : F → F) (d : ℕ)
    (hdegree : ∀ s, (R s).natDegree ≤ d)
    (hfield : d + 2 < Fintype.card F) :
    letI : Fintype {st : F × F // st.1 ≠ st.2} := by
      classical
      exact Subtype.fintype _
    ∃ s : F,
      Probability.eventProb (fun t : F => (R s).eval t ≠ A t) ≤
        2 * Probability.eventProb (fun st : {st : F × F // st.1 ≠ st.2} =>
          (R st.1.1).eval st.1.2 ≠ A st.1.2) := by
  classical
  let _ : Fintype {st : F × F // st.1 ≠ st.2} := Subtype.fintype _
  obtain ⟨s, hs⟩ :=
    exists_tabLDTLineRow_fullErrorCount_mul_card_sub_one_le_two_mul_offDiagonal
      R A d hdegree hfield
  refine ⟨s, ?_⟩
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    PCP.DFKRS.DHK.eventProb_eq_card_filter_div,
    tabLDTDistinctPair_errorCount_eq, tabLDTDistinctPair_card]
  push_cast
  apply tabLDT_normalized_count_le
  · exact Fintype.card_pos
  · have htwo : 2 < Fintype.card F := by omega
    omega
  · exact hs

/-- On a fixed geometric line, the best degree-`≤d` polynomial has full-line
failure at most twice the off-diagonal error of the complete parameterized
TabLDT table. -/
theorem tabLDTLineRow_bestLineOracle_eventProb_le_two_mul_offDiagonal {m d : ℕ}
    [Fintype F] [DecidableEq F] (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (hdegree : ∀ ab, (B ab).natDegree ≤ d)
    (hfield : d + 2 < Fintype.card F) (x h : Fin m → F) :
    letI : Fintype {st : F × F // st.1 ≠ st.2} := by
      classical
      exact Subtype.fintype _
    Probability.eventProb (fun t : F =>
      (PCP.ALMSS.bestLineOracle f d (x, h)).eval t ≠ f (PCP.ALMSS.lineMap x h t)) ≤
      2 * Probability.eventProb (fun st : {st : F × F // st.1 ≠ st.2} =>
        (tabLDTLineRow B x h (-st.1.1)).eval st.1.2 ≠
          f (PCP.ALMSS.lineMap x h st.1.2)) := by
  classical
  let _ : Fintype {st : F × F // st.1 ≠ st.2} := Subtype.fintype _
  let R : F → Polynomial F := fun s => tabLDTLineRow B x h (-s)
  let A : F → F := fun t => f (PCP.ALMSS.lineMap x h t)
  obtain ⟨s, hs⟩ := exists_tabLDTLineRow_eventProb_le_two_mul_offDiagonal R A d
    (fun s => tabLDTLineRow_natDegree_le B hdegree x h (-s)) hfield
  let C : PCP.ALMSS.LineOracle F m := fun _ => R s
  have hC : PCP.ALMSS.OracleDegreeLE C d := fun _ =>
    tabLDTLineRow_natDegree_le B hdegree x h (-s)
  have hbest := PCP.ALMSS.perLine_bestLineOracle_fail_le f d C hC (x, h)
  exact hbest.trans hs

/-- A common-line coordinate, a row basepoint, and an evaluation coordinate
whose sum is nonzero.  This is the off-diagonal sample space of the TabLDT table. -/
def tabLDTOffDiagonalSample (m : ℕ) : Type _ :=
  {p : ((Fin m → F) × (Fin m → F)) × (F × F) // p.2.2 + p.2.1 ≠ 0}

/-- Exact reindexing from all transported off-diagonal row evaluations to an
Algorithm 1 sample plus its otherwise-independent common-line coordinate. -/
def tabLDTOffDiagonalEquiv (m : ℕ) :
    tabLDTOffDiagonalSample (F := F) m ≃
      ((((Fin m → F) × (Fin m → F)) × Fˣ) × F) where
  toFun := fun p =>
    (((PCP.ALMSS.lineMap p.1.1.1 p.1.1.2 (-p.1.2.1), p.1.1.2),
      Units.mk0 (p.1.2.2 + p.1.2.1) p.2), p.1.2.2)
  invFun := fun q =>
    ⟨((q.1.1.1 + ((q.1.2 : F) - q.2) • q.1.1.2, q.1.1.2),
      ((q.1.2 : F) - q.2, q.2)), by
      simp⟩
  left_inv := by
    rintro ⟨⟨⟨x, h⟩, s, t⟩, hne⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · funext i
        simp [PCP.ALMSS.lineMap]
      · rfl
    · apply Prod.ext
      · simp only [Units.val_mk0]
        ring
      · rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, lambda⟩, t⟩
    change
      (((PCP.ALMSS.lineMap (a + ((lambda : F) - t) • b) b (-((lambda : F) - t)), b),
        Units.mk0 (t + ((lambda : F) - t)) _) , t) = (((a, b), lambda), t)
    apply Prod.ext
    · change
        ((PCP.ALMSS.lineMap (a + ((lambda : F) - t) • b) b (-((lambda : F) - t)), b),
          Units.mk0 (t + ((lambda : F) - t)) _) = ((a, b), lambda)
      apply Prod.ext
      · change
          (PCP.ALMSS.lineMap (a + ((lambda : F) - t) • b) b
            (-((lambda : F) - t)), b) = (a, b)
        apply Prod.ext
        · funext i
          simp [PCP.ALMSS.lineMap]
          ring
        · rfl
      · apply Units.ext
        simp
    · rfl

/-- The off-diagonal transported-row disagreement mass is exactly the TabLDT
rejection mass.  The extra common-line coordinate in
`tabLDTOffDiagonalEquiv` is independent and is marginalized here. -/
theorem tabLDTLineRow_offDiagonal_eventProb_eq {m : ℕ} [Fintype F] [Fintype Fˣ]
    [Fintype (tabLDTOffDiagonalSample (F := F) m)]
    (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F) :
    Probability.eventProb (fun p : tabLDTOffDiagonalSample (F := F) m =>
      (tabLDTLineRow B p.1.1.1 p.1.1.2 p.1.2.1).eval p.1.2.2 ≠
        f (PCP.ALMSS.lineMap p.1.1.1 p.1.1.2 p.1.2.2)) =
      Probability.eventProb (tabLDTReject f B) := by
  classical
  let E : tabLDTOffDiagonalSample (F := F) m → Prop := fun p =>
    (tabLDTLineRow B p.1.1.1 p.1.1.2 p.1.2.1).eval p.1.2.2 ≠
      f (PCP.ALMSS.lineMap p.1.1.1 p.1.1.2 p.1.2.2)
  let E' : (((Fin m → F) × (Fin m → F)) × Fˣ) × F → Prop := fun q =>
    tabLDTReject f B q.1
  change Probability.eventProb E = Probability.eventProb (tabLDTReject f B)
  rw [show E = fun p => E' (tabLDTOffDiagonalEquiv (F := F) m p) by
    funext p
    apply propext
    exact tabLDTLineRow_offDiagonal_iff f B p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2]
  rw [PCP.DFKRS.DHK.eventProb_comp_equiv (tabLDTOffDiagonalEquiv (F := F) m) E']
  exact PCP.DFKRS.DHK.eventProb_fst (tabLDTReject f B)

/-- Reindex a transported row index and a distinct evaluation coordinate into
the `(shift, coordinate)` pairs used by `tabLDTOffDiagonalSample`. This change of variables
preserves the total TabLDT off-diagonal mass. -/
def tabLDTDistinctRowSampleEquiv [DecidableEq F] (m : ℕ) :
    (((Fin m → F) × (Fin m → F)) × {st : F × F // st.1 ≠ st.2}) ≃
      tabLDTOffDiagonalSample (F := F) m where
  toFun := fun p =>
    ⟨((p.1.1, p.1.2), (-p.2.1.1, p.2.1.2)), by
      intro hzero
      apply p.2.2
      have hts : p.2.1.2 = p.2.1.1 := by
        linear_combination hzero
      exact hts.symm⟩
  invFun := fun p =>
    ((p.1.1.1, p.1.1.2), ⟨(-p.1.2.1, p.1.2.2), by
      intro hst
      apply p.2
      rw [← hst]
      simp⟩)
  left_inv := by
    rintro ⟨⟨x, h⟩, ⟨⟨s, t⟩, hst⟩⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp
  right_inv := by
    rintro ⟨⟨⟨x, h⟩, ⟨r, t⟩⟩, hrt⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp

/-- The global mass of the fixed-line off-diagonal rows is exactly Algorithm
1's TabLDT rejection probability. -/
theorem tabLDTDistinctRow_eventProb_eq_tabLDTReject {m : ℕ} [Fintype F]
    [DecidableEq F] [Fintype Fˣ] [Fintype {st : F × F // st.1 ≠ st.2}]
    [Fintype (tabLDTOffDiagonalSample (F := F) m)] (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F) :
    Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
        {st : F × F // st.1 ≠ st.2} =>
      (tabLDTLineRow B p.1.1 p.1.2 (-p.2.1.1)).eval p.2.1.2 ≠
        f (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2.1.2)) =
      Probability.eventProb (tabLDTReject f B) := by
  classical
  let E : tabLDTOffDiagonalSample (F := F) m → Prop := fun p =>
    (tabLDTLineRow B p.1.1.1 p.1.1.2 p.1.2.1).eval p.1.2.2 ≠
      f (PCP.ALMSS.lineMap p.1.1.1 p.1.1.2 p.1.2.2)
  rw [show (fun p : ((Fin m → F) × (Fin m → F)) ×
      {st : F × F // st.1 ≠ st.2} =>
      (tabLDTLineRow B p.1.1 p.1.2 (-p.2.1.1)).eval p.2.1.2 ≠
        f (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2.1.2)) =
      fun p => E (tabLDTDistinctRowSampleEquiv (F := F) m p) by
        funext p
        rfl]
  rw [PCP.DFKRS.DHK.eventProb_comp_equiv
    (tabLDTDistinctRowSampleEquiv (F := F) m) E]
  simpa [E] using tabLDTLineRow_offDiagonal_eventProb_eq f B

/-- Algorithm 1's complete TabLDT rejection probability controls the failure
rate of the best degree-bounded line oracle. The proof averages the fixed-line
diagonal-recovery bound and then applies the reindexing above. -/
theorem lineFailRate_bestLineOracle_le_two_mul_tabLDTReject {m d : ℕ}
    [Fintype F] [DecidableEq F] [Fintype Fˣ] (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (hdegree : ∀ ab, (B ab).natDegree ≤ d)
    (hfield : d + 2 < Fintype.card F) :
    let : Fintype {st : F × F // st.1 ≠ st.2} := by
      classical
      exact Subtype.fintype _
    let : Fintype (tabLDTOffDiagonalSample (F := F) m) := by
      classical
      exact Subtype.fintype _
    PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤
      2 * Probability.eventProb (tabLDTReject f B) := by
  classical
  let : Fintype {st : F × F // st.1 ≠ st.2} := by
    exact Subtype.fintype _
  let : Fintype (tabLDTOffDiagonalSample (F := F) m) := by
    exact Subtype.fintype _
  rw [PCP.ALMSS.lineFailRate, Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun xh : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun t : F =>
          (PCP.ALMSS.bestLineOracle f d xh).eval t ≠
            f (PCP.ALMSS.lineMap xh.1 xh.2 t))) ≤
      Probability.avg (fun xh : (Fin m → F) × (Fin m → F) =>
        2 * Probability.eventProb (fun st : {st : F × F // st.1 ≠ st.2} =>
          (tabLDTLineRow B xh.1 xh.2 (-st.1.1)).eval st.1.2 ≠
            f (PCP.ALMSS.lineMap xh.1 xh.2 st.1.2))) := by
        apply Probability.avg_le_avg
        intro xh
        exact tabLDTLineRow_bestLineOracle_eventProb_le_two_mul_offDiagonal
          f B hdegree hfield xh.1 xh.2
    _ = 2 * Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) ×
        {st : F × F // st.1 ≠ st.2} =>
        (tabLDTLineRow B p.1.1 p.1.2 (-p.2.1.1)).eval p.2.1.2 ≠
          f (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2.1.2)) := by
        rw [Probability.eventProb_prod_eq_avg_right, Probability.avg_mul_left]
    _ = 2 * Probability.eventProb (tabLDTReject f B) := by
        rw [tabLDTDistinctRow_eventProb_eq_tabLDTReject f B]

/-- Theorem 2.12 (lines-table soundness), in the form needed by the warmup:
a small complete TabLDT rejection probability yields a degree-`≤ d` polynomial
within four times that probability of the point table. -/
theorem tabLDT_strong_soundness {m d : ℕ} [Fintype F] [DecidableEq F] [Fintype Fˣ]
    (f : (Fin m → F) → F)
    (B : ((Fin m → F) × (Fin m → F)) → Polynomial F)
    (hdegree : ∀ ab, (B ab).natDegree ≤ d)
    (hfield : 100000 * (d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall : 2 * Probability.eventProb (tabLDTReject f B) ≤ 1 / 100000) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
      PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) ≤
        4 * Probability.eventProb (tabLDTReject f B) := by
  classical
  have hlinefield : d + 2 < Fintype.card F := by
    have hpow : d + 1 ≤ (d + 1) ^ 3 := Nat.le_self_pow (by omega) _
    calc
      d + 2 < 100000 * (d + 1) := by omega
      _ ≤ 100000 * (d + 1) ^ 3 := by gcongr
      _ ≤ Fintype.card F := hfield
  have hline : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤
      2 * Probability.eventProb (tabLDTReject f B) :=
    lineFailRate_bestLineOracle_le_two_mul_tabLDTReject f B hdegree hlinefield
  obtain ⟨P, hPdegree, hPdist⟩ := PCP.ALMSS.almss_strong_unconditional d f hfield
    (PCP.ALMSS.bestLineOracle f d) (PCP.ALMSS.bestLineOracle_degreeLE f d)
    (hline.trans hsmall)
  refine ⟨P, hPdegree, ?_⟩
  calc
    PCP.ALMSS.dist f (fun x => MvPolynomial.eval x P) ≤
        2 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) := hPdist
    _ ≤ 2 * (2 * Probability.eventProb (tabLDTReject f B)) := by gcongr
    _ = 4 * Probability.eventProb (tabLDTReject f B) := by ring

/-- The scalar TabLDT mismatch in Lemma 4.7, viewed on the complete sampler. -/
def newLDTTabLDTMismatch {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (s : NewLDTTestSample (F := F) m m1 c t r) : Prop :=
  tabLDTReject (newLDTBaseCorrection basis f)
    (newLDTLineComposedPolynomial hroom hfield basis g)
    ((s.a, s.b), s.lambda)

/-- The scalar TabLDT event is independent of Algorithm 5's auxiliary
randomness.  Marginalizing that randomness leaves exactly the native
lines-table sampler on `(a,b,lambda)`. -/
theorem newLDTTabLDTMismatch_eventProb_eq_tabLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) =
      Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
        (newLDTLineComposedPolynomial hroom hfield basis g)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let A := (Fin m → F) × ((Fin m → F) × Fˣ)
  let p : A → F := fun x => newLDTBaseCorrection basis f
    (x.1 + (x.2.2 : F) • x.2.1)
  let q : A → F := fun x =>
    (newLDTLineComposedPolynomial hroom hfield basis g (x.1, x.2.1)).eval x.2.2
  have hscalar : Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) =
      Probability.eventProb (fun x : A => p x ≠ q x) := by
    change Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      p (s.a, (s.b, s.lambda)) ≠ q (s.a, (s.b, s.lambda))) = _
    calc
      Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) =
          Probability.eventProb (fun z : A × HomogeneousHadamardQuery t => p z.1 ≠ q z.1) := by
        exact newLDTFirstSummand_eventProb_eq_marginal hroom (fun x _ => p x ≠ q x)
      _ = Probability.eventProb (fun x : A => p x ≠ q x) :=
        PCP.DFKRS.DHK.eventProb_fst (fun x : A => p x ≠ q x)
  have hassoc : Probability.eventProb (fun x : A => p x ≠ q x) =
      Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
        (newLDTLineComposedPolynomial hroom hfield basis g)) := by
    let e := Equiv.prodAssoc (Fin m → F) (Fin m → F) Fˣ
    calc
      Probability.eventProb (fun x : A => p x ≠ q x) =
          Probability.eventProb (fun y : ((Fin m → F) × (Fin m → F)) × Fˣ =>
            p (e y) ≠ q (e y)) :=
        (PCP.DFKRS.DHK.eventProb_comp_equiv e (fun x : A => p x ≠ q x)).symm
      _ = Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
          (newLDTLineComposedPolynomial hroom hfield basis g)) := by
        congr 1
  exact hscalar.trans hassoc

/-- Theorem 4.1's application of the lines-table theorem (Theorem 2.12). The NewLDT hypotheses
construct the composed table, and the separate field-size hypothesis is the paper's requirement
for its resulting degree. -/
theorem newLDTBaseCorrection_tabLDT_strong_soundness
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Fintype Fˣ] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (htabfield : 100000 * (c * ((m1 - 1) * m1 ^ (c - 1)) + 1) ^ 3 ≤
      Fintype.card F)
    (hsmall : 2 * Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
      (newLDTLineComposedPolynomial hroom hfield basis g)) ≤ 1 / 100000) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ c * ((m1 - 1) * m1 ^ (c - 1)) ∧
      PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun x => MvPolynomial.eval x P) ≤
        4 * Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
          (newLDTLineComposedPolynomial hroom hfield basis g)) := by
  classical
  exact tabLDT_strong_soundness (newLDTBaseCorrection basis f)
    (newLDTLineComposedPolynomial hroom hfield basis g)
    (fun ab => newLDTLineComposedPolynomial_natDegree_le hroom hfield basis g ab)
    htabfield hsmall

/-- Theorem 4.1's TabLDT consequence at the paper degree `d' = 4*c*d`. -/
theorem newLDTBaseCorrection_tabLDT_strong_soundness_four_mul
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Fintype Fˣ] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hsmall : 2 * Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
      (newLDTLineComposedPolynomial hroom hfield basis g)) ≤ 1 / 100000) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ 4 * c * d ∧
      PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun x => MvPolynomial.eval x P) ≤
        4 * Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
          (newLDTLineComposedPolynomial hroom hfield basis g)) := by
  exact tabLDT_strong_soundness (newLDTBaseCorrection basis f)
    (newLDTLineComposedPolynomial hroom hfield basis g)
    (fun ab => newLDTLineComposedPolynomial_natDegree_le_four_mul
      hroom hfield basis g hc hcm hd ab)
    htabfield hsmall

/-- Theorem 4.1's TabLDT consequence, expressed on Algorithm 5's complete sampler. The only
step is the scalar marginal from Lemma 4.7's sampler to the TabLDT sampler. -/
theorem newLDTBaseCorrection_tabLDT_strong_soundness_four_mul_of_mismatch
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 1 / 100000 →
      ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ 4 * c * d ∧
        PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun x => MvPolynomial.eval x P) ≤
          4 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  intro hsmall
  have htabsmall : 2 * Probability.eventProb (tabLDTReject (newLDTBaseCorrection basis f)
      (newLDTLineComposedPolynomial hroom hfield basis g)) ≤ 1 / 100000 := by
    rw [← newLDTTabLDTMismatch_eventProb_eq_tabLDTReject hroom hfield basis f g]
    exact hsmall
  obtain ⟨P, hPdegree, hPdist⟩ :=
    newLDTBaseCorrection_tabLDT_strong_soundness_four_mul hroom hfield basis f g
      hc hcm hd htabfield htabsmall
  refine ⟨P, hPdegree, ?_⟩
  rw [newLDTTabLDTMismatch_eventProb_eq_tabLDTReject hroom hfield basis f g]
  exact hPdist

/-- Observation 3.8 converts Lemma 4.7's homogeneous-query mismatch into
twice its scalar TabLDT mismatch on the same complete sampler. -/
theorem newLDTTabLDTMismatch_eventProb_le_two_mul_homogeneous
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      2 * Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
        degreeHadamardEncode
            (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
            (homogeneousHadamardDegreeQuery hr s.L) ≠
          degreeHadamardEncode
            (basis.repr
              ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
            (homogeneousHadamardDegreeQuery hr s.L)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let : Nonempty (HomogeneousHadamardQuery t) := ⟨0⟩
  let A := (Fin m → F) × ((Fin m → F) × Fˣ)
  let p : A → F := fun x => newLDTBaseCorrection basis f (x.1 + (x.2.2 : F) • x.2.1)
  let q : A → F := fun x =>
    (newLDTLineComposedPolynomial hroom hfield basis g (x.1, x.2.1)).eval x.2.2
  let pc : A → Fin t → ZMod 2 := fun x i => basis.repr (p x) i
  let qc : A → Fin t → ZMod 2 := fun x i => basis.repr (q x) i
  have hscalar : Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) =
      Probability.eventProb (fun x : A => p x ≠ q x) := by
    change Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      p (s.a, (s.b, s.lambda)) ≠ q (s.a, (s.b, s.lambda))) = _
    calc
      Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) =
          Probability.eventProb (fun z : A × HomogeneousHadamardQuery t => p z.1 ≠ q z.1) := by
        exact newLDTFirstSummand_eventProb_eq_marginal hroom (fun x _ => p x ≠ q x)
      _ = Probability.eventProb (fun x : A => p x ≠ q x) :=
        PCP.DFKRS.DHK.eventProb_fst (fun x : A => p x ≠ q x)
  have hquery : Probability.eventProb (fun s : NewLDTTestSample (F := F) m m1 c t r =>
      degreeHadamardEncode
          (basis.repr (newLDTBaseCorrection basis f (s.a + (s.lambda : F) • s.b)))
          (homogeneousHadamardDegreeQuery hr s.L) ≠
        degreeHadamardEncode
          (basis.repr
            ((newLDTLineComposedPolynomial hroom hfield basis g (s.a, s.b)).eval s.lambda))
          (homogeneousHadamardDegreeQuery hr s.L)) =
      (1 / 2 : ℝ) * Probability.eventProb (fun x : A => p x ≠ q x) := by
    calc
      _ = Probability.eventProb (fun z : A × HomogeneousHadamardQuery t =>
          degreeHadamardEncode (basis.repr (p z.1)) (homogeneousHadamardDegreeQuery hr z.2) ≠
            degreeHadamardEncode (basis.repr (q z.1)) (homogeneousHadamardDegreeQuery hr z.2)) := by
        exact newLDTFirstSummand_eventProb_eq_marginal hroom (fun x L =>
          degreeHadamardEncode (basis.repr (p x)) (homogeneousHadamardDegreeQuery hr L) ≠
            degreeHadamardEncode (basis.repr (q x)) (homogeneousHadamardDegreeQuery hr L))
      _ = Probability.eventProb (fun z : A × HomogeneousHadamardQuery t =>
          homogeneousHadamardEncode (pc z.1) z.2 ≠
            homogeneousHadamardEncode (qc z.1) z.2) := by
        apply congrArg Probability.eventProb
        funext z
        simp [pc, qc, degreeHadamardEncode_homogeneousHadamardDegreeQuery]
      _ = (1 / 2 : ℝ) * Probability.eventProb (fun x : A => pc x ≠ qc x) :=
        by
          simpa only using
            (homogeneousHadamardEncodeFunction_eventProb pc qc)
      _ = (1 / 2 : ℝ) * Probability.eventProb (fun x : A => p x ≠ q x) := by
        rw [show (fun x : A => pc x ≠ qc x) =
          (fun x : A => p x ≠ q x) by
          funext x
          apply propext
          constructor
          · intro h hvalue
            apply h
            apply funext
            intro i
            simp [pc, qc, hvalue]
          · intro h hcoord
            apply h
            apply basis.repr.injective
            apply Finsupp.ext
            intro i
            exact congrFun hcoord i]
  rw [hscalar]
  linarith [hquery]

/-- Lemma 4.7's scalar TabLDT rejection bound.  Observation 3.8 transfers the
complete-sampler homogeneous-query union to the scalar mismatch, costing its
factor of two. -/
theorem newLDTTabLDTMismatch_eventProb_le_two_mul_weightedNewLDTReject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      2 * (2 * (3 * R + R / (1 / 20 : ℝ)) + R +
        (c + 1 : ℝ) *
          (2 * rho *
            (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
            rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
              (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  dsimp
  exact (newLDTTabLDTMismatch_eventProb_le_two_mul_homogeneous hroom hfield basis hr f g).trans
    (mul_le_mul_of_nonneg_left
      (newLDTBaseCorrection_lineComposed_eventProb_le_weightedNewLDTReject
        hc hzeta hroom hfield basis hr f g)
      (by norm_num))

/-- The full-query conclusion of Theorem 4.1.  The first summand is Claim 4.6,
while the second is the TabLDT approximation of the corrected base table,
transported through Observation 3.8. -/
theorem newLDT_full_degreeHadamard_soundness
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M : ℝ :=
      2 * (3 * R + R / (1 / 20 : ℝ)) + R +
        (c + 1 : ℝ) *
          (2 * rho *
            (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
            rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
              (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    4 * M ≤ 1 / 100000 →
      ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ 4 * c * d ∧
        PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun a => MvPolynomial.eval a P) ≤
          4 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ∧
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t r =>
          f p.1 p.2 ≠ degreeHadamardEncode
            (basis.repr (MvPolynomial.eval p.1 P)) p.2) ≤
          R + R / (1 / 20 : ℝ) + 4 * M ∧
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          f p.1 (degreeHadamardQueryLift hr p.2) ≠ degreeHadamardEncode
            (basis.repr (MvPolynomial.eval p.1 P)) (degreeHadamardQueryLift hr p.2)) ≤
          3 * R + R / (1 / 20 : ℝ) + 4 * M := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  dsimp
  intro hsmall
  let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
  let rho : ℝ :=
    ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M : ℝ :=
    2 * (3 * R + R / (1 / 20 : ℝ)) + R +
      (c + 1 : ℝ) *
        (2 * rho *
          (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
          rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
            (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  have hmismatch : Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * M := by
    exact newLDTTabLDTMismatch_eventProb_le_two_mul_weightedNewLDTReject
      hcEven hzeta hroom hfield basis hr f g
  have htabsmall : 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      1 / 100000 := by
    calc
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_left hmismatch (by norm_num)
      _ = 4 * M := by ring
      _ ≤ 1 / 100000 := hsmall
  obtain ⟨P, hPdegree, hPdist⟩ :=
    newLDTBaseCorrection_tabLDT_strong_soundness_four_mul_of_mismatch
      hroom hfield basis f g hc hcm hd htabfield htabsmall
  let corrCoords : (Fin m → F) → Fin t → ZMod 2 :=
    fun a => basis.repr (newLDTBaseCorrection basis f a)
  let polyCoords : (Fin m → F) → Fin t → ZMod 2 :=
    fun a => basis.repr (MvPolynomial.eval a P)
  have hcoords : Probability.eventProb (fun a : Fin m → F => corrCoords a ≠ polyCoords a) =
      PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun a => MvPolynomial.eval a P) := by
    unfold PCP.ALMSS.dist
    congr 1
    funext a
    apply propext
    constructor
    · intro h hvalue
      apply h
      simp [corrCoords, polyCoords, hvalue]
    · intro h hcoord
      apply h
      exact basis.repr.injective (by simpa [corrCoords, polyCoords] using hcoord)
  have htwiceMismatch : 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      4 * M := by
    calc
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_left hmismatch (by norm_num)
      _ = 4 * M := by ring
  refine ⟨P, hPdegree, hPdist, ?_, ?_⟩
  let E0 : (Fin m → F) × DegreeHadamardQuery t r → Prop := fun p =>
    f p.1 p.2 ≠ degreeHadamardEncode (corrCoords p.1) p.2
  let E1 : (Fin m → F) × DegreeHadamardQuery t r → Prop := fun p =>
    degreeHadamardEncode (corrCoords p.1) p.2 ≠
      degreeHadamardEncode (polyCoords p.1) p.2
  have hfirst : Probability.eventProb E0 ≤ R + R / (1 / 20 : ℝ) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    exact newLDTBaseCorrection_disagreement_avg_le_weightedNewLDTReject_add_div
      basis hroom zeta hr f g
  have hsecond : Probability.eventProb E1 ≤
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by
    have hencode := degreeHadamardEncodeFunction_eventProb hr corrCoords polyCoords
    change Probability.eventProb E1 ≤ _
    rw [show Probability.eventProb E1 = (1 / 2 : ℝ) *
        Probability.eventProb (fun a : Fin m → F => corrCoords a ≠ polyCoords a) by
      simpa [E1, degreeHadamardEncodeFunction] using hencode, hcoords]
    calc
      (1 / 2 : ℝ) * PCP.ALMSS.dist (newLDTBaseCorrection basis f)
          (fun a => MvPolynomial.eval a P) ≤
          (1 / 2 : ℝ) * (4 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
        mul_le_mul_of_nonneg_left hPdist (by norm_num)
      _ = 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by ring
  have htriangle : Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t r =>
      f p.1 p.2 ≠ degreeHadamardEncode (polyCoords p.1) p.2) ≤
      Probability.eventProb E0 + Probability.eventProb E1 := by
    have hsubset : ∀ p : (Fin m → F) × DegreeHadamardQuery t r,
        f p.1 p.2 ≠ degreeHadamardEncode (polyCoords p.1) p.2 → E0 p ∨ E1 p := by
      intro p hp
      by_cases hcorr : f p.1 p.2 = degreeHadamardEncode (corrCoords p.1) p.2
      · exact Or.inr (fun hpoly => hp (hcorr.trans hpoly))
      · exact Or.inl hcorr
    calc
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t r =>
          f p.1 p.2 ≠ degreeHadamardEncode (polyCoords p.1) p.2) ≤
          Probability.eventProb (fun p => E0 p ∨ E1 p) := Probability.eventProb_mono hsubset
      _ ≤ Probability.eventProb E0 + Probability.eventProb E1 :=
        PCP.DFKRS.DHK.eventProb_or_le E0 E1
  change Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t r =>
    f p.1 p.2 ≠ degreeHadamardEncode (polyCoords p.1) p.2) ≤ _
  calc
    Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t r =>
        f p.1 p.2 ≠ degreeHadamardEncode (polyCoords p.1) p.2) ≤
        Probability.eventProb E0 + Probability.eventProb E1 := htriangle
    _ ≤ (R + R / (1 / 20 : ℝ)) +
        (2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
      add_le_add hfirst hsecond
    _ ≤ R + R / (1 / 20 : ℝ) + 4 * M := by gcongr
  let degreeOneE0 : (Fin m → F) × DegreeHadamardQuery t 1 → Prop := fun p =>
    f p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2)
  let degreeOneE1 : (Fin m → F) × DegreeHadamardQuery t 1 → Prop := fun p =>
    degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)
  have hdegreeOneFirst : Probability.eventProb degreeOneE0 ≤ 3 * R + R / (1 / 20 : ℝ) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    exact newLDTBaseCorrection_degreeOne_avg_le_three_mul_weightedNewLDTReject_add_div
      basis hroom zeta hr f g
  have hdegreeOneSecond : Probability.eventProb degreeOneE1 ≤
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by
    have hencode := degreeHadamardEncodeFunction_eventProb (t := t) (r := 1)
      (by norm_num) corrCoords polyCoords
    have hE1 : Probability.eventProb degreeOneE1 = Probability.eventProb (fun p :
        (Fin m → F) × DegreeHadamardQuery t 1 =>
        degreeHadamardEncode (corrCoords p.1) p.2 ≠
          degreeHadamardEncode (polyCoords p.1) p.2) := by
      rfl
    change Probability.eventProb degreeOneE1 ≤ _
    rw [hE1, show Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        degreeHadamardEncode (corrCoords p.1) p.2 ≠
          degreeHadamardEncode (polyCoords p.1) p.2) = (1 / 2 : ℝ) *
        Probability.eventProb (fun a : Fin m → F => corrCoords a ≠ polyCoords a) by
      simpa [degreeHadamardEncodeFunction] using hencode, hcoords]
    calc
      (1 / 2 : ℝ) * PCP.ALMSS.dist (newLDTBaseCorrection basis f)
          (fun a => MvPolynomial.eval a P) ≤
          (1 / 2 : ℝ) * (4 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
        mul_le_mul_of_nonneg_left hPdist (by norm_num)
      _ = 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by ring
  have hdegreeOneTriangle : Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
      f p.1 (degreeHadamardQueryLift hr p.2) ≠
        degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
      Probability.eventProb degreeOneE0 + Probability.eventProb degreeOneE1 := by
    have hsubset : ∀ p : (Fin m → F) × DegreeHadamardQuery t 1,
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2) →
          degreeOneE0 p ∨ degreeOneE1 p := by
      intro p hp
      by_cases hcorr : f p.1 (degreeHadamardQueryLift hr p.2) =
          degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2)
      · exact Or.inr (fun hpoly => hp (hcorr.trans hpoly))
      · exact Or.inl hcorr
    calc
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          f p.1 (degreeHadamardQueryLift hr p.2) ≠
            degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
          Probability.eventProb (fun p => degreeOneE0 p ∨ degreeOneE1 p) := Probability.eventProb_mono hsubset
      _ ≤ Probability.eventProb degreeOneE0 + Probability.eventProb degreeOneE1 :=
        PCP.DFKRS.DHK.eventProb_or_le degreeOneE0 degreeOneE1
  change Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
    f p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤ _
  calc
    Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
        Probability.eventProb degreeOneE0 + Probability.eventProb degreeOneE1 := hdegreeOneTriangle
    _ ≤ (3 * R + R / (1 / 20 : ℝ)) +
        (2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
      add_le_add hdegreeOneFirst hdegreeOneSecond
    _ ≤ 3 * R + R / (1 / 20 : ℝ) + 4 * M := by gcongr

/-- The degree-one-query conclusion of Theorem 4.1.  Degree-one queries lift
to the degree-`r` query space without changing their evaluated polynomial. -/
theorem newLDT_degreeOneHadamard_soundness
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
      newLDTTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
    let rho : ℝ :=
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
    let M : ℝ :=
      2 * (3 * R + R / (1 / 20 : ℝ)) + R +
        (c + 1 : ℝ) *
          (2 * rho *
            (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
            rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
              (1 / 100000 : ℝ)) +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    4 * M ≤ 1 / 100000 →
      ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ 4 * c * d ∧
        Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          f p.1 (degreeHadamardQueryLift hr p.2) ≠ degreeHadamardEncode
            (basis.repr (MvPolynomial.eval p.1 P)) (degreeHadamardQueryLift hr p.2)) ≤
          3 * R + R / (1 / 20 : ℝ) + 4 * M := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (NewLDTTestSample (F := F) m m1 c t r) :=
    newLDTTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t r) := degreeHadamardQueryFintype t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  dsimp
  intro hsmall
  let R : ℝ := Probability.eventProb (weightedNewLDTReject (c := c) basis zeta hr f g)
  let rho : ℝ :=
    ((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let M : ℝ :=
    2 * (3 * R + R / (1 / 20 : ℝ)) + R +
      (c + 1 : ℝ) *
        (2 * rho *
          (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) +
          rho * (2 * (R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))))) /
            (1 / 100000 : ℝ)) +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  have hmismatch : Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * M := by
    exact newLDTTabLDTMismatch_eventProb_le_two_mul_weightedNewLDTReject
      hcEven hzeta hroom hfield basis hr f g
  have htabsmall : 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      1 / 100000 := by
    calc
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_left hmismatch (by norm_num)
      _ = 4 * M := by ring
      _ ≤ 1 / 100000 := hsmall
  obtain ⟨P, hPdegree, hPdist⟩ :=
    newLDTBaseCorrection_tabLDT_strong_soundness_four_mul_of_mismatch
      hroom hfield basis f g hc hcm hd htabfield htabsmall
  refine ⟨P, hPdegree, ?_⟩
  let corrCoords : (Fin m → F) → Fin t → ZMod 2 :=
    fun a => basis.repr (newLDTBaseCorrection basis f a)
  let polyCoords : (Fin m → F) → Fin t → ZMod 2 :=
    fun a => basis.repr (MvPolynomial.eval a P)
  let E0 : (Fin m → F) × DegreeHadamardQuery t 1 → Prop := fun p =>
    f p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2)
  let E1 : (Fin m → F) × DegreeHadamardQuery t 1 → Prop := fun p =>
    degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)
  have hfirst : Probability.eventProb E0 ≤ 3 * R + R / (1 / 20 : ℝ) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    exact newLDTBaseCorrection_degreeOne_avg_le_three_mul_weightedNewLDTReject_add_div
      basis hroom zeta hr f g
  have hcoords : Probability.eventProb (fun a : Fin m → F => corrCoords a ≠ polyCoords a) =
      PCP.ALMSS.dist (newLDTBaseCorrection basis f) (fun a => MvPolynomial.eval a P) := by
    unfold PCP.ALMSS.dist
    congr 1
    funext a
    apply propext
    constructor
    · intro h hvalue
      apply h
      simp [corrCoords, polyCoords, hvalue]
    · intro h hcoord
      apply h
      exact basis.repr.injective (by simpa [corrCoords, polyCoords] using hcoord)
  have hsecond : Probability.eventProb E1 ≤
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by
    have hencode := degreeHadamardEncodeFunction_eventProb (t := t) (r := 1)
      (by norm_num) corrCoords polyCoords
    have hE1 : Probability.eventProb E1 = Probability.eventProb (fun p :
        (Fin m → F) × DegreeHadamardQuery t 1 =>
        degreeHadamardEncode (corrCoords p.1) p.2 ≠
          degreeHadamardEncode (polyCoords p.1) p.2) := by
      rfl
    change Probability.eventProb E1 ≤ _
    rw [hE1, show Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        degreeHadamardEncode (corrCoords p.1) p.2 ≠
          degreeHadamardEncode (polyCoords p.1) p.2) = (1 / 2 : ℝ) *
        Probability.eventProb (fun a : Fin m → F => corrCoords a ≠ polyCoords a) by
      simpa [degreeHadamardEncodeFunction] using hencode, hcoords]
    calc
      (1 / 2 : ℝ) * PCP.ALMSS.dist (newLDTBaseCorrection basis f)
          (fun a => MvPolynomial.eval a P) ≤
          (1 / 2 : ℝ) * (4 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
        mul_le_mul_of_nonneg_left hPdist (by norm_num)
      _ = 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) := by ring
  have htriangle : Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
      f p.1 (degreeHadamardQueryLift hr p.2) ≠
        degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
      Probability.eventProb E0 + Probability.eventProb E1 := by
    have hsubset : ∀ p : (Fin m → F) × DegreeHadamardQuery t 1,
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2) → E0 p ∨ E1 p := by
      intro p hp
      by_cases hcorr : f p.1 (degreeHadamardQueryLift hr p.2) =
          degreeHadamardEncode (corrCoords p.1) (degreeHadamardQueryLift hr p.2)
      · exact Or.inr (fun hpoly => hp (hcorr.trans hpoly))
      · exact Or.inl hcorr
    calc
      Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          f p.1 (degreeHadamardQueryLift hr p.2) ≠
            degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
          Probability.eventProb (fun p => E0 p ∨ E1 p) := Probability.eventProb_mono hsubset
      _ ≤ Probability.eventProb E0 + Probability.eventProb E1 :=
        PCP.DFKRS.DHK.eventProb_or_le E0 E1
  change Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
    f p.1 (degreeHadamardQueryLift hr p.2) ≠
      degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤ _
  have htwiceMismatch : 2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤
      4 * M := by
    calc
      2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g) ≤ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_left hmismatch (by norm_num)
      _ = 4 * M := by ring
  calc
    Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
        f p.1 (degreeHadamardQueryLift hr p.2) ≠
          degreeHadamardEncode (polyCoords p.1) (degreeHadamardQueryLift hr p.2)) ≤
        Probability.eventProb E0 + Probability.eventProb E1 := htriangle
    _ ≤ (3 * R + R / (1 / 20 : ℝ)) +
        (2 * Probability.eventProb (newLDTTabLDTMismatch hroom hfield basis f g)) :=
      add_le_add hfirst hsecond
    _ ≤ 3 * R + R / (1 / 20 : ℝ) + 4 * M := by gcongr

end

end
end PCP.ABSSW
