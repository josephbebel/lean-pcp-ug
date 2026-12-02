import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange

/-!
# Multivariate interpolation on finite fields

Multivariate Lagrange interpolation over a finite field `K`: the tensor-product Lagrange basis
on the grid `Kⁿ`, the interpolating polynomial `mvInterpolate f` of any function `f : Kⁿ → K`
(so every such function is a polynomial function), and uniqueness: a polynomial whose degree in
each variable is below `|K|` and which vanishes on all of `Kⁿ` is zero. The total-degree bound
for functions of finite-difference degree `≤ d` over `ZMod p` with `d < p` is
`FiniteDifference.exists_zmod_mvPolynomial_of_degreeLE`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {n : ℕ}

/-- The one-variable Lagrange basis polynomial on all of `K` at the node `a`: it is `1` at `a`
and `0` at every other element of `K`. -/
def lagrangeCoordBasis (a : K) : Polynomial K :=
  Lagrange.basis (Finset.univ : Finset K) id a

/-- The tensor-product Lagrange basis polynomial at the grid point `a ∈ Kⁿ`: it evaluates to `1`
at `a` and to `0` elsewhere on `Kⁿ` (`eval_mvLagrangeBasis`). -/
def mvLagrangeBasis (a : Fin n → K) : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, (lagrangeCoordBasis (K := K) (a i)).toMvPolynomial i

theorem eval_lagrangeCoordBasis_self (a : K) :
    Polynomial.eval a (lagrangeCoordBasis (K := K) a) = 1 := by
  classical
  exact Lagrange.eval_basis_self (v := id) (s := (Finset.univ : Finset K))
    (by
      intro x _hx y _hy hxy
      exact hxy)
    (Finset.mem_univ a)

theorem eval_lagrangeCoordBasis_of_ne {a b : K} (h : a ≠ b) :
    Polynomial.eval b (lagrangeCoordBasis (K := K) a) = 0 := by
  classical
  exact Lagrange.eval_basis_of_ne (v := id) (s := (Finset.univ : Finset K))
    h (Finset.mem_univ b)

theorem eval_mvLagrangeBasis (a x : Fin n → K) :
    MvPolynomial.eval x (mvLagrangeBasis (K := K) a) = if x = a then 1 else 0 := by
  classical
  by_cases hxa : x = a
  · subst hxa
    unfold mvLagrangeBasis
    rw [MvPolynomial.eval_prod]
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _hi
    rw [MvPolynomial.eval_toMvPolynomial]
    exact eval_lagrangeCoordBasis_self (K := K) (x i)
  · have hcoord : ∃ i : Fin n, x i ≠ a i := by
      by_contra hnone
      apply hxa
      funext i
      exact of_not_not (fun hneq => hnone ⟨i, hneq⟩)
    rcases hcoord with ⟨i, hi⟩
    have hfactor :
        MvPolynomial.eval x
            ((lagrangeCoordBasis (K := K) (a i)).toMvPolynomial i :
              MvPolynomial (Fin n) K) = 0 := by
      rw [MvPolynomial.eval_toMvPolynomial]
      exact eval_lagrangeCoordBasis_of_ne (K := K) hi.symm
    rw [ite_eq_right hxa]
    unfold mvLagrangeBasis
    rw [MvPolynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hfactor

/-- The multivariate Lagrange interpolating polynomial `∑ₐ f a · L_a` of a function on `Kⁿ`. -/
def mvInterpolate (f : (Fin n → K) → K) : MvPolynomial (Fin n) K :=
  ∑ a : Fin n → K, MvPolynomial.C (f a) * mvLagrangeBasis (K := K) a

theorem eval_mvInterpolate (f : (Fin n → K) → K) (x : Fin n → K) :
    MvPolynomial.eval x (mvInterpolate (K := K) f) = f x := by
  classical
  unfold mvInterpolate
  rw [map_sum]
  trans ∑ a : Fin n → K, if a = x then f x else 0
  · apply Finset.sum_congr rfl
    intro a _ha
    rw [map_mul, MvPolynomial.eval_C, eval_mvLagrangeBasis]
    by_cases hax : a = x
    · subst hax
      simp
    · rw [ite_eq_right hax, ite_eq_right]
      · simp
      · exact fun hxa => hax hxa.symm
  · simp

/--
Every function on the finite grid `Kⁿ` is the evaluation of some multivariate polynomial (its
Lagrange interpolant). No degree bound is claimed here.
-/
theorem exists_polynomial_representing_finite_grid_function
    (f : (Fin n → K) → K) :
    ∃ P : MvPolynomial (Fin n) K,
      ∀ x : Fin n → K, f x = MvPolynomial.eval x P := by
  refine ⟨mvInterpolate (K := K) f, ?_⟩
  intro x
  rw [eval_mvInterpolate]

/-- A polynomial is reduced on `Kⁿ` if its degree in each variable is less than `|K|`. -/
def ReducedOnFiniteGrid (P : MvPolynomial (Fin n) K) : Prop :=
  ∀ i : Fin n, P.degreeOf i < Fintype.card K

omit [DecidableEq K] in
/--
Uniqueness of reduced representatives on a finite grid: a reduced
multivariate polynomial over a finite field that vanishes at every grid point
is the zero polynomial.
-/
theorem eq_zero_of_reduced_eval_eq_zero
    {P : MvPolynomial (Fin n) K}
    (hred : ReducedOnFiniteGrid (K := K) P)
    (heval : ∀ x : Fin n → K, MvPolynomial.eval x P = 0) :
    P = 0 := by
  classical
  induction n with
  | zero =>
      apply (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).injective
      have h := heval (fun i : Fin 0 => Fin.elim0 i)
      have hrepr :
          P = MvPolynomial.C ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)) P) := by
        symm
        rw [← MvPolynomial.isEmptyAlgEquiv_symm_apply]
        exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply P
      have heval_eq :
          MvPolynomial.eval (fun i : Fin 0 => Fin.elim0 i) P =
            (MvPolynomial.isEmptyAlgEquiv K (Fin 0)) P := by
        rw [hrepr]
        simp
      simp only [map_zero]
      rw [← heval_eq]
      exact h
  | succ n ih =>
      let Q : Polynomial (MvPolynomial (Fin n) K) :=
        MvPolynomial.finSuccEquiv K n P
      have hcoeff_zero :
          ∀ k : ℕ, Q.coeff k = 0 := by
        intro k
        apply ih
        · intro j
          exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P j k).trans_lt
            (hred j.succ)
        · intro y
          have hpoly_zero :
              Polynomial.map (MvPolynomial.eval y) Q = 0 := by
            apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
              (p := Polynomial.map (MvPolynomial.eval y) Q)
              (f := id)
              (hf := Function.injective_id)
            · intro a
              have hP := heval (Fin.cons a y)
              simpa [Q, MvPolynomial.eval_eq_eval_mv_eval'] using hP
            · exact (Polynomial.natDegree_map_le.trans_lt
                ((MvPolynomial.natDegree_finSuccEquiv P).trans_lt (hred 0)))
          have hcoeff := congrArg (fun R : Polynomial K => R.coeff k) hpoly_zero
          simpa [Q, Polynomial.coeff_map] using hcoeff
      apply (MvPolynomial.finSuccEquiv K n).injective
      apply Polynomial.ext
      intro k
      exact hcoeff_zero k

end FiniteDifference

end

end Grassmann.Affine
