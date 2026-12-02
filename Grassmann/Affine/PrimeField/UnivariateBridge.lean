import Grassmann.Affine.FiniteDifference.Derivative
import Grassmann.Affine.PrimeField.Interpolation
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/-!
# One-variable polynomial representation over prime fields

Over `ZMod p`, `p` prime, a function whose `(d + 1)`st finite differences all vanish is the
evaluation of its Lagrange interpolating polynomial, and that polynomial has degree at most `d`
(`exists_zmod_univariate_polynomial_of_degreeLE`). No hypothesis `d < p` is needed.

Proof of the degree bound: if the interpolating polynomial had degree `m > d`, its `m`th forward
difference with step `1` would be the constant `leadingCoeff * m!`. This constant is nonzero
because the interpolating polynomial has degree `m < p`, so `m!` is nonzero in `ZMod p`; but it
vanishes by the finite-difference hypothesis.
-/

namespace Grassmann.Affine

open scoped BigOperators
open fwdDiff

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

theorem totalDegree_toMvPolynomial_le_natDegree
    {R σ : Type*} [CommSemiring R] [Nontrivial R]
    (i : σ) (P : Polynomial R) :
    (Polynomial.toMvPolynomial i P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (by simpa using hk))

theorem fwdDiff_iter_neg [AddCommMonoid V] [AddCommGroup K]
    (f : V → K) (h : V) (r : ℕ) :
    (fwdDiff h)^[r] (fun x : V => -f x) =
      fun x : V => -((fwdDiff h)^[r] f x) := by
  induction r generalizing f with
  | zero =>
      rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply]
      have hdiff :
          fwdDiff h (fun x : V => -f x) =
            fun x : V => -(fwdDiff h f x) := by
        funext x
        simp [fwdDiff]
        abel
      rw [hdiff, ih (fwdDiff h f)]
      funext x
      rw [Function.iterate_succ_apply]

theorem fwdDiff_iter_sub [AddCommMonoid V] [AddCommGroup K]
    (f g : V → K) (h : V) (r : ℕ) :
    (fwdDiff h)^[r] (fun x : V => f x - g x) =
      fun x : V => (fwdDiff h)^[r] f x - (fwdDiff h)^[r] g x := by
  have hsub :
      (fun x : V => f x - g x) = f + fun x : V => -g x := by
    funext x
    simp [sub_eq_add_neg]
  rw [hsub, fwdDiff_iter_add, fwdDiff_iter_neg]
  funext x
  simp [Pi.add_apply, sub_eq_add_neg]

/--
For a repeated constant direction, the alternating cube sum is the iterated
forward difference in that direction.
-/
theorem alternatingCubeSum_const_dirs_eq_fwdDiff_iter
    [AddCommMonoid V] [Ring K]
    (f : V → K) (h x : V) (r : ℕ) :
    alternatingCubeSum f x (fun _ : Fin r => h) = (fwdDiff h)^[r] f x := by
  induction r generalizing f x with
  | zero =>
      unfold alternatingCubeSum cubePoint falseCount
      simp
  | succ r ih =>
      have hdirs :
          (fun _ : Fin (r + 1) => h) =
            Fin.snoc (α := fun _ => V) (fun _ : Fin r => h) h := by
        funext i
        by_cases hi : i = Fin.last r
        · subst hi
          simp
        · rcases Fin.exists_castSucc_eq.mpr hi with ⟨j, rfl⟩
          simp
      rw [hdirs, alternatingCubeSum_snoc_eq_additiveDerivative]
      rw [ih (additiveDerivative f h)]
      calc
        (fwdDiff h)^[r] (additiveDerivative f h) x =
            (fwdDiff h)^[r] (fun y : V => f (y + h) - f y) x := rfl
        _ =
            (fwdDiff h)^[r] (fun y : V => f (y + h)) x -
              (fwdDiff h)^[r] f x := by
            rw [fwdDiff_iter_sub]
        _ =
            (fwdDiff h)^[r] f (x + h) - (fwdDiff h)^[r] f x := by
            rw [fwdDiff_iter_comp_add]
        _ = (fwdDiff h)^[r + 1] f x := by
            rw [Function.iterate_succ_apply]
            change
              (fwdDiff h)^[r] f (x + h) - (fwdDiff h)^[r] f x =
                (fwdDiff h)^[r] (fun y : V => f (y + h) - f y) x
            rw [fwdDiff_iter_sub]
            change
              (fwdDiff h)^[r] f (x + h) - (fwdDiff h)^[r] f x =
                (fwdDiff h)^[r] (fun y : V => f (y + h)) x -
                  (fwdDiff h)^[r] f x
            rw [fwdDiff_iter_comp_add]

/-- The Lagrange interpolating polynomial of a function `ZMod p → ZMod p`, with all of `ZMod p`
as nodes. -/
def zmodLagrangeInterpolate (p : ℕ) [Fact p.Prime]
    (f : ZMod p → ZMod p) : Polynomial (ZMod p) :=
  Lagrange.interpolate (Finset.univ : Finset (ZMod p)) id f

theorem zmodLagrangeInterpolate_eval (p : ℕ) [Fact p.Prime]
    (f : ZMod p → ZMod p) (x : ZMod p) :
    Polynomial.eval x (zmodLagrangeInterpolate p f) = f x := by
  classical
  unfold zmodLagrangeInterpolate
  exact Lagrange.eval_interpolate_at_node (v := id) (r := f)
    (by
      intro a _ha b _hb hab
      exact hab)
    (Finset.mem_univ x)

theorem zmodLagrangeInterpolate_natDegree_lt
    {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (hP : zmodLagrangeInterpolate p f ≠ 0) :
    (zmodLagrangeInterpolate p f).natDegree < p := by
  classical
  have hdeg :
      (zmodLagrangeInterpolate p f).degree < (p : WithBot ℕ) := by
    unfold zmodLagrangeInterpolate
    simpa [ZMod.card] using
      (Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (ZMod p)))
        (v := id) (r := f)
        (by
          intro a _ha b _hb hab
          exact hab))
  exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg

theorem zmod_natCast_factorial_ne_zero
    {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    (m.factorial : ZMod p) ≠ 0 := by
  intro hzero
  rw [ZMod.natCast_eq_zero_iff] at hzero
  let hdiv := hzero
  exact (not_le_of_gt hm) ((Fact.out : Nat.Prime p).dvd_factorial.mp hdiv)

/--
The Lagrange interpolating polynomial of a function `ZMod p → ZMod p` of finite-difference degree
`≤ d` has degree `≤ d`. Since the interpolating polynomial has degree `< p`, no hypothesis
`d < p` is needed.
-/
theorem zmodLagrangeInterpolate_natDegree_le_of_degreeLE
    {p d : ℕ} [Fact p.Prime]
    {f : ZMod p → ZMod p} (hdeg : DegreeLE d f) :
    (zmodLagrangeInterpolate p f).natDegree ≤ d := by
  classical
  let P : Polynomial (ZMod p) := zmodLagrangeInterpolate p f
  by_cases hPzero : P = 0
  · simp [P, hPzero]
  by_contra hnot
  have hdm : d < P.natDegree := Nat.lt_of_not_ge hnot
  have hm_lt_p : P.natDegree < p :=
    zmodLagrangeInterpolate_natDegree_lt (p := p) f hPzero
  have hzero_succ : (fwdDiff (1 : ZMod p))^[d + 1] f = 0 := by
    funext x
    have hcube := hdeg x (fun _ : Fin (d + 1) => (1 : ZMod p))
    rwa [alternatingCubeSum_const_dirs_eq_fwdDiff_iter] at hcube
  have hzero_ge :
      ∀ t : ℕ, (fwdDiff (1 : ZMod p))^[d + 1 + t] f = 0 := by
    intro t
    induction t with
    | zero =>
        simpa using hzero_succ
    | succ t ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply']
        rw [ih]
        ext x
        simp [fwdDiff]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hdm)
  have hzero_m : (fwdDiff (1 : ZMod p))^[P.natDegree] f = 0 := by
    rw [ht]
    exact hzero_ge t
  have hPeval : P.eval = f := by
    funext x
    exact zmodLagrangeInterpolate_eval p f x
  have hzero_poly : (fwdDiff (1 : ZMod p))^[P.natDegree] P.eval = 0 := by
    rw [hPeval]
    exact hzero_m
  have hconst_zero :
      P.leadingCoeff • (P.natDegree.factorial : ZMod p → ZMod p) = 0 := by
    rw [← Polynomial.fwdDiff_iter_degree_eq_factorial P]
    exact hzero_poly
  have hlead := congrFun hconst_zero 0
  have hlead_zero : P.leadingCoeff * (P.natDegree.factorial : ZMod p) = 0 := by
    simpa [Pi.smul_apply] using hlead
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hPzero
  have hfact_ne : (P.natDegree.factorial : ZMod p) ≠ 0 :=
    zmod_natCast_factorial_ne_zero (p := p) hm_lt_p
  exact mul_ne_zero hlead_ne hfact_ne hlead_zero

/--
Univariate representation over a prime field: every function `ZMod p → ZMod p` of
finite-difference degree `≤ d` is the evaluation of a polynomial of degree `≤ d`.
-/
theorem exists_zmod_univariate_polynomial_of_degreeLE
    {p d : ℕ} [Fact p.Prime]
    (f : ZMod p → ZMod p) (hdeg : DegreeLE d f) :
    ∃ P : Polynomial (ZMod p),
      P.natDegree ≤ d ∧ ∀ x : ZMod p, f x = Polynomial.eval x P := by
  refine ⟨zmodLagrangeInterpolate p f, ?_, ?_⟩
  · exact zmodLagrangeInterpolate_natDegree_le_of_degreeLE (p := p) hdeg
  · intro x
    rw [zmodLagrangeInterpolate_eval]

end FiniteDifference

end

end Grassmann.Affine
