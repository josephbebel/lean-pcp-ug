import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The `QS_p` quadratic-solvability problem (Håstad–Phillips–Safra)

This file gives the basic definitions for the `QS_p` problem from

> J. Håstad, S. Phillips, S. Safra,
> *A well-characterized approximation problem*,
> Information Processing Letters.

Following §2 of the paper: fix a prime `p`.  An instance of `QS_p` is a finite
set of polynomial equations `P_i(x) = 0` of degree at most `2` in `n` unknowns
over the field `GF[p] = ZMod p`, subject to two structural restrictions:

* **no square monomials** — no polynomial contains a monomial `x_i^2`
  (equivalently: every variable occurs with degree `≤ 1` in the polynomial,
  i.e. `MvPolynomial.degreeOf i P ≤ 1`); and
* **nonconstant** — no polynomial is a constant (here encoded as
  `1 ≤ P.totalDegree`, which forces `P` to have a monomial involving some
  variable, hence `P` is not a constant).

The task is to find an assignment `a : Fin n → ZMod p` satisfying as many of the
equations as possible.

This file contains the types `QuadEq` and `QSystem`, the satisfaction predicates, and elementary
lemmas about the satisfied fraction `QSystem.satFrac`. The hardness results of §4 are in
`PCP.HPS.GapAmplification` and `PCP.HPS.EncodedReduction`; the approximation algorithm of
Theorem 3.1 is not formalized.
-/

namespace PCP.HPS

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- A single `QS_p` equation: a degree-`≤ 2` polynomial in `n` variables over
`ZMod p` with no square monomials and which is nonconstant.

* `deg_le` records `totalDegree ≤ 2`;
* `noSquares` records that every variable occurs with degree `≤ 1`
  (this rules out monomials `x_i^2`, exactly the paper's restriction);
* `nonconstant` records `1 ≤ totalDegree`, which forbids constant polynomials.

The equation itself is `poly = 0`. -/
structure QuadEq (p n : ℕ) where
  /-- The left-hand side polynomial; the equation is `poly = 0`. -/
  poly : MvPolynomial (Fin n) (ZMod p)
  /-- Degree at most two. -/
  deg_le : poly.totalDegree ≤ 2
  /-- No square monomials: every variable occurs to degree at most one. -/
  noSquares : ∀ i : Fin n, poly.degreeOf i ≤ 1
  /-- Nonconstant: the total degree is at least one. -/
  nonconstant : 1 ≤ poly.totalDegree

namespace QuadEq

variable {p n : ℕ}

/-- A `QuadEq` is not equal to any constant polynomial `C c`. -/
theorem ne_const (eq : QuadEq p n) (c : ZMod p) : eq.poly ≠ MvPolynomial.C c := by
  intro h
  have hzero : eq.poly.totalDegree = 0 := by
    rw [h]; exact MvPolynomial.totalDegree_C c
  have := eq.nonconstant
  omega

/-- An assignment `a` satisfies the equation when the polynomial evaluates to `0`. -/
def sat (eq : QuadEq p n) (a : Fin n → ZMod p) : Prop :=
  MvPolynomial.eval a eq.poly = 0

instance (eq : QuadEq p n) (a : Fin n → ZMod p) : Decidable (eq.sat a) := by
  unfold sat; infer_instance

end QuadEq

/-- A `QS_p` system: `s` equations in `n` variables over `ZMod p`.

We wrap the indexed family in a structure so that dot notation resolves to the
`QSystem` namespace (a bare function type would route dot notation through the
`Pi` head instead). -/
structure QSystem (p n s : ℕ) where
  /-- The `s` equations, indexed by `Fin s`. -/
  eqs : Fin s → QuadEq p n

namespace QSystem

variable {p n s : ℕ}

/-- An assignment fully satisfies a system when it satisfies every equation. -/
def fullySat (sys : QSystem p n s) (a : Fin n → ZMod p) : Prop :=
  ∀ i, (sys.eqs i).sat a

instance (sys : QSystem p n s) (a : Fin n → ZMod p) : Decidable (QSystem.fullySat sys a) := by
  unfold fullySat; infer_instance

/-- The fraction of equations of `sys` satisfied by the assignment `a`. -/
def satFrac (sys : QSystem p n s) (a : Fin n → ZMod p) : ℝ :=
  (Finset.univ.filter (fun i => (sys.eqs i).sat a)).card / (s : ℝ)

/-- The number of satisfied equations is at most `s`. -/
theorem card_filter_sat_le (sys : QSystem p n s) (a : Fin n → ZMod p) :
    (Finset.univ.filter (fun i => (sys.eqs i).sat a)).card ≤ s := by
  calc (Finset.univ.filter (fun i => (sys.eqs i).sat a)).card
      ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
    _ = s := by simp

/-- `satFrac` is nonnegative. -/
theorem satFrac_nonneg (sys : QSystem p n s) (a : Fin n → ZMod p) :
    0 ≤ QSystem.satFrac sys a := by
  unfold satFrac
  positivity

/-- `satFrac` is at most one. -/
theorem satFrac_le_one (sys : QSystem p n s) (a : Fin n → ZMod p) :
    QSystem.satFrac sys a ≤ 1 := by
  unfold satFrac
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp
  · rw [div_le_one (by exact_mod_cast hs)]
    exact_mod_cast QSystem.card_filter_sat_le sys a

/-- `satFrac` lies in the unit interval. -/
theorem satFrac_mem_Icc (sys : QSystem p n s) (a : Fin n → ZMod p) :
    QSystem.satFrac sys a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨QSystem.satFrac_nonneg sys a, QSystem.satFrac_le_one sys a⟩

/-- When there is at least one equation, the satisfied fraction equals `1`
if and only if the assignment fully satisfies the system. -/
theorem satFrac_eq_one_iff_fullySat (sys : QSystem p n s) (a : Fin n → ZMod p)
    (hs : 0 < s) : QSystem.satFrac sys a = 1 ↔ QSystem.fullySat sys a := by
  unfold satFrac fullySat
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [div_eq_one_iff_eq hsR]
  constructor
  · intro h
    -- the filtered set has full cardinality, hence is everything
    have hcard : (Finset.univ.filter (fun i => (sys.eqs i).sat a)).card
        = (Finset.univ : Finset (Fin s)).card := by
      have : (Finset.univ.filter (fun i => (sys.eqs i).sat a)).card = s := by
        exact_mod_cast h
      simp [this]
    have hsub : Finset.univ.filter (fun i => (sys.eqs i).sat a) = (Finset.univ : Finset (Fin s)) :=
      Finset.eq_univ_of_card _ hcard
    intro i
    have : i ∈ Finset.univ.filter (fun i => (sys.eqs i).sat a) := by
      rw [hsub]; exact Finset.mem_univ i
    simpa using (Finset.mem_filter.mp this).2
  · intro h
    have hsub : Finset.univ.filter (fun i => (sys.eqs i).sat a) = (Finset.univ : Finset (Fin s)) := by
      apply Finset.filter_true_of_mem
      intro i _
      exact h i
    rw [hsub]
    simp

end QSystem

end

end PCP.HPS
