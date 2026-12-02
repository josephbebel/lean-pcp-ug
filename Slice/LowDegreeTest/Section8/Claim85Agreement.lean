import Slice.LowDegreeTest.Polynomial
import Probability.Events.ProductConditioning
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Claim 8.5 of TR26-152: agreement of the coefficient polynomials

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). Equation (37) writes a polynomial on `S ∪ D` as a sum over monomials `C ⊆ S`
with coefficients that are polynomials in the variables of `D` (`claim85_nestedEval`). If two
such expressions have the same coefficient functions, they agree everywhere; hence the
probability over random `S` that the restricted global polynomial differs from the local one is
at most the probability that their coefficient functions differ
(`claim85_restriction_eventProb_le`).
-/

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

/-- The polynomial of equation (37) of TR26-152, evaluated at `x`: the sum over `C ∈ outer` of
`∏_{i ∈ C} x_i` times the value at `x|_D` of the coefficient polynomial `coeff C` in the
variables of `D`. -/
def claim85_nestedEval
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D : Finset α) (outer : Finset (Finset α))
    (coeff : Finset α → GroupPolynomial D G)
    (x : α → Bool) : G :=
  ∑ C ∈ outer, if ∀ i ∈ C, x i = true then
    GroupPolynomial.eval (coeff C) (fun y v => y v) (fun v : D => x v.1)
  else 0

/-- For every `C ⊆ S` with `|C| ≤ d`, the coefficient polynomials `M C` and `L C` in the `D`
variables have the same values on every input. This is the statement `L_S|_S = M|_S` of
Claim 8.5, compared coefficient by coefficient. -/
def claim85_localAgreement
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D S : Finset α) (d : ℕ)
    (M L : Finset α → GroupPolynomial D G) : Prop :=
  ∀ C ∈ S.powerset.filter (fun C => C.card ≤ d), ∀ y : D → Bool,
    GroupPolynomial.eval (M C) (fun z v => z v) y =
      GroupPolynomial.eval (L C) (fun z v => z v) y

/-- The expressions `claim85_nestedEval` built from `M` and from `L`, with monomials the subsets
of `S` of size at most `d`, agree at every point. -/
def claim85_restrictionAgreement
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D S : Finset α) (d : ℕ)
    (M L : Finset α → GroupPolynomial D G) : Prop :=
  ∀ x : α → Bool,
    claim85_nestedEval D
        (S.powerset.filter (fun C => C.card ≤ d)) M x =
      claim85_nestedEval D
        (S.powerset.filter (fun C => C.card ≤ d)) L x

lemma claim85_nestedEval_eq_of_coeff_eval_eq
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D : Finset α) (outer : Finset (Finset α))
    (M L : Finset α → GroupPolynomial D G)
    (hcoeff : ∀ C ∈ outer, ∀ y : D → Bool,
      GroupPolynomial.eval (M C) (fun z v => z v) y =
        GroupPolynomial.eval (L C) (fun z v => z v) y) :
    ∀ x : α → Bool,
      claim85_nestedEval D outer M x =
        claim85_nestedEval D outer L x := by
  intro x
  unfold claim85_nestedEval
  apply Finset.sum_congr rfl
  intro C hC
  by_cases hC' : ∀ i ∈ C, x i = true
  · have h := hcoeff C hC (fun v : D => x v.1)
    rw [ite_eq_left hC', ite_eq_left hC']
    exact h
  · rw [ite_eq_right hC', ite_eq_right hC']

/-- Agreement of the coefficient functions (`claim85_localAgreement`) implies agreement of the
two polynomial expressions (`claim85_restrictionAgreement`). -/
lemma claim85_restrictionAgreement_of_localAgreement
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D S : Finset α) (d : ℕ)
    (M L : Finset α → GroupPolynomial D G)
    (hlocal : claim85_localAgreement D S d M L) :
    claim85_restrictionAgreement D S d M L := by
  intro x
  exact claim85_nestedEval_eq_of_coeff_eval_eq D
    (S.powerset.filter (fun C => C.card ≤ d)) M L hlocal x

/-- Over a uniformly random `ell`-subset `S` of `B`, the probability that the two polynomial
expressions disagree is at most any bound `ε` on the probability that their coefficient
functions disagree. This is the last step of Claim 8.5. -/
lemma claim85_restriction_eventProb_le
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (B D : Finset α) (ell d : ℕ)
    (M : Finset α → GroupPolynomial D G)
    (L : B.powersetCard ell → Finset α → GroupPolynomial D G)
    (ε : ℝ)
    (hbound :
      Probability.eventProb (fun S : B.powersetCard ell =>
        ¬ claim85_localAgreement D S.1 d M (L S)) ≤ ε) :
    Probability.eventProb (fun S : B.powersetCard ell =>
      ¬ claim85_restrictionAgreement D S.1 d M (L S)) ≤ ε := by
  refine (Probability.eventProb_mono ?_).trans hbound
  intro S hS
  by_contra hlocal
  exact hS (claim85_restrictionAgreement_of_localAgreement
    D S.1 d M (L S) hlocal)

end
end Slice.LowDegreeTest
