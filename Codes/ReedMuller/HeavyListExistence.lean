import Mathlib.Data.Set.Finite.Basic
import Codes.ReedMuller.LowDegreeAgreement
import Codes.ReedMuller.Uniqueness

/-!
# Existence of the finite Reed–Muller heavy list

The list-decoding step of the low-degree test of Moshkovitz–Raz (MR), *Sub-constant error low
degree test of almost-linear size*, Theorem 21, uses the finite list of global polynomials of total
degree at most `d` that agree noticeably with the received word. The counting bounds in
`Codes.ReedMuller.PlotkinListBound` apply to any complete finite list of this kind; this file
constructs it, `lowDegreeHeavyListOfDegreeLtCard`, under the condition `d / |K| < 1`.

Finiteness needs this condition: over a finite field there are infinitely many
multivariate polynomials (as formal expressions) with the same evaluation function.
Schwartz–Zippel makes evaluation injective on polynomials of total degree at most `d`
when `d < |K|`, so the heavy set embeds into the finite function space `(K^n → K)`.
-/

namespace Codes
namespace ReedMuller
open Probability

open Set

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {n d : ℕ}

/-- The evaluation function `x ↦ P(x)` of a multivariate polynomial on `K^n`. -/
def lowDegreeEvalFunction (P : MvPolynomial (Fin n) K) : (Fin n → K) → K :=
  fun x => MvPolynomial.eval x P

private theorem eventProb_true_of_nonempty {Ω : Type*} [Fintype Ω] (hΩ : Nonempty Ω) :
    eventProb (fun _ : Ω => True) = 1 := by
  classical
  let : Nonempty Ω := hΩ
  unfold eventProb Probability.avg
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/--
Schwartz–Zippel injectivity for evaluation functions: if `d / |K| < 1`, two polynomials of total
degree at most `d` with identical evaluation functions on `K^n` are equal.
-/
theorem lowDegree_eq_of_evalFunction_eq
    {P Q : MvPolynomial (Fin n) K}
    (hdegree_lt_one : (d : ℝ) / (Fintype.card K : ℝ) < 1)
    (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d)
    (heval : lowDegreeEvalFunction (K := K) P = lowDegreeEvalFunction Q) :
    P = Q := by
  refine lowDegree_eq_of_agreement_eventProb_gt
    (K := K) (n := n) (d := d) hPdeg hQdeg ?_
  have hevent :
      (fun x : Fin n → K => MvPolynomial.eval x P = MvPolynomial.eval x Q) =
        fun _x : Fin n → K => True := by
    funext x
    apply propext
    constructor
    · intro _h
      trivial
    · intro _h
      exact congrFun heval x
  rw [hevent]
  rw [eventProb_true_of_nonempty (Ω := Fin n → K) ⟨fun _ => 0⟩]
  exact hdegree_lt_one

/--
The set of global polynomials of total degree at most `d` that agree with `B` on at least a `τ`
fraction of points. This is the heavy list in the proof of MR Theorem 21.
-/
def lowDegreeHeavyCandidateSet
    (B : (Fin n → K) → K) (d : ℕ) (τ : ℝ) :
    Set (MvPolynomial (Fin n) K) :=
  {P | P.totalDegree ≤ d ∧ τ ≤ lowDegreeAgreementProb B P}

/--
The heavy candidate set is finite whenever `d / |K| < 1`, since then evaluation is injective on
polynomials of total degree at most `d`.
-/
theorem lowDegreeHeavyCandidateSet_finite
    (B : (Fin n → K) → K) (τ : ℝ)
    (hdegree_lt_one : (d : ℝ) / (Fintype.card K : ℝ) < 1) :
    (lowDegreeHeavyCandidateSet (K := K) (n := n) B d τ).Finite := by
  classical
  let evalFn : MvPolynomial (Fin n) K → (Fin n → K) → K :=
    lowDegreeEvalFunction (K := K)
  have hinj :
      (lowDegreeHeavyCandidateSet (K := K) (n := n) B d τ).InjOn evalFn := by
    intro P hP Q hQ heq
    exact lowDegree_eq_of_evalFunction_eq
      (K := K) (n := n) (d := d) hdegree_lt_one hP.1 hQ.1 heq
  exact Finite.Set.finite_of_finite_image
    (lowDegreeHeavyCandidateSet (K := K) (n := n) B d τ) hinj

/--
The complete finite heavy Reed–Muller list at threshold `τ`: the `LowDegreeHeavyList` whose
candidates are exactly the polynomials of total degree at most `d` agreeing with `B` on at least a
`τ` fraction of points.

When `d / |K| < 1` this list is determined by the received word, so the MR argument needs no
separate hypothesis supplying a finite heavy list.
-/
def lowDegreeHeavyListOfDegreeLtCard
    (B : (Fin n → K) → K) (τ : ℝ)
    (hdegree_lt_one : (d : ℝ) / (Fintype.card K : ℝ) < 1) :
    LowDegreeHeavyList (K := K) (n := n) B d τ where
  candidates :=
    (lowDegreeHeavyCandidateSet_finite
      (K := K) (n := n) (d := d) B τ hdegree_lt_one).toFinset
  degree_mem := by
    intro P hP
    exact
      ((lowDegreeHeavyCandidateSet_finite
        (K := K) (n := n) (d := d) B τ hdegree_lt_one).mem_toFinset.mp hP).1
  heavy_mem := by
    intro P hP
    exact
      ((lowDegreeHeavyCandidateSet_finite
        (K := K) (n := n) (d := d) B τ hdegree_lt_one).mem_toFinset.mp hP).2
  complete := by
    intro P hPdeg hPheavy
    exact
      (lowDegreeHeavyCandidateSet_finite
        (K := K) (n := n) (d := d) B τ hdegree_lt_one).mem_toFinset.mpr
        ⟨hPdeg, hPheavy⟩

end

end ReedMuller
end Codes
