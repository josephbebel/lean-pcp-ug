import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import PCP.Polynomial.SchwartzZippel
import PCP.Polynomial.SubspaceSchwartzZippel

/-!
# Affine substitution preserves the total-degree bound

The Schwartz–Zippel (SZ) step of §8.2 of Moshkovitz–Raz, *Sub-Constant Error Low Degree Test of
Almost Linear Size*, bounds the agreement of two oracle polynomials at a point `x` uniform
within a codimension-2 affine flat `a = s₁ ∩ s₂`.
Parameterizing the flat by an affine map `Fʳ → Fᵐ`, the restriction of a
degree-`≤ d` polynomial to the flat is the substitution `aeval σ P` with each
`σ i` of total degree `≤ 1` (an affine coordinate function), and the needed fact
is that this substitution keeps the total degree `≤ d`.

This file proves that algebraic fact, `aeval_totalDegree_le`, and the resulting
flat-uniform Schwartz–Zippel corollary `agreement_eventProb_le_of_ne_affine`:
two degree-`≤ d` polynomials that differ after the affine substitution agree on at
most a `d/|F|` fraction of the parameter cube.  Together with a parameterization of
the flat, this gives the §8.2 term `Pr[¬C ∧ X] ≤ d/|F|`.

The degree bound is the monomial-sum estimate: `aeval σ (monomial m c)` has total
degree `≤ Σ mᵢ · deg(σ i) ≤ Σ mᵢ = deg(monomial m) ≤ deg P`.
-/

namespace PCP
section

open MvPolynomial

open scoped BigOperators
open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- **Affine substitution preserves the total-degree bound.**  If every
substituted polynomial `σ i` has total degree `≤ 1` (an affine coordinate
function), then `aeval σ P` has total degree `≤ P.totalDegree`. -/
theorem aeval_totalDegree_le {r m : ℕ} (σ : Fin m → MvPolynomial (Fin r) F)
    (hσ : ∀ i, (σ i).totalDegree ≤ 1) (P : MvPolynomial (Fin m) F) :
    (MvPolynomial.aeval σ P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m' hm'
  have hterm :
      ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m') *
          ∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree ≤
        ∑ i ∈ m'.support, m' i := by
    calc
      ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m') *
          ∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree
          ≤ ((algebraMap F (MvPolynomial (Fin r) F)) (P.coeff m')).totalDegree +
              (∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree := totalDegree_mul _ _
      _ = (∏ i ∈ m'.support, (σ i) ^ (m' i)).totalDegree := by
            rw [MvPolynomial.algebraMap_eq, totalDegree_C]; omega
      _ ≤ ∑ i ∈ m'.support, ((σ i) ^ (m' i)).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m'.support, m' i := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            calc ((σ i) ^ (m' i)).totalDegree ≤ (m' i) * (σ i).totalDegree :=
                  totalDegree_pow _ _
              _ ≤ (m' i) * 1 := Nat.mul_le_mul (le_refl _) (hσ i)
              _ = m' i := mul_one _
  refine hterm.trans ?_
  have := MvPolynomial.le_totalDegree (p := P) hm'
  simpa [Finsupp.sum] using this

/-- **Flat-uniform Schwartz–Zippel (substitution form).**  Two degree-`≤ d`
polynomials `P, Q` whose affine substitutions `aeval σ P`, `aeval σ Q` (with each
`σ i` of total degree `≤ 1`) are distinct agree, at a uniform parameter `w`, on at
most a `d/|F|` fraction:

  `Pr_{w ∈ Fʳ}[(aeval σ Q)(w) = (aeval σ P)(w)] ≤ d/|F|`.

Since `eval w (aeval σ P)` is `P` evaluated along the affine map `i ↦ eval w (σ i)`,
this is the §8.2 term `Pr[¬C ∧ X] ≤ d/|F|` once the codimension-2 flat is
parameterized by `σ`.  The proof combines the degree bound `aeval_totalDegree_le` with the
whole-cube Schwartz–Zippel bound `agreement_eventProb_le_of_ne`. -/
theorem agreement_eventProb_le_of_ne_affine {r m d : ℕ}
    (σ : Fin m → MvPolynomial (Fin r) F) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (P Q : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hne : MvPolynomial.aeval σ Q ≠ MvPolynomial.aeval σ P) :
    eventProb (fun w : Fin r → F =>
        MvPolynomial.eval w (MvPolynomial.aeval σ Q) =
          MvPolynomial.eval w (MvPolynomial.aeval σ P)) ≤
      (d : ℝ) / (Fintype.card F : ℝ) :=
  agreement_eventProb_le_of_ne (MvPolynomial.aeval σ P) (MvPolynomial.aeval σ Q)
    ((aeval_totalDegree_le σ hσ P).trans hP) ((aeval_totalDegree_le σ hσ Q).trans hQ) hne

end
end PCP
