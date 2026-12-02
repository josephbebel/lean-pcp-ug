import PCP.BenSassonSudan.Recursive.PolynomialDecomposition
import PCP.BenSassonSudan.Recursive.StructuredDomain

/-!
# Honest bivariate evaluation for the recursive Reed–Solomon construction

This file relates the nested polynomial decomposition (Proposition 6.3 of the full version of
Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate and Query Complexity*) to the structured
transversal used by the recursive Reed–Solomon verifier. The decomposition keeps the paper's two
individual-degree bounds, and `nestedPolynomialEval_on_structuredTransversal` shows that the
bivariate polynomial agrees with the original univariate polynomial on the graph of the linearized
map.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- Evaluate a nested polynomial at `x` in its inner variable and `y` in its
outer variable. -/
def nestedPolynomialEval {F : Type*} [Field F]
    (Q : Polynomial (Polynomial F)) (x y : F) : F :=
  (Q.map (Polynomial.evalRingHom x)).eval y

/-- Substitution into a nested representation commutes with evaluation at a
field point. -/
theorem nestedPolynomialEval_substitution_eq_eval {F : Type*} [Field F]
    (q P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval q Q = P) (x : F) :
    nestedPolynomialEval Q x (q.eval x) = P.eval x := by
  dsimp [nestedPolynomialEval]
  rw [Polynomial.eval_map]
  change Polynomial.eval₂ (Polynomial.evalRingHom x)
    ((Polynomial.evalRingHom x) q) Q = P.eval x
  rw [Polynomial.eval₂_at_apply]
  simp [hQeval]

/-- Proposition 6.3, specialized to the subgroup polynomial used by the
binary RS recursion. -/
theorem exists_nestedPolynomialEval_additive {F : Type*} [Field F]
    (L0 : AddSubgroup F) [Fintype L0] (P : Polynomial F) :
    ∃ Q : Polynomial (Polynomial F),
      (∀ x : F,
        nestedPolynomialEval Q x
            ((additiveVanishingPolynomial L0).eval x) = P.eval x) ∧
      (∀ i, (Q.coeff i).degree <
        (additiveVanishingPolynomial L0).degree) ∧
      Q.natDegree = P.natDegree /
        (additiveVanishingPolynomial L0).natDegree := by
  have hq : (additiveVanishingPolynomial L0).Monic :=
    additiveVanishingPolynomial_monic L0
  have hqdeg : 0 < (additiveVanishingPolynomial L0).degree := by
    rw [Polynomial.degree_eq_natDegree hq.ne_zero,
      additiveVanishingPolynomial_natDegree]
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty L0 from ⟨0⟩))
  obtain ⟨Q, hQeval, hQcoeff, hQbound⟩ :=
    exists_nestedPolynomialRepresentation
      (additiveVanishingPolynomial L0) P hq hqdeg
  refine ⟨Q, ?_, hQcoeff, hQbound⟩
  intro x
  exact nestedPolynomialEval_substitution_eq_eval
    (additiveVanishingPolynomial L0) P Q hQeval x

/-- On every point of the structured transversal, the honest bivariate
evaluation agrees with the original univariate table. -/
theorem nestedPolynomialEval_on_structuredTransversal
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (P : Polynomial F) (R : Polynomial (Polynomial F))
    (hReval : Polynomial.eval (additiveVanishingPolynomial L0) R = P)
    (p : F × F) (hp : p ∈ structuredTransversalDomain L0 L1) :
    nestedPolynomialEval R p.1 p.2 = P.eval p.1 := by
  rcases hp with ⟨β, ⟨a, ha⟩, hp2⟩
  have hqpoint :
      (additiveVanishingPolynomial L0).eval p.1 =
        (additiveVanishingPolynomial L0).eval (β : F) := by
    rw [← ha, additiveVanishingPolynomial_eval_add,
      additiveVanishingPolynomial_eval_mem L0 a.property, zero_add]
  rw [hp2, ← hqpoint]
  exact nestedPolynomialEval_substitution_eq_eval
    (additiveVanishingPolynomial L0) P R hReval p.1

end

end
end PCP.BenSassonSudan
