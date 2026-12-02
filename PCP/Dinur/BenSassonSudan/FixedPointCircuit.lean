import PCP.BenSassonSudan.AlgebraicCSP
import PCP.BGHSV05.FieldCircuit.ArithmeticDecision

/-!
# Fixed-seed constraint circuits for Ben-Sasson–Sudan Section 5

The constraint polynomial `C` of a univariate algebraic CSP (Section 5 of Ben-Sasson–Sudan,
*Simple PCPs with poly-log rate and query complexity*) is evaluated at a point whose first
coordinate is fixed by the seed. Substituting a field element `β` for the first variable
(`fixedPointConstraint`) gives a polynomial of total degree at most three in the remaining ten
variables. Hence the equality test `a 0 = C(β, a 1, …, a 10)` has a circuit of size polynomial
in the field bit width `f`, independent of the degree of `C` in its first variable
(`exists_fixedPointConstraintCircuit`).
-/

namespace PCP.Dinur
section
open PCP.BenSassonSudan PCP.BenSassonSudan.UnivariateAlgebraicCSP
open scoped BigOperators
noncomputable section
attribute [instance] UnivariateAlgebraicCSP.fieldF
  UnivariateAlgebraicCSP.fintypeF UnivariateAlgebraicCSP.decidableEqF

/-- The polynomial in the variables `1, …, k` obtained from `P.C` by substituting `β` for
variable `0`: each monomial `x₀^{m 0} · ∏ xᵢ₊₁^{m (i+1)}` contributes
`coeff m · β^{m 0} · ∏ xᵢ^{m (i+1)}`. -/
def _root_.PCP.BenSassonSudan.UnivariateAlgebraicCSP.fixedPointConstraint {k : ℕ}
    (P : UnivariateAlgebraicCSP k) (β : P.F) : MvPolynomial (Fin k) P.F :=
  ∑ m ∈ P.C.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i : Fin k => m i.succ))
    (P.C.coeff m * β ^ m 0)

/-- Evaluating the specialized polynomial at `a` is evaluating `P.C` at `Fin.cons β a`. -/
theorem _root_.PCP.BenSassonSudan.UnivariateAlgebraicCSP.fixedPointConstraint_eval {k : ℕ}
    (P : UnivariateAlgebraicCSP k) (β : P.F) (a : Fin k → P.F) :
    MvPolynomial.eval a (P.fixedPointConstraint β) =
      MvPolynomial.eval (Fin.cons β a) P.C := by
  rw [fixedPointConstraint, map_sum, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, mul_assoc]

/-- The specialized polynomial has total degree at most `3` (from the bound
`remainingTotalDegree` on the degree of `P.C` in the variables other than the first). -/
theorem _root_.PCP.BenSassonSudan.UnivariateAlgebraicCSP.fixedPointConstraint_totalDegree {k : ℕ}
    (P : UnivariateAlgebraicCSP k) (β : P.F) :
    (P.fixedPointConstraint β).totalDegree ≤ 3 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact P.remainingTotalDegree m hm

open PCP.BGHSV05 Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

/-- For a fixed seed value `β`, the consistency test
`a 0 = C(β, a 1, …, a 10)` on eleven field answers is computed, on the answers encoded in
`basis`, by a circuit of size at most `4f + 4¹⁰ · fieldPolynomialTermCostBound f 3 + 1`. -/
theorem _root_.PCP.BenSassonSudan.UnivariateAlgebraicCSP.exists_fixedPointConstraintCircuit
    (P : UnivariateAlgebraicCSP.{0} 10) [Algebra (ZMod 2) P.F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) P.F) (β : P.F) :
    ∃ C : SharedBinaryEncoderCircuit (11 * f) 1,
      (∀ a : Fin 11 → P.F, C.evalOutputs
        (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) 0 = true ↔
        a 0 = MvPolynomial.eval (Fin.cons β (fun i : Fin 10 => a i.succ)) P.C) ∧
      C.size ≤ 4 * f + 4 ^ 10 * fieldPolynomialTermCostBound f 3 + 1 := by
  let index : Fin (10 * f + f) → Fin (11 * f) :=
    Fin.addCases
      (fun p : Fin (10 * f) => finProdFinEquiv
        ((finProdFinEquiv.symm p).1.succ, (finProdFinEquiv.symm p).2))
      (fun b : Fin f => finProdFinEquiv (0, b))
  let eqC := fieldConstraintTailEquationSharedCircuit basis (P.fixedPointConstraint β)
  refine ⟨compose (wireCircuit index) eqC, ?_, ?_⟩
  · intro a
    rw [compose_evalOutputs, wireCircuit_evalOutputs]
    have hinput :
        (fun p => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm (index p)).1) (finProdFinEquiv.symm (index p)).2) =
        Fin.append (fun p : Fin (10 * f) => fieldBasisBitsEquiv basis
          (a (finProdFinEquiv.symm p).1.succ) (finProdFinEquiv.symm p).2)
          (fieldBasisBitsEquiv basis (a 0)) := by
      funext p
      refine Fin.addCases ?_ ?_ p
      · intro p
        simp [index]
      · intro b
        simp [index]
    rw [hinput, fieldConstraintTailEquationSharedCircuit_eval basis
      (P.fixedPointConstraint β) (fun i : Fin 10 => a i.succ) (a 0),
      P.fixedPointConstraint_eval]
  · have hsize := fieldConstraintTailEquationSharedCircuit_size_le_of_degree
      basis (P.fixedPointConstraint β) (P.fixedPointConstraint_totalDegree β)
    rw [compose_size, wireCircuit_size, zero_add]
    dsimp only [eqC]
    omega

end
end
end PCP.Dinur

