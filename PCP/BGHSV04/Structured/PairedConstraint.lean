import PCP.BGHSV04.Structured.AssignmentPolynomial
import PCP.BGHSV04.Structured.GateRulePolynomial

/-!
# The paired constraint `ψ'` (§6.2)

This file defines the constraint `ψ'` of §6.2 of *Robust PCPs of Proximity* from its two
component polynomials, independently of any structured-circuit instance. On the grid of legal
(gate, assignment) points, its first component is the assignment polynomial
`structuredAssignmentPolynomial`, which vanishes there, and its second component is the
interpolated Boolean gate rule (`eval_structuredPsiPrime_on_gateRuleGrid`).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The paired constraint `ψ'(x) = (ψ₀(x₁), ψ₁(x))` on `F^4`: a univariate polynomial `psi0`
evaluated at the assignment coordinate `x 1`, together with a 4-variate polynomial `psi1`. -/
def structuredPsiPrime {F : Type*} [Field F]
    (psi0 : Polynomial F) (psi1 : MvPolynomial (Fin 4) F)
    (x : Fin 4 → F) : F × F :=
  (psi0.eval (x 1), MvPolynomial.aeval x psi1)

/-- At a grid point `(t, a, a0, a1)` of gates and binary assignments, `ψ'` built from the
assignment polynomial and the interpolated gate rule evaluates to `(0, rule t a a0 a1)`. -/
theorem eval_structuredPsiPrime_on_gateRuleGrid
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : 4 ≤ f)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F)
    (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (t : Gate) (a a0 a1 : Fin 4 → ZMod 2) :
    structuredPsiPrime
        (structuredAssignmentPolynomial b hh)
        (gateRuleInterpolate gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding b hh (m := 1) v 0) rule)
        (gateRulePoint gateNodes
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding b hh (m := 1) v 0) t a a0 a1) =
      (0, rule t a a0 a1) := by
  classical
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding b hh (m := 1) v 0
  have hassign : Set.InjOn assignmentNodes
      (Set.univ : Set (Fin 4 → ZMod 2)) := by
    intro u hu v hv huv
    apply structuredBinaryBlockEmbedding_injective (m := 1) b hh
    funext q
    have hq : q = (0 : Fin 1) := Fin.eq_zero q
    subst q
    exact huv
  have hroot : (structuredAssignmentPolynomial b hh).eval (assignmentNodes a) = 0 := by
    apply (eval_structuredAssignmentPolynomial b hh (assignmentNodes a)).2
    exact ⟨a, rfl⟩
  rw [structuredPsiPrime]
  apply Prod.ext
  · change (structuredAssignmentPolynomial b hh).eval
      (gateRulePoint gateNodes assignmentNodes t a a0 a1 1) = 0
    simpa [gateRulePoint, assignmentNodes] using hroot
  · exact eval_gateRuleInterpolate gateNodes assignmentNodes hgate hassign rule t a a0 a1

end

end
end PCP.BGHSV04
